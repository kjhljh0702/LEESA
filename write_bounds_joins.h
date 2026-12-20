// A write-size check, independent of value-flow hits. Unknown lengths have no
// finite upper bound here; this is not a claim that a long input is feasible.
//
// Clone of write_bounds.h for build/size-bounds-joins (the original is
// unchanged). Differences:
//  - memcpy/memmove/memset are raw byte transfers: "exceeds_capacity" means
//    the write leaves the enclosing object. Crossing a member or row boundary
//    while staying inside the object, or with the enclosing object unknown, is
//    "exceeds_subobject". sprintf/snprintf/strcpy/strncpy keep the closest
//    subobject as their capacity.
//  - calls in statically dead arms, after a statement that cannot complete,
//    or in unevaluated operands are not sites (extent_live_arms.h).
//  - every site and every counted caller names the function it is in
//    ("function": [file, line, invisible to other units] or null), so that the IR side
//    can discount code clang never emitted.
#pragma once
#include "clang/AST/RecursiveASTVisitor.h"
#include "llvm/Support/JSON.h"
#include "call_string_inputs_joins.h"

namespace leesa {
using namespace clang;
struct Length {
  uint64_t lo=0;
  llvm::Optional<uint64_t> hi;
  static Length exact(uint64_t v) { return {v,v}; }
  bool append(Length x) {
    if (UINT64_MAX-lo<x.lo || (hi && x.hi && UINT64_MAX-*hi<*x.hi)) return false;
    lo+=x.lo;
    if(hi && x.hi) *hi+=*x.hi; else hi=llvm::None;
    return true;
  }
};

class WriteBounds : public LiveArms<WriteBounds> {
  ASTContext &c;
  LocalStringFacts local;
  CallStringInputs *callers;
  const WholeInputs *enclosing=nullptr;  // of the caller context being assessed
  bool useLocal,tagPolicy,useReturns;
  const char *comparisonArm;
  bool usedLength=false,usedLimit=false,usedCapacity=false;
  bool usedInterval=false;
  std::vector<std::string> openStrings;
  llvm::json::Array openOperands;
  std::vector<std::string> openReturns;
  llvm::json::Array openReturnDecls;
  llvm::json::Object declaration(const CallExpr *call,unsigned argument) const {
    llvm::json::Object o{{"argument",int64_t(argument)},{"shape",returnShape(call)}};
    auto &sm=c.getSourceManager();
    auto at=sm.getExpansionLoc(call->getBeginLoc());
    if(at.isValid()) {
      o["call_file"]=sm.getFilename(at);
      o["call_line"]=int64_t(sm.getSpellingLineNumber(at));
      o["call_column"]=int64_t(sm.getSpellingColumnNumber(at));
    }
    if(auto *f=call->getDirectCallee()) {
      auto loc=sm.getExpansionLoc(f->getLocation());
      o["name"]=f->getQualifiedNameAsString();
      if(loc.isValid()) {
        o["decl_file"]=sm.getFilename(loc);
        o["decl_line"]=int64_t(sm.getSpellingLineNumber(loc));
        o["system_header"]=sm.isInSystemHeader(loc);
      }
      o["implicit"]=f->isImplicit();
      o["internal_linkage"]=f->getFormalLinkage()==InternalLinkage;
    }
    return o;
  }
  const char *returnShape(const CallExpr *call) const {
    auto *f=call->getDirectCallee();
    if(!f) return "indirect";
    if(!f->getDefinition()) return "declaration_only";
    if(f->getFormalLinkage()!=InternalLinkage) return "nonlocal_definition";
    if(auto r=returnedBytes(c,call))
      return r->parameter>=0?"needs_buffer_precondition":"immutable_return";
    return "other_local_definition";
  }
  const char *inputForm(const Expr *e) const {
    e=e->IgnoreParenImpCasts();
    if(auto *d=dyn_cast<DeclRefExpr>(e)) {
      if(isa<ParmVarDecl>(d->getDecl())) return "parameter";
      if(auto *v=dyn_cast<VarDecl>(d->getDecl())) {
        if(v->hasGlobalStorage()) return "global_or_static";
        return v->getType()->isArrayType()?"local_array":"local_value";
      }
    }
    if(isa<MemberExpr>(e)) return "member";
    if(isa<CallExpr>(e)) return "return_value";
    if(isa<ArraySubscriptExpr>(e)) return "indexed_value";
    return "expression";
  }
  llvm::Optional<uint64_t> number(const Expr *e) {
    Expr::EvalResult r;
    if (e->isValueDependent() || e->HasSideEffects(c) || !e->EvaluateAsInt(r,c)) return {};
    auto n=r.Val.getInt();
    if (n.isNegative() || n.getActiveBits()>63) return {};
    return n.getZExtValue();
  }
  const StringLiteral *literal(const Expr *e) {
    return byteLiteral(c,e);
  }
  Length stringBytes(const Expr *e) {
    auto *s=literal(e);
    if(s) return Length::exact(s->getBytes().split('\0').first.size());
    if(useLocal && useReturns) if(auto r=returnedBytes(c,e)) if(r->parameter<0) {
      return {r->lo,r->hi};
    }
    if(auto n=local.length(e)) { usedLength=true; return Length::exact(*n); }
    auto r=local.lengthInterval(e);
    if(r.useful()) {usedInterval=true;return {r.lo,r.hi};}
    return {};
  }
  // Deliberately a subset: unsupported flags, width/precision from arguments,
  // positional arguments, length modifiers and locale conversions abstain.
  bool formatted(const CallExpr *call,unsigned fmt,Length &bytes,unsigned &strings) {
    auto *lit=literal(call->getArg(fmt));
    if(!lit) return false;
    auto spec=lit->getBytes().split('\0').first;
    unsigned arg=fmt+1;
    auto decimal=[&](size_t &i,uint64_t &v) {
      while(i<spec.size() && spec[i]>='0' && spec[i]<='9') {
        if(v>1000000) return false;
        v=v*10+spec[i++]-'0';
      }
      return true;
    };
    for(size_t i=0;i<spec.size();) {
      if(spec[i++]!='%') { if(!bytes.append(Length::exact(1))) return false; continue; }
      if(i<spec.size() && spec[i]=='%') { ++i; if(!bytes.append(Length::exact(1))) return false; continue; }
      uint64_t width=0,precision=0;
      if(i<spec.size() && spec[i]=='0') return false;
      if(!decimal(i,width)) return false;
      bool prec=i<spec.size() && spec[i]=='.';
      if(prec) {++i; if(!decimal(i,precision)) return false;}
      if(i==spec.size() || arg>=call->getNumArgs()) return false;
      char conv=spec[i++]; auto *e=call->getArg(arg++); auto t=e->getType();
      Length part;
      if(conv=='s') {
        if(!t->isPointerType() || !t->getPointeeType()->isCharType()) return false;
        part=stringBytes(e); ++strings;
        if(prec) {
          part.lo=std::min(part.lo,precision);
          part.hi=part.hi?std::min(*part.hi,precision):precision;
        }
        if(!part.hi) {
          openStrings.emplace_back(inputForm(e));
          openOperands.push_back(llvm::json::Object{{"argument",int64_t(arg-1)},
            {"floor",int64_t(std::max(width,part.lo))},{"form",inputForm(e)}});
          if(auto *q=dyn_cast<CallExpr>(e->IgnoreParenImpCasts())) {
            openReturns.emplace_back(returnShape(q));
            openReturnDecls.push_back(declaration(q,arg-1));
          }
        }
      } else if(!prec && conv=='c' && c.hasSameUnqualifiedType(t,c.IntTy)) {
        part=Length::exact(1);
      } else if(!prec && (conv=='d'||conv=='i'||conv=='u'||conv=='x'||conv=='X'||conv=='o')) {
        bool sign=conv=='d'||conv=='i';
        if(!c.hasSameUnqualifiedType(t,sign?c.IntTy:c.UnsignedIntTy)) return false;
        unsigned base=conv=='x'||conv=='X'?16:conv=='o'?8:10;
        Expr::EvalResult r;
        if(!e->HasSideEffects(c) && e->EvaluateAsInt(r,c)) {
          llvm::SmallString<32> repr;
          r.Val.getInt().toString(repr,base);
          part=Length::exact(repr.size());
        } else {
          unsigned bits=c.getIntWidth(t);
          llvm::SmallString<32> repr;
          auto max=sign?llvm::APInt::getSignedMinValue(bits):llvm::APInt::getMaxValue(bits);
          max.toString(repr,base,sign); part={1,repr.size()};
        }
      } else return false;
      part.lo=std::max(width,part.lo);
      if(part.hi) part.hi=std::max(width,*part.hi);
      if(!bytes.append(part)) return false;
    }
    return bytes.append(Length::exact(1));  // trailing NUL
  }
public:
  explicit WriteBounds(ASTContext &ctx,bool track=true,bool tag=false,CallStringInputs *edges=nullptr,
                       bool returns=true,const char *arm=nullptr,bool intervals=false):
    LiveArms<WriteBounds>(ctx),c(ctx),local(ctx,returns,intervals),callers(edges),useLocal(track),tagPolicy(tag),useReturns(returns),comparisonArm(arm){}
  bool VisitCallExpr(CallExpr *call) {
    auto *f=call->getDirectCallee();
    if(!f || !f->getIdentifier() || !f->getBuiltinID() || f->hasBody() ||
       call->isTypeDependent() || call->isValueDependent()) return true;
    auto api=f->getName();
    bool format=api=="sprintf" || api=="snprintf";
    unsigned nargs=call->getNumArgs();
    if(format ? nargs<(api=="sprintf"?2u:3u) :
       api=="strcpy" ? nargs!=2 :
       (api=="memcpy" || api=="memmove" || api=="memset" || api=="strncpy") ? nargs!=3 : true) return true;
    auto &sm=c.getSourceManager();auto loc=sm.getExpansionLoc(call->getBeginLoc());
    if(!loc.isValid() || sm.isInSystemHeader(loc)) return true;
    if(useLocal) local.begin(call);
    auto o=assess(call,api,format);
    auto status=*o.getString("status");
    if(callers && local.canUseEntry() && (status=="unknown_capacity" || status=="length_unresolved")) {
      if(auto *contexts=callers->contexts(local.function())) {
        std::map<std::string,int64_t> counts;
        // Where each counted caller is, so that a caller the IR shows to be
        // dead can be discounted.
        std::map<std::string,llvm::json::Array> where;
        for(size_t k=0;k<contexts->inputs.size();++k) {
          local.bind(&contexts->inputs[k]);
          enclosing=&contexts->whole[k];
          auto conditional=assess(call,api,format);
          if(!local.usedInput()) continue;
          auto status=conditional.getString("status")->str();
          ++counts[status];
          auto at=sm.getExpansionLoc(contexts->calls[k]->getBeginLoc());
          if(at.isValid()) where[status].push_back(llvm::json::Array{sm.getFilename(at),
            int64_t(sm.getSpellingLineNumber(at)),int64_t(sm.getSpellingColumnNumber(at)),
            emittedFunction(c,contexts->calls[k])});
        }
        enclosing=nullptr;
        local.bind(nullptr);
        llvm::json::Object evidence;
        evidence["direct_sites"]=int64_t(contexts->direct);
        evidence["sites_with_actuals"]=int64_t(contexts->inputs.size());
        evidence["over_site_limit"]=contexts->exhausted;
        for(auto &p:counts) evidence[p.first]=p.second;
        llvm::json::Object sites;
        for(auto &p:where) sites[p.first]=std::move(p.second);
        evidence["callers"]=std::move(sites);
        o["under_direct_call"]=std::move(evidence);
      }
    }
    o["file"]=sm.getFilename(loc);o["line"]=int64_t(sm.getSpellingLineNumber(loc));
    o["column"]=int64_t(sm.getSpellingColumnNumber(loc));o["api"]=api;
    o["function"]=emittedFunction(c,call);
    if(comparisonArm) o["policy"]=comparisonArm;
    else if(tagPolicy) o["policy"]=useLocal?"cfg_prefix":"call_local";
    llvm::outs()<<llvm::json::Value(std::move(o))<<"\n";
    return true;
  }
private:
  llvm::json::Object assess(const CallExpr *call,llvm::StringRef api,bool format) {
    usedLength=usedCapacity=usedLimit=false; openStrings.clear(); openReturns.clear(); openReturnDecls.clear();
    usedInterval=false;
    openOperands.clear();
    auto *dst=call->getArg(0);
    // Require min and max to agree for the closest subobject. Do not treat the
    // rest of a containing struct as usable capacity for its first member.
    auto cap=objectBytes(c,dst);
    // Raw byte transfers may deliberately span adjacent members or rows of one
    // object. The closest subobject proves an overrun of that member only; a
    // memory-safety verdict needs the whole enclosing object.
    bool raw=api=="memcpy" || api=="memmove" || api=="memset";
    llvm::Optional<uint64_t> whole;
    if(cap) { if(raw) whole=wholeBytes(c,dst); }
    else {
      cap=local.bound(dst); usedCapacity=bool(cap);
      if(cap && raw) {
        // A local array or allocation is a whole object. A capacity read from
        // the caller's actual may be one member of a larger object.
        if(!enclosing || !local.usedInput()) whole=cap;
        else if(auto *d=dyn_cast<DeclRefExpr>(dst->IgnoreParenImpCasts()))
          if(auto *p=dyn_cast<ParmVarDecl>(d->getDecl())) {
            auto it=enclosing->find(p);
            if(it!=enclosing->end()) whole=it->second;
          }
      }
    }
    Length written=Length::exact(0);unsigned strings=0;bool parsed=true;
    if(format) {
      parsed=formatted(call,api=="sprintf"?1:2,written,strings);
      if(parsed && api=="snprintf") {
        auto n=number(call->getArg(1));
        if(!n) { n=local.strlenValue(call->getArg(1)); usedLimit=bool(n); }
        written.lo=n?std::min(*n,written.lo):0;
        if(n) written.hi=written.hi?std::min(*n,*written.hi):*n;
      }
    } else if(api=="strcpy") {
      written=stringBytes(call->getArg(1)); parsed=written.append(Length::exact(1));
    } else {
      auto n=number(call->getArg(2));written=n?Length::exact(*n):Length{};
      if(!n) if(auto size=local.strlenValue(call->getArg(2))) { written=Length::exact(*size); usedLimit=true; }
      if(!n && !usedLimit) {
        auto r=local.countInterval(call->getArg(2));
        if(r.useful()) {usedInterval=true;written={r.lo,r.hi};}
      }
    }
    bool memberOnly=raw && cap && written.lo>*cap && !(whole && written.lo>*whole);
    const char *status=!parsed?"unsupported_format":!cap?"unknown_capacity":
      memberOnly?"exceeds_subobject":
      written.lo>*cap?"exceeds_capacity":written.hi && *written.hi<=*cap?"fits_capacity":"length_unresolved";
    llvm::json::Object o;
    o["status"]=status;
    if(cap) o["remaining_bytes"]=int64_t(*cap);
    if(whole) o["whole_bytes"]=int64_t(*whole);
    if(usedLength) o["cfg_string_length"]=true;
    if(usedInterval) o["cfg_string_interval"]=true;
    if(usedCapacity) o["cfg_local_capacity"]=true;
    if(usedLimit) o["cfg_strlen_count"]=true;
    if(parsed) {
      o["min_write"]=std::to_string(written.lo);
      if(written.hi)o["max_write"]=std::to_string(*written.hi);
      if(format)o["string_conversions"]=int64_t(strings);
      if(!openStrings.empty()) {
        llvm::json::Array inputs;
        for(auto &input:openStrings) inputs.push_back(input);
        o["unbounded_string_input_forms"]=std::move(inputs);
        o["open_operands"]=std::move(openOperands);
      }
      if(!openReturns.empty()) {
        llvm::json::Array forms;
        for(auto &shape:openReturns) forms.push_back(shape);
        o["unbounded_return_forms"]=std::move(forms);
        o["unbounded_return_declarations"]=std::move(openReturnDecls);
      }
    }
    return o;
  }
};
} // namespace leesa
