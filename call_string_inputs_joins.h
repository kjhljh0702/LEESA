// Independent actual-argument facts, never a merged summary of all callers.
//
// Clone of call_string_inputs.h for build/size-bounds-joins (the original is
// unchanged). Differences: call sites in statically dead arms donate nothing,
// and every actual also records the size of its whole enclosing object, which
// is what bounds a raw byte transfer.
#pragma once
#include "llvm/Support/JSON.h"
#include "local_string_facts.h"
#include "extent_live_arms.h"

namespace leesa {
// Where debug info places the function whose body holds `call`:
// [file, line, invisible to other units], or null. It lets the IR side tell
// that clang emitted the function but no instruction for this call, or (for a
// function no other unit can refer to) never emitted the function at all.
// Null when the call is in no function body (a block, a captured statement, a
// file-scope initializer), or when a #line directive makes the presumed
// position of the function or of the call differ from the spelling position
// used for sites: the two sides then cannot be compared and nothing is
// concluded.
inline llvm::json::Value emittedFunction(ASTContext &ctx,const CallExpr *call) {
  auto &sm=ctx.getSourceManager();
  auto plain=[&](SourceLocation at) {
    at=sm.getExpansionLoc(at);
    if(!at.isValid()) return false;
    auto shown=sm.getPresumedLoc(at);
    return shown.isValid() && shown.getLine()==sm.getSpellingLineNumber(at) &&
           shown.getColumn()==sm.getSpellingColumnNumber(at) && sm.getFilename(at)==shown.getFilename();
  };
  if(!plain(call->getBeginLoc())) return nullptr;
  const FunctionDecl *fn=nullptr;
  auto parents=ctx.getParents(*call);
  for(unsigned i=0;i<256 && !fn && !parents.empty();++i) {
    for(auto &p:parents) {
      if(p.get<BlockExpr>() || p.get<BlockDecl>() || p.get<CapturedDecl>()) return nullptr;
      // A lambda body belongs to the closure's call operator.
      if(auto *lambda=p.get<LambdaExpr>()) fn=lambda->getCallOperator();
    }
    if(fn) break;
    auto node=parents[0];
    fn=node.get<FunctionDecl>();
    if(!fn) parents=ctx.getParents(node);
  }
  if(!fn || !fn->doesThisDeclarationHaveABody() || !plain(fn->getLocation())) return nullptr;
  auto at=sm.getExpansionLoc(fn->getLocation());
  return llvm::json::Array{sm.getFilename(at),int64_t(sm.getSpellingLineNumber(at)),!fn->isExternallyVisible()};
}

inline const StringLiteral *byteLiteral(ASTContext &ctx,const Expr *e) {
  e=e->IgnoreParenImpCasts();
  if(auto *d=dyn_cast<DeclRefExpr>(e)) {
    auto *v=dyn_cast<VarDecl>(d->getDecl());
    if(!v || !v->getInit() || !v->getType()->isArrayType() ||
       !ctx.getBaseElementType(v->getType()).isConstQualified()) return nullptr;
    auto *a=ctx.getAsConstantArrayType(v->getType());
    auto *s=dyn_cast<StringLiteral>(v->getInit()->IgnoreParenImpCasts());
    if(!a || !s || s->getCharByteWidth()!=1 ||
       a->getSize().getLimitedValue()<=s->getBytes().split('\0').first.size()) return nullptr;
    e=s;
  }
  auto *s=dyn_cast<StringLiteral>(e);
  return s && s->getCharByteWidth()==1?s:nullptr;
}

inline llvm::Optional<uint64_t> objectBytes(ASTContext &ctx,const Expr *e) {
  uint64_t hi,lo;
  if(!e->getType()->isPointerType() || e->HasSideEffects(ctx) ||
     !e->tryEvaluateObjectSize(hi,ctx,1) || !e->tryEvaluateObjectSize(lo,ctx,3) ||
     hi!=lo || hi>INT64_MAX) return {};
  return hi;
}

// Bytes to the end of the enclosing object (types 0 and 2 must agree).
inline llvm::Optional<uint64_t> wholeBytes(ASTContext &ctx,const Expr *e) {
  uint64_t hi,lo;
  if(!e->getType()->isPointerType() || e->HasSideEffects(ctx) ||
     !e->tryEvaluateObjectSize(hi,ctx,0) || !e->tryEvaluateObjectSize(lo,ctx,2) ||
     hi!=lo || hi>INT64_MAX) return {};
  return hi;
}

using WholeInputs = std::map<const ParmVarDecl *,uint64_t>;
struct CallContexts {
  unsigned direct=0;
  bool exhausted=false;
  std::vector<StringInputs> inputs;
  // Parallel to `inputs`: whole-object capacity of an actual, when known,
  // and the call the actuals belong to.
  std::vector<WholeInputs> whole;
  std::vector<const CallExpr *> calls;
};

class CallStringInputs : public LiveArms<CallStringInputs> {
  ASTContext &ctx;
  LocalStringFacts local;
  std::map<const FunctionDecl *,std::vector<const CallExpr *>> sites;
  std::map<const FunctionDecl *,CallContexts> cache;
  static bool characterPointer(QualType t) {
    return t->isPointerType() && t->getPointeeType()->isCharType() &&
           !t->getPointeeType().isVolatileQualified();
  }
public:
  explicit CallStringInputs(ASTContext &c,bool returns=true,bool intervals=false):
    LiveArms<CallStringInputs>(c),ctx(c),local(c,returns,intervals){}
  bool VisitCallExpr(CallExpr *q) {
    if(q->isTypeDependent() || q->isValueDependent() || ctx.getSourceManager().isInSystemHeader(q->getExprLoc()))
      return true;
    auto *f=q->getDirectCallee();
    if(!f || f->getFormalLinkage()!=InternalLinkage || isa<CXXMethodDecl>(f) ||
       f->isVariadic() || f->isDependentContext() || !isa<DeclRefExpr>(q->getCallee()->IgnoreParenImpCasts()) ||
       q->getNumArgs()!=f->getNumParams()) return true;
    for(auto *p:f->parameters()) if(characterPointer(p->getType())) {
      sites[f->getCanonicalDecl()].push_back(q); break;
    }
    return true;
  }
  const CallContexts *contexts(const FunctionDecl *owner) {
    if(!owner) return nullptr;
    auto key=owner->getCanonicalDecl();
    auto it=sites.find(key);
    if(it==sites.end()) return nullptr;
    auto ins=cache.emplace(key,CallContexts{});
    auto &out=ins.first->second;
    if(!ins.second) return &out;
    out.direct=it->second.size();
    if(out.direct>64) {out.exhausted=true; return &out;}
    for(auto *q:it->second) {
      local.begin(q);
      if(!local.function() || local.function()->getCanonicalDecl()==key) continue;
      StringInputs input;
      WholeInputs enclosing;
      for(unsigned i=0;i<owner->getNumParams();++i) {
        auto *p=owner->getParamDecl(i);
        if(!characterPointer(p->getType())) continue;
        auto *e=q->getArg(i);
        ActualString a;
        if(auto *lit=byteLiteral(ctx,e)) a.length=lit->getBytes().split('\0').first.size();
        else a.length=local.length(e);
        if(!a.length) a.range=local.lengthInterval(e);
        a.capacity=objectBytes(ctx,e);
        if(a.capacity) { if(auto w=wholeBytes(ctx,e)) enclosing.emplace(p,*w); }
        else {
          // A local array or allocation: already the whole object.
          a.capacity=local.bound(e);
          if(a.capacity) enclosing.emplace(p,*a.capacity);
        }
        if(a.length || a.capacity || a.range.useful()) input.emplace(p,a);
      }
      if(!input.empty()) { out.inputs.push_back(std::move(input)); out.whole.push_back(std::move(enclosing)); out.calls.push_back(q); }
    }
    return &out;
  }
};
} // namespace leesa
