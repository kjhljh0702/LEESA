// Independent actual-argument facts, never a merged summary of all callers.
#pragma once
#include "local_string_facts.h"
#include "clang/AST/RecursiveASTVisitor.h"

namespace leesa {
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

struct CallContexts {
  unsigned direct=0;
  bool exhausted=false;
  std::vector<StringInputs> inputs;
};

class CallStringInputs : public RecursiveASTVisitor<CallStringInputs> {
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
    ctx(c),local(c,returns,intervals){}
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
      for(unsigned i=0;i<owner->getNumParams();++i) {
        auto *p=owner->getParamDecl(i);
        if(!characterPointer(p->getType())) continue;
        auto *e=q->getArg(i);
        ActualString a;
        if(auto *lit=byteLiteral(ctx,e)) a.length=lit->getBytes().split('\0').first.size();
        else a.length=local.length(e);
        if(!a.length) a.range=local.lengthInterval(e);
        a.capacity=objectBytes(ctx,e);
        if(!a.capacity) a.capacity=local.bound(e);
        if(a.length || a.capacity || a.range.useful()) input.emplace(p,a);
      }
      if(!input.empty()) out.inputs.push_back(std::move(input));
    }
    return &out;
  }
};
} // namespace leesa
