// Bounds on the bytes before NUL, conditional on a defined, normal return.
#pragma once
#include "clang/AST/ASTContext.h"
#include "clang/AST/ExprCXX.h"

namespace leesa {
struct ReturnedBytes {
  uint64_t lo, hi;
  int parameter;             // -1 for immutable string literals
  uint64_t requiredCapacity; // precondition for the fill and terminator store
};

inline llvm::Optional<ReturnedBytes> returnedBytes(clang::ASTContext &ctx,const clang::Expr *expr) {
  using namespace clang;
  using Result=llvm::Optional<ReturnedBytes>;
  if(!expr || expr->isValueDependent() || ctx.getCharWidth()!=8) return {};
  auto *call=dyn_cast<CallExpr>(expr->IgnoreParenImpCasts());
  if(!call || !isa<DeclRefExpr>(call->getCallee()->IgnoreParenImpCasts())) return {};
  auto *f=call->getDirectCallee();
  if(!f || f->getFormalLinkage()!=InternalLinkage || isa<CXXMethodDecl>(f) ||
     f->isVariadic() || f->isDependentContext() || !(f=f->getDefinition()) ||
     f->getNumParams()!=call->getNumArgs() || !f->getReturnType()->isPointerType() ||
     !f->getReturnType()->getPointeeType()->isCharType() ||
     f->getReturnType()->getPointeeType().isVolatileQualified()) return {};
  auto *body=dyn_cast_or_null<CompoundStmt>(f->getBody());
  if(!body || (body->size()!=1 && body->size()!=3)) return {};
  auto *ret=dyn_cast<ReturnStmt>(body->body_back());
  if(!ret || !ret->getRetValue()) return {};
  auto *value=ret->getRetValue()->IgnoreParenImpCasts();
  auto literal=[](const Expr *e)->Result {
    auto *s=dyn_cast<StringLiteral>(e->IgnoreParenImpCasts());
    if(!s || s->getCharByteWidth()!=1) return {};
    auto n=s->getBytes().split('\0').first.size();
    return ReturnedBytes{n,n,-1,0};
  };
  if(body->size()==1) {
    if(auto *alt=dyn_cast<ConditionalOperator>(value)) {
      auto a=literal(alt->getTrueExpr()), b=literal(alt->getFalseExpr());
      if(!a || !b) return {};
      return ReturnedBytes{std::min(a->lo,b->lo),std::max(a->hi,b->hi),-1,0};
    }
    return literal(value);
  }
  auto *ref=dyn_cast<DeclRefExpr>(value);
  auto *p=ref?dyn_cast<ParmVarDecl>(ref->getDecl()):nullptr;
  if(!p || !p->getType()->isPointerType() || !p->getType()->getPointeeType()->isCharType() ||
     p->getType().isVolatileQualified() || p->getType()->getPointeeType().isVolatileQualified()) return {};
  auto same=[p](const Expr *e) {
    auto *d=dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts());
    return d && d->getDecl()==p;
  };
  auto *fill=dyn_cast<CallExpr>(body->body_front());
  auto *fn=fill?fill->getDirectCallee():nullptr;
  if(!fn || !fn->getIdentifier() || !fn->getBuiltinID() || fn->hasBody() ||
     fn->getName()!="memset" || fill->getNumArgs()!=3 || !same(fill->getArg(0))) return {};
  auto *store=dyn_cast<BinaryOperator>(body->body_begin()[1]);
  if(!store || store->getOpcode()!=BO_Assign) return {};
  auto *slot=dyn_cast<ArraySubscriptExpr>(store->getLHS()->IgnoreParenImpCasts());
  if(!slot || !same(slot->getBase())) return {};
  auto num=[&ctx](const Expr *e)->llvm::Optional<uint64_t> {
    Expr::EvalResult r;
    if(e->HasSideEffects(ctx) || !e->EvaluateAsInt(r,ctx)) return {};
    auto n=r.Val.getInt();
    if(n.isNegative() || n.getActiveBits()>63) return {};
    return n.getZExtValue();
  };
  auto byte=num(fill->getArg(1)), count=num(fill->getArg(2)), index=num(slot->getIdx()), nul=num(store->getRHS());
  if(!byte || !count || !index || !nul || *nul!=0 || *index>*count) return {};
  uint64_t len=(*byte&255)?*index:0;
  return ReturnedBytes{len,len,int(p->getFunctionScopeIndex()),std::max(*count,*index+1)};
}
} // namespace leesa
