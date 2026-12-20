// AST traversal that leaves out code that can never execute.
//
// 1. Folded arms. if / ?: / && / ||: the rule of clang CodeGen
//    (CodeGenFunction::EmitIfStmt, ConstantFoldsToSimpleInteger,
//    ContainsLabel): the condition folds with EvaluateAsInt, neither it nor
//    the skipped arm holds a label, and the arm is then not emitted at all.
//    switch / while / for: a semantic rule, not CodeGen's exact one (CodeGen
//    still emits a `while(0)` body and gives up on some constant switches). A
//    statement is skipped only when the folded condition can never transfer
//    control to it and it holds no label a goto could reach.
//
// 2. Statements control cannot fall into (CodeGen has no insertion point for
//    them, EmitStmt: `!HaveInsertPoint() && !ContainsLabel(S)`). In a block a
//    statement is skipped when an earlier statement of the same block cannot
//    complete normally and no statement from there on holds a label (a case
//    or default label counts unless it belongs to a nested switch). A
//    statement holding a label is traversed whole and traversal resumes after
//    it. The statements of a switch body before its first label are skipped
//    the same way. "Cannot complete normally" (completes()) is semantic and
//    proven bottom-up; anything not listed there is assumed to complete:
//      return, break, continue, goto, indirect goto, throw, a call of a
//      noreturn function; a block whose walk ends in such a statement; an
//      unfolded if with both arms unable to complete, a folded if whose live
//      arm cannot; a loop without a condition or with a condition folding to
//      true and without a `break` of its own; a do-while whose body cannot
//      complete and holds no break/continue of its own; a switch with a
//      default label, no break of its own and a body that cannot complete; a
//      try whose block and handlers all cannot complete.
//
// 3. Unevaluated operands: sizeof/alignof of an expression (unless it has a
//    variably modified type, which C evaluates), typeof/decltype (same
//    exception for typeof), noexcept, typeid of a non-polymorphic operand,
//    the unselected associations and the controlling expression of _Generic,
//    the unchosen arm and the condition of __builtin_choose_expr, and the
//    arguments of __builtin_constant_p, __builtin_object_size,
//    __builtin_dynamic_object_size and __builtin_assume (never evaluated for
//    side effects, so never emitted when they hold a call).
//
// Not covered here: the GNU binary conditional `a ?: b`, a switch whose case
// labels are nested below the top level of its body or use GNU ranges,
// conditions with a declaration (`if (int x = ...)`), a catch handler of a try
// block that cannot throw, code after a loop whose condition is a constant
// only after side effects (`while ((f(), 1))`), code after a noreturn call
// inside an expression (`(die(), f())`), code after a switch over an
// enumeration whose cases all leave, and functions that are never called.
// The IR side closes these where it can see them: call_extents_joins.check()
// discounts a site clang emitted only into unreachable code, a site without
// any call instruction in an emitted function, and a site in a function that
// no other unit can refer to and that was not emitted. What stays a claim
// ("if the site executes"): sites in functions visible to other units that
// this unit does not emit (unused inline functions, templates that are not
// instantiated), sites whose position cannot be compared with debug info
// (#line directives, functions without debug info), a dead call that shares
// its macro-expansion position with a live call of the same name, and
// conditions that are false at run time without being constant.
#pragma once
#include "clang/AST/ASTContext.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/StmtCXX.h"
#include "clang/Basic/Builtins.h"

namespace leesa {
// CodeGenFunction::ContainsLabel.
inline bool holdsLabel(const clang::Stmt *s,bool ignoreCases=false) {
  if(!s) return false;
  if(clang::isa<clang::LabelStmt>(s)) return true;
  if(clang::isa<clang::SwitchCase>(s) && !ignoreCases) return true;
  if(clang::isa<clang::SwitchStmt>(s)) ignoreCases=true;
  for(const clang::Stmt *k:s->children()) if(holdsLabel(k,ignoreCases)) return true;
  return false;
}
// CodeGenFunction::ConstantFoldsToSimpleInteger.
inline bool foldsToInteger(clang::ASTContext &ctx,const clang::Expr *e,llvm::APSInt &value) {
  clang::Expr::EvalResult r;
  if(!e || e->isValueDependent() || e->isTypeDependent() || !e->EvaluateAsInt(r,ctx) || holdsLabel(e)) return false;
  value=r.Val.getInt();
  return true;
}
// A `break` (and, when asked, a `continue`) inside `s` that leaves the loop
// or switch `s` is the body of. Nested loops own both, a nested switch owns
// its breaks; a lambda body is another function.
inline bool jumpsOut(const clang::Stmt *s,bool breaks,bool continues) {
  if(!s || (!breaks && !continues)) return false;
  if(clang::isa<clang::BreakStmt>(s)) return breaks;
  if(clang::isa<clang::ContinueStmt>(s)) return continues;
  if(clang::isa<clang::WhileStmt>(s) || clang::isa<clang::DoStmt>(s) || clang::isa<clang::ForStmt>(s) ||
     clang::isa<clang::CXXForRangeStmt>(s) || clang::isa<clang::LambdaExpr>(s)) return false;
  if(clang::isa<clang::SwitchStmt>(s)) breaks=false;
  for(const clang::Stmt *k:s->children()) if(jumpsOut(k,breaks,continues)) return true;
  return false;
}

template<class Derived> class LiveArms : public clang::RecursiveASTVisitor<Derived> {
  using Base=clang::RecursiveASTVisitor<Derived>;
  clang::ASTContext &arms;
  // The switch body being entered: control reaches it through a label only.
  const clang::CompoundStmt *labelEntered=nullptr;
  Derived &self() { return static_cast<Derived&>(*this); }
  static bool leaves(const clang::Stmt *s) {
    return clang::isa<clang::BreakStmt>(s) || clang::isa<clang::ReturnStmt>(s) || clang::isa<clang::GotoStmt>(s) ||
           clang::isa<clang::ContinueStmt>(s) || clang::isa<clang::IndirectGotoStmt>(s);
  }
  // The arm of an if with a folded condition that runs (may be null), or
  // false when both arms have to be kept.
  bool foldedArm(const clang::IfStmt *s,clang::Stmt *&keep) const {
    llvm::APSInt v;
    if(s->getConditionVariable() || !foldsToInteger(arms,s->getCond(),v)) return false;
    bool taken=v.getBoolValue();
    auto *dead=taken?s->getElse():s->getThen();
    if(!s->isConstexpr() && holdsLabel(dead)) return false;
    keep=const_cast<clang::Stmt*>(taken?s->getThen():s->getElse());
    return true;
  }
  bool forever(const clang::Expr *cond) const {
    llvm::APSInt v;
    return foldsToInteger(arms,cond,v) && v.getBoolValue();
  }
  // A full expression that never hands control on: throw, or a call of a
  // function declared noreturn.
  static bool neverReturns(const clang::Expr *e) {
    e=e->IgnoreImplicit()->IgnoreParens()->IgnoreImplicit();
    if(clang::isa<clang::CXXThrowExpr>(e)) return true;
    auto *call=clang::dyn_cast<clang::CallExpr>(e);
    auto *f=call?call->getDirectCallee():nullptr;
    return f && f->isNoReturn();
  }
  // Whether the walk over a block ends at a point control can reach; `dead`
  // is the state at its top.
  bool blockCompletes(const clang::CompoundStmt *s,bool dead) const {
    for(const clang::Stmt *k:s->body()) {
      if(dead) { if(!holdsLabel(k)) continue; dead=false; }
      dead=!completes(k);
    }
    return !dead;
  }
public:
  explicit LiveArms(clang::ASTContext &ctx):arms(ctx){}
  // False only when control provably never continues after `s`, however `s`
  // was entered (from its top or by a jump to a label inside it).
  bool completes(const clang::Stmt *s) const {
    using namespace clang;
    if(!s) return true;
    if(leaves(s)) return false;
    if(auto *e=dyn_cast<Expr>(s)) return !neverReturns(e);
    if(auto *b=dyn_cast<CompoundStmt>(s)) return blockCompletes(b,false);
    if(auto *l=dyn_cast<LabelStmt>(s)) return completes(l->getSubStmt());
    if(auto *l=dyn_cast<SwitchCase>(s)) return completes(l->getSubStmt());
    if(auto *l=dyn_cast<AttributedStmt>(s)) return completes(l->getSubStmt());
    if(auto *i=dyn_cast<IfStmt>(s)) {
      Stmt *keep=nullptr;
      if(foldedArm(i,keep)) return completes(keep);
      return !i->getElse() || completes(i->getThen()) || completes(i->getElse());
    }
    if(auto *w=dyn_cast<WhileStmt>(s))
      return w->getConditionVariable() || !forever(w->getCond()) || jumpsOut(w->getBody(),true,false);
    if(auto *f=dyn_cast<ForStmt>(s))
      return f->getConditionVariable() || (f->getCond() && !forever(f->getCond())) ||
             jumpsOut(f->getBody(),true,false) || jumpsOut(f->getInc(),true,false);
    if(auto *d=dyn_cast<DoStmt>(s)) {
      if(jumpsOut(d->getBody(),true,false)) return true;
      // The condition is never reached, or never ends the loop.
      return !(forever(d->getCond()) || (!completes(d->getBody()) && !jumpsOut(d->getBody(),false,true)));
    }
    if(auto *w=dyn_cast<SwitchStmt>(s)) {
      auto *body=dyn_cast_or_null<CompoundStmt>(w->getBody());
      if(!body || jumpsOut(body,true,false)) return true;
      bool fallback=false;
      for(auto *k=w->getSwitchCaseList();k;k=k->getNextSwitchCase()) fallback|=isa<DefaultStmt>(k);
      return !fallback || blockCompletes(body,true);
    }
    if(auto *t=dyn_cast<CXXTryStmt>(s)) {
      if(completes(t->getTryBlock())) return true;
      for(unsigned k=0;k<t->getNumHandlers();++k) if(completes(t->getHandler(k)->getHandlerBlock())) return true;
      return false;
    }
    return true;
  }
  bool TraverseCompoundStmt(clang::CompoundStmt *s) {
    bool dead=s==labelEntered;
    for(clang::Stmt *k:s->body()) {
      if(dead) { if(!holdsLabel(k)) continue; dead=false; }
      if(!self().TraverseStmt(k)) return false;
      dead=!completes(k);
    }
    return true;
  }
  bool TraverseIfStmt(clang::IfStmt *s) {
    clang::Stmt *keep=nullptr;
    if(!foldedArm(s,keep)) return Base::TraverseIfStmt(s);
    // A folded condition is not emitted either: nothing in it executes.
    if(s->getInit() && !self().TraverseStmt(s->getInit())) return false;
    return !keep || self().TraverseStmt(keep);
  }
  bool TraverseConditionalOperator(clang::ConditionalOperator *e) {
    llvm::APSInt v;
    if(!foldsToInteger(arms,e->getCond(),v)) return Base::TraverseConditionalOperator(e);
    bool taken=v.getBoolValue();
    clang::Expr *keep=taken?e->getTrueExpr():e->getFalseExpr(), *dead=taken?e->getFalseExpr():e->getTrueExpr();
    if(holdsLabel(dead)) return Base::TraverseConditionalOperator(e);
    return self().TraverseStmt(keep);
  }
  // `0 && x` and `1 || x`: x is never evaluated.
  bool shortCircuits(clang::BinaryOperator *e) {
    llvm::APSInt v;
    return foldsToInteger(arms,e->getLHS(),v) && v.getBoolValue()==(e->getOpcode()==clang::BO_LOr) &&
           !holdsLabel(e->getRHS());
  }
  bool TraverseBinLAnd(clang::BinaryOperator *e) { return shortCircuits(e) || Base::TraverseBinLAnd(e); }
  bool TraverseBinLOr(clang::BinaryOperator *e) { return shortCircuits(e) || Base::TraverseBinLOr(e); }
  bool TraverseWhileStmt(clang::WhileStmt *s) {
    llvm::APSInt v;
    if(s->getConditionVariable() || !foldsToInteger(arms,s->getCond(),v) || v.getBoolValue() || holdsLabel(s->getBody()))
      return Base::TraverseWhileStmt(s);
    return true;
  }
  bool TraverseForStmt(clang::ForStmt *s) {
    llvm::APSInt v;
    if(s->getConditionVariable() || !s->getCond() || !foldsToInteger(arms,s->getCond(),v) || v.getBoolValue() ||
       holdsLabel(s->getBody()) || holdsLabel(s->getInc())) return Base::TraverseForStmt(s);
    return !s->getInit() || self().TraverseStmt(s->getInit());
  }
  // With a constant condition control enters at one top-level label and runs
  // until the first top-level jump; the statements before and after are dead.
  bool TraverseSwitchStmt(clang::SwitchStmt *s) {
    llvm::APSInt v;
    auto *body=clang::dyn_cast_or_null<clang::CompoundStmt>(s->getBody());
    auto whole=[&] {
      // Not folded: the body is still entered through its labels only.
      auto *outer=labelEntered;
      labelEntered=body;
      bool ok=Base::TraverseSwitchStmt(s);
      labelEntered=outer;
      return ok;
    };
    if(!body || s->getConditionVariable() || !foldsToInteger(arms,s->getCond(),v) || holdsLabel(body,true))
      return whole();
    unsigned declared=0;
    for(auto *k=s->getSwitchCaseList();k;k=k->getNextSwitchCase()) ++declared;
    std::vector<clang::Stmt*> parts(body->body_begin(),body->body_end());
    int match=-1,fallback=-1; unsigned seen=0;
    for(size_t j=0;j<parts.size();++j) {
      for(clang::Stmt *st=parts[j];;) {
        auto *label=clang::dyn_cast<clang::SwitchCase>(st);
        if(!label) break;
        ++seen;
        if(auto *k=clang::dyn_cast<clang::CaseStmt>(label)) {
          if(k->caseStmtIsGNURange() || !k->getLHS() || k->getLHS()->isValueDependent()) return whole();
          if(llvm::APSInt::isSameValue(k->getLHS()->EvaluateKnownConstInt(arms),v) && match<0) match=int(j);
        } else if(fallback<0) fallback=int(j);
        st=label->getSubStmt();
        if(!st) break;
      }
    }
    if(seen!=declared) return whole();
    if(s->getInit() && !self().TraverseStmt(s->getInit())) return false;
    int entry=match>=0?match:fallback;
    if(entry<0) return true;
    for(size_t j=size_t(entry);j<parts.size();++j) {
      if(!self().TraverseStmt(parts[j])) return false;
      // Nothing in the body is a label other than its top-level cases, which
      // do not stop a run that falls through them.
      if(!completes(parts[j])) break;
    }
    return true;
  }
  // Unevaluated operands.
  bool TraverseUnaryExprOrTypeTraitExpr(clang::UnaryExprOrTypeTraitExpr *e) {
    if(!e->isArgumentType() && !e->isTypeDependent() && !e->getArgumentExpr()->isTypeDependent() &&
       !(e->getKind()==clang::UETT_SizeOf && e->getArgumentExpr()->getType()->isVariablyModifiedType())) return true;
    return Base::TraverseUnaryExprOrTypeTraitExpr(e);
  }
  bool TraverseTypeOfExprTypeLoc(clang::TypeOfExprTypeLoc tl) {
    auto *e=tl.getUnderlyingExpr();
    if(e && !e->isTypeDependent() && !e->getType()->isVariablyModifiedType()) return true;
    return Base::TraverseTypeOfExprTypeLoc(tl);
  }
  bool TraverseTypeOfExprType(clang::TypeOfExprType *t) {
    auto *e=t->getUnderlyingExpr();
    if(e && !e->isTypeDependent() && !e->getType()->isVariablyModifiedType()) return true;
    return Base::TraverseTypeOfExprType(t);
  }
  bool TraverseDecltypeTypeLoc(clang::DecltypeTypeLoc) { return true; }
  bool TraverseDecltypeType(clang::DecltypeType *) { return true; }
  bool TraverseCXXNoexceptExpr(clang::CXXNoexceptExpr *) { return true; }
  bool TraverseCXXTypeidExpr(clang::CXXTypeidExpr *e) {
    if(!e->isTypeOperand() && !e->isTypeDependent() && !e->getExprOperand()->isTypeDependent() &&
       !e->isPotentiallyEvaluated()) return true;
    return Base::TraverseCXXTypeidExpr(e);
  }
  bool TraverseGenericSelectionExpr(clang::GenericSelectionExpr *e) {
    if(e->isResultDependent()) return Base::TraverseGenericSelectionExpr(e);
    return self().TraverseStmt(e->getResultExpr());
  }
  bool TraverseChooseExpr(clang::ChooseExpr *e) {
    if(e->isConditionDependent()) return Base::TraverseChooseExpr(e);
    return self().TraverseStmt(e->getChosenSubExpr());
  }
  bool TraverseCallExpr(clang::CallExpr *e) {
    switch(e->getBuiltinCallee()) {
      case clang::Builtin::BI__builtin_constant_p: case clang::Builtin::BI__builtin_object_size:
      case clang::Builtin::BI__builtin_dynamic_object_size: case clang::Builtin::BI__builtin_assume:
        return true;
      default: return Base::TraverseCallExpr(e);
    }
  }
};
} // namespace leesa
