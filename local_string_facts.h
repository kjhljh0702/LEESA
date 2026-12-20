// Local facts on the unique reachable CFG prefix of a stand-alone write.
#pragma once
#include "clang/Analysis/CFG.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Attr.h"
#include "returned_strings.h"
#include <map>
#include <set>

namespace leesa {
using namespace clang;
struct StringInterval {
  uint64_t lo=0;
  llvm::Optional<uint64_t> hi;
  bool useful() const {return lo || hi.hasValue();}
};
struct ActualString {
  llvm::Optional<uint64_t> length, capacity;
  StringInterval range;
};
using StringInputs = std::map<const ParmVarDecl *,ActualString>;
class LocalStringFacts {
  using Num = llvm::Optional<uint64_t>;
  ASTContext &ctx;
  bool useReturns;
  bool useIntervals;
  std::map<const Stmt *,StringInterval> edgeLengths;
  const FunctionDecl *last = nullptr;
  std::unique_ptr<CFG> graph;
  std::set<const CFGBlock *> reachable;
  std::map<const Stmt *,std::pair<const CFGBlock *,unsigned>> positions;
  std::vector<const Stmt *> prefix;
  const FunctionDecl *owner=nullptr;
  const StringInputs *inputs=nullptr;
  bool fromEntry=false;
  mutable bool readEntry=false;

  const VarDecl *variable(const Expr *e) const {
    auto *d=dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts());
    auto *v=d?dyn_cast<VarDecl>(d->getDecl()):nullptr;
    if(!v || !v->hasLocalStorage() || v->getType().isVolatileQualified()) return nullptr;
    auto t=v->getType();
    auto *a=ctx.getAsArrayType(t);
    if(!t->isPointerType() && !a) return nullptr;
    auto elem=a?a->getElementType():t->getPointeeType();
    return elem->isCharType() && !elem.isVolatileQualified()?v:nullptr;
  }
  Num integer(const Expr *e) const {
    Expr::EvalResult r;
    if(e->isValueDependent() || e->HasSideEffects(ctx) || !e->EvaluateAsInt(r,ctx)) return {};
    auto n=r.Val.getInt();
    if(n.isNegative() || n.getActiveBits()>63) return {};
    return n.getZExtValue();
  }
  static bool builtin(const CallExpr *call,llvm::StringRef name,unsigned args) {
    auto *fn=call->getDirectCallee();
    return fn && fn->getIdentifier() && fn->getBuiltinID() && !fn->hasBody() &&
           fn->getName()==name && call->getNumArgs()==args;
  }
  bool readOnly(const Expr *e) const {
    if(!e->HasSideEffects(ctx)) return true;
    e=e->IgnoreParenImpCasts();
    if(auto *b=dyn_cast<BinaryOperator>(e))
      return (b->getOpcode()==BO_Mul || b->getOpcode()==BO_Add || b->getOpcode()==BO_Sub) &&
             readOnly(b->getLHS()) && readOnly(b->getRHS());
    auto *q=dyn_cast<CallExpr>(e);
    return q && builtin(q,"strlen",1) && variable(q->getArg(0));
  }
  void recordGuard(const CFGBlock *pred,const CFGBlock *next) {
    auto *stmt=dyn_cast_or_null<IfStmt>(pred->getTerminatorStmt());
    if(!stmt || pred->succ_size()!=2 || !stmt->getCond()) return;
    auto it=pred->succ_begin();
    auto *yes=(it++)->getReachableBlock(),*no=it->getReachableBlock();
    if(!yes || !no || yes==no || (yes!=next && no!=next)) return;
    auto *cmp=dyn_cast<BinaryOperator>(stmt->getCond()->IgnoreParenImpCasts());
    if(!cmp || !cmp->isComparisonOp()) return;
    auto op=cmp->getOpcode();
    auto *lhs=cmp->getLHS(),*rhs=cmp->getRHS();
    auto *call=dyn_cast<CallExpr>(lhs->IgnoreParens());
    if(!call) {
      std::swap(lhs,rhs); op=BinaryOperator::reverseComparisonOp(op);
      call=dyn_cast<CallExpr>(lhs->IgnoreParens());
    }
    if(!call || !builtin(call,"strlen",1) || !variable(call->getArg(0)) ||
       !ctx.hasSameUnqualifiedType(lhs->getType(),ctx.getSizeType())) return;
    auto n=integer(rhs);
    if(!n) return;
    if(next==no) op=BinaryOperator::negateComparisonOp(op);
    StringInterval r;
    switch(op) {
      case BO_LT: if(!*n) return; r.hi=*n-1;break;
      case BO_LE:r.hi=*n;break;
      case BO_EQ:r.lo=*n;r.hi=*n;break;
      case BO_GE:r.lo=*n;break;
      case BO_GT:r.lo=*n+1;break;
      default:return;
    }
    edgeLengths.emplace(call,r);
  }
  void build(const FunctionDecl *f) {
    last=f; positions.clear(); reachable.clear();
    CFG::BuildOptions opts;
    opts.AddImplicitDtors=true; opts.AddTemporaryDtors=true; opts.AddEHEdges=true; opts.AddLifetime=true;
    opts.setAlwaysAdd(Stmt::CallExprClass);
    graph=CFG::buildCFG(f,f->getBody(),&ctx,opts);
    if(!graph) return;
    std::vector<const CFGBlock *> work{&graph->getEntry()};
    while(!work.empty()) {
      auto *b=work.back(); work.pop_back();
      if(!reachable.insert(b).second) continue;
      unsigned index=0;
      for(auto el:*b) {
        if(auto s=el.getAs<CFGStmt>()) {
          if(isa<CallExpr>(s->getStmt()) && !positions.emplace(s->getStmt(),std::make_pair(b,index)).second)
            positions[s->getStmt()].first=nullptr;
        }
        ++index;
      }
      for(auto it=b->succ_begin();it!=b->succ_end();++it)
        if(auto *next=it->getReachableBlock()) work.push_back(next);
    }
  }
  bool plain(const VarDecl *v) const {
    auto t=v->getType();
    return v->hasLocalStorage() && !t.isVolatileQualified() && !t->isVariablyModifiedType() &&
           !v->hasAttr<CleanupAttr>() && ctx.getBaseElementType(t)->isScalarType() &&
           (!v->getInit() || !v->getInit()->HasSideEffects(ctx));
  }
  Num arrayCapacity(const Expr *e) const {
    auto *v=variable(e);
    if(!v || !v->getType()->isArrayType()) return {};
    auto *a=ctx.getAsConstantArrayType(v->getType());
    return a && a->getSize().getActiveBits()<=63?Num(a->getSize().getZExtValue()):Num{};
  }
  Num originCapacity(const Expr *e, bool used) const {
    if(auto n=arrayCapacity(e)) return n;
    if(!used) return {}; // A possibly-null allocation is not a live object.
    e=e->IgnoreParenImpCasts();
    while(auto *cast=dyn_cast<ExplicitCastExpr>(e)) {
      if((cast->getCastKind()!=CK_BitCast && cast->getCastKind()!=CK_NoOp) ||
         !cast->getType()->isPointerType() || !cast->getSubExpr()->getType()->isPointerType()) return {};
      e=cast->getSubExpr()->IgnoreParenImpCasts();
    }
    if(auto *q=dyn_cast<CallExpr>(e)) {
      if(builtin(q,"malloc",1) || builtin(q,"__builtin_alloca",1)) return integer(q->getArg(0));
      if(builtin(q,"calloc",2)) {
        auto a=integer(q->getArg(0)), b=integer(q->getArg(1));
        if(a && b && (!*b || *a<=INT64_MAX / *b)) return *a * *b;
      }
    }
    if(auto *n=dyn_cast<CXXNewExpr>(e))
      if(n->isArray() && n->getArraySize() && n->getAllocatedType()->isCharType() &&
         n->getNumPlacementArgs()==0 && n->getOperatorNew() && n->getOperatorNew()->isReplaceableGlobalAllocationFunction())
        return integer(*n->getArraySize());
    return {};
  }
  Num returnedLength(const Expr *expr,size_t start) const {
    if(!useReturns) return {};
    auto r=returnedBytes(ctx,expr);
    if(!r || r->lo!=r->hi) return {};
    if(r->parameter<0) return r->lo;
    auto *call=cast<CallExpr>(expr->IgnoreParenImpCasts());
    for(auto *arg:call->arguments()) if(arg->HasSideEffects(ctx)) return {};
    auto *actual=call->getArg(r->parameter);
    // Skip only this call's own CFG element on the way back to its input.
    if(start<prefix.size() && prefix[start]==call) ++start;
    auto cap=arrayCapacity(actual);
    // On a defined normal return, this helper has stored through the same
    // actual. Still prove its allocation size independently of that store.
    if(!cap) cap=fact(actual,true,start,5);
    return cap && *cap>=r->requiredCapacity?Num(r->lo):Num{};
  }
  Num fact(const Expr *expr,bool capacity,size_t start=0,unsigned liveCopyBudget=0) const {
    auto *var=variable(expr);
    if(!var) return {};
    Num terminator;
    bool observedUse=liveCopyBudget>0;
    auto capacityAt=[&](const Expr *rhs,size_t next)->Num {
      if(auto n=originCapacity(rhs,observedUse)) return n;
      if(liveCopyBudget>1 && variable(rhs))
        return fact(rhs,true,next,liveCopyBudget-1);
      return {};
    };
    for(size_t j=start;j<prefix.size();++j) {
      auto *s=prefix[j];
      if(auto *decl=dyn_cast<DeclStmt>(s)) {
        if(!decl->isSingleDecl()) return {};
        auto *v=dyn_cast<VarDecl>(decl->getSingleDecl());
        if(v==var && capacity && v->getInit()) return capacityAt(v->getInit(),j+1);
        if(v==var && !capacity && !terminator && v->getInit() && var->getType()->isPointerType())
          if(auto n=returnedLength(v->getInit(),j+1)) return n;
        if(!v || !plain(v)) return {};
        if(v!=var) continue;
        if(!v->getInit()) return {};
        if(capacity) return {};
        auto *lit=dyn_cast<StringLiteral>(v->getInit()->IgnoreParenImpCasts());
        auto *a=ctx.getAsConstantArrayType(v->getType());
        if(!a || !lit || lit->getCharByteWidth()!=1 || terminator) return {};
        auto len=lit->getBytes().split('\0').first.size();
        return a->getSize().getLimitedValue()>len?Num(len):Num{};
      }
      auto *e=dyn_cast<Expr>(s);
      if(!e) return {};
      if(auto *q=dyn_cast<CallExpr>(e)) {
        if(builtin(q,"strlen",1) && readOnly(q->getArg(0))) continue;
        if(!builtin(q,"memset",3)) return {};
        auto *dest=variable(q->getArg(0));
        auto n=integer(q->getArg(2)), byte=integer(q->getArg(1));
        if(!dest || !n || !byte) return {};
        if(capacity && (dest==var || dest->getType()->isArrayType())) {
          observedUse|=(dest==var && *n>0); continue;
        }
        if(inputs && isa<ParmVarDecl>(var) && dest->getType()->isArrayType()) continue;
        if(!capacity && dest==var && *n) {
          if((*byte & 255)==0) return 0;
          if(terminator && *n>=*terminator) return terminator;
        }
        return {};
      }
      if(auto *a=dyn_cast<BinaryOperator>(e)) {
        if(a->getOpcode()==BO_Assign) {
          if(capacity && variable(a->getLHS())==var) return capacityAt(a->getRHS(),j+1);
          if(!capacity && !terminator && variable(a->getLHS())==var && !(inputs && isa<ParmVarDecl>(var)))
            return returnedLength(a->getRHS(),j+1);
          auto *sub=dyn_cast<ArraySubscriptExpr>(a->getLHS()->IgnoreParenImpCasts());
          if(!sub) return {};
          auto *base=variable(sub->getBase());
          auto i=integer(sub->getIdx()), val=integer(a->getRHS());
          if(!base || !i || !val) return {};
          if(capacity && (base==var || base->getType()->isArrayType())) {
            observedUse|=(base==var); continue;
          }
          if(inputs && isa<ParmVarDecl>(var) && base->getType()->isArrayType()) continue;
          if(!capacity && base==var && !terminator && *val==0) {
            if(!*i) return 0;
            terminator=i; continue;
          }
          return {};
        }
      }
      if(!readOnly(e)) return {};
    }
    if(inputs && fromEntry && !terminator)
      if(auto *p=dyn_cast<ParmVarDecl>(var)) {
        auto i=inputs->find(p);
        if(i!=inputs->end()) {
          auto n=capacity?i->second.capacity:i->second.length;
          if(n) readEntry=true;
          return n;
        }
      }
    return {};
  }
public:
  explicit LocalStringFacts(ASTContext &c,bool returns=true,bool intervals=false):
    ctx(c),useReturns(returns),useIntervals(intervals){}
  const FunctionDecl *function() const { return owner; }
  bool canUseEntry() const { return fromEntry; }
  void bind(const StringInputs *actuals) {inputs=actuals; readEntry=false;}
  bool usedInput() const {return readEntry;}
  void begin(const CallExpr *call) {
    prefix.clear(); edgeLengths.clear(); inputs=nullptr; owner=nullptr; fromEntry=false;
    if(ctx.getCharWidth()!=8) return;
    for(auto *a:call->arguments()) if(!readOnly(a)) return;
    auto parents=ctx.getParents(*call);
    if(parents.size()!=1 || !parents[0].get<CompoundStmt>()) return;
    auto node=parents[0];
    const FunctionDecl *fn=nullptr;
    for(unsigned i=0;i<96 && !fn;++i) {
      auto next=ctx.getParents(node);
      if(next.size()!=1) return;
      node=next[0]; fn=node.get<FunctionDecl>();
    }
    if(!fn || fn->isDependentContext() || !fn->hasBody()) return;
    if(fn!=last) build(fn);
    auto it=positions.find(call);
    if(it==positions.end()) return;
    auto *b=it->second.first;
    if(!b) return;
    owner=fn;
    unsigned end=it->second.second;
    std::set<const CFGBlock *> seen;
    bool straight=true;
    while(b && seen.insert(b).second && seen.size()<=32) {
      while(end) {
        auto el=(*b)[--end].getAs<CFGStmt>();
        if(!el || prefix.size()>=256) return;
        prefix.push_back(el->getStmt());
      }
      if(b==&graph->getEntry()) { fromEntry=straight; return; }
      const CFGBlock *prev=nullptr;
      for(auto p=b->pred_begin();p!=b->pred_end();++p) {
        auto *candidate=p->getReachableBlock();
        if(!candidate || !reachable.count(candidate)) continue;
        if(prev && prev!=candidate) return;
        prev=candidate;
      }
      if(useIntervals && prev && !seen.count(prev)) recordGuard(prev,b);
      b=prev;
      if(b) {
        end=b->size();
        // A caller's facts must not be combined with a callee path requiring
        // an unverified predicate. Local-only reasoning still sees this prefix.
        if(b->getTerminatorStmt()) {
          unsigned successors=0;
          for(auto p=b->succ_begin();p!=b->succ_end();++p)
            successors+=p->getReachableBlock()!=nullptr;
          if(successors>1) straight=false;
        }
      }
    }
  }
  Num length(const Expr *e) const {return fact(e,false);}
  StringInterval lengthInterval(const Expr *e) const {
    auto *v=variable(e);
    if(!useIntervals || !v) return {};
    for(auto *s:prefix) {
      if(auto *d=dyn_cast<DeclStmt>(s)) {
        if(!d->isSingleDecl()) return {};
        auto *other=dyn_cast<VarDecl>(d->getSingleDecl());
        if(!other || other==v || !plain(other)) return {};
        continue;
      }
      auto *x=dyn_cast<Expr>(s);
      if(!x) return {};
      if(auto *q=dyn_cast<CallExpr>(x)) {
        if(!builtin(q,"strlen",1) || !readOnly(q->getArg(0))) return {};
        auto it=edgeLengths.find(q);
        if(variable(q->getArg(0))==v && it!=edgeLengths.end()) return it->second;
        continue;
      }
      if(auto *a=dyn_cast<BinaryOperator>(x)) if(a->getOpcode()==BO_Assign) {
        auto *sub=dyn_cast<ArraySubscriptExpr>(a->getLHS()->IgnoreParens());
        if(!sub || variable(sub->getBase())!=v || !sub->getType()->isCharType() ||
           sub->getType().isVolatileQualified()) return {};
        auto nul=integer(a->getRHS()),idx=integer(sub->getIdx());
        if(!idx || !nul || *nul!=0) return {};
        auto cap=arrayCapacity(sub->getBase());
        if(cap && *idx>=*cap) return {};
        // The preceding store establishes a terminator, not an exact length.
        return {0,*idx};
      }
      if(!readOnly(x)) return {};
    }
    if(inputs && fromEntry) if(auto *p=dyn_cast<ParmVarDecl>(v)) {
      auto it=inputs->find(p);
      if(it!=inputs->end() && it->second.range.useful()) {
        readEntry=true;return it->second.range;
      }
    }
    return {};
  }
  StringInterval countInterval(const Expr *e) const {
    if(!useIntervals) return {};
    e=e->IgnoreParens();
    if(!ctx.hasSameUnqualifiedType(e->getType(),ctx.getSizeType())) return {};
    uint64_t add=0;
    if(auto *b=dyn_cast<BinaryOperator>(e)) {
      if(b->getOpcode()!=BO_Add) return {};
      auto *value=b->getLHS();
      auto n=integer(b->getRHS());
      if(!n) {n=integer(value);value=b->getRHS();}
      if(!n || *n!=1) return {};
      add=1;e=value->IgnoreParens();
    }
    auto *q=dyn_cast<CallExpr>(e);
    if(!q || !builtin(q,"strlen",1)) return {};
    auto r=lengthInterval(q->getArg(0));
    if(!r.useful()) return {};
    // On a defined strlen read, the terminating byte must also fit in
    // the object. Thus strlen + 1 is representable in size_t.
    if(add) {++r.lo;if(r.hi) ++*r.hi;}
    return r;
  }
  Num bound(const Expr *e) const {return fact(e,true);}
  Num strlenValue(const Expr *e) const {
    e=e->IgnoreParens();
    if(auto *q=dyn_cast<CallExpr>(e)) return builtin(q,"strlen",1)?length(q->getArg(0)):Num{};
    auto *b=dyn_cast<BinaryOperator>(e);
    if(!b || !b->getType()->isUnsignedIntegerType() || ctx.getIntWidth(b->getType())>64) return {};
    if(b->getOpcode()!=BO_Add && b->getOpcode()!=BO_Sub && b->getOpcode()!=BO_Mul) return {};
    // Do not strip casts: in particular, a narrowed strlen is not the original length.
    auto a=integer(b->getLHS()), z=integer(b->getRHS());
    if(a && z) return {};
    if(!a) a=strlenValue(b->getLHS());
    if(!z) z=strlenValue(b->getRHS());
    if(!a || !z) return {};
    unsigned bits=ctx.getIntWidth(b->getType());
    uint64_t limit=UINT64_MAX>>(64-bits);
    if(b->getOpcode()==BO_Add) return *a<=limit-*z?Num(*a+*z):Num{};
    if(b->getOpcode()==BO_Sub) return *a>=*z?Num(*a-*z):Num{};
    return !*z || *a<=limit / *z?Num(*a * *z):Num{};
  }
};
} // namespace leesa
