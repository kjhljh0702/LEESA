// Plain loads and stores, for call_extents_joins.cpp (included after
// extent_strings.h, once Objects, Returning and Live are defined).
//
// The pointer of a non-volatile load or store is decomposed over GEPs and
// casts into  base + c + scale*idx  with at most one variable index. The base
// is resolved by Objects::pointer() (joins, parameters through the calling
// chain, returns, memory cells), which gives the room left in the enclosing
// object (the largest over joined origins) and the base's distance from the
// object's start (also the largest), or a distance before the object.
//
// R1, tier "must": the index takes a finite set of constants (Objects::values:
// constants, PHI/select, casts and arithmetic, parameters bound by the chain,
// returns of defined callees, memory cells), and every member that can reach
// the access addresses bytes outside the object, all in one direction
// (access_exceeds: the access ends past the object; access_before_start: it
// starts before it). A member is dropped only when the access block cannot
// be reached with the index's root value fixed to it:
//   - the root is the one varying value under casts and arithmetic with
//     constants; it is fixed only when it is a parameter or an instruction
//     outside every CFG cycle, so each execution of the frame computes it at
//     most once and every condition that reads it, in SSA or through a
//     memory cell, sees that value;
//   - reachability folds every branch and switch whose condition has one
//     value in the context with the root fixed; a call that never returns
//     ends its block.
// Claim: if the access executes in the stated calling context, it leaves the
// enclosing object. Further conditions on a claim:
//   - context: the access block, and each call of the chain in its frame, is
//     reachable in the folded CFG of that frame;
//   - with no caller frame, no call that may not return (an unknown
//     function, an exit-like helper not declared noreturn) lies between a
//     folded branch and the access: `if(i>=N) die("bad"); a[i]` is not
//     claimed for i == N;
//   - with caller frames, the access and every call of the chain are
//     unavoidable in their frames (the reconvergence test with folded edges
//     removed and terminating loops counted as passing), and every call
//     before them in their frames returns (Returning::clear).
// The object is always the whole allocation, never a member, so flexible
// array members, the struct hack and header-before-payload pointers are
// bounded by what was really allocated.
//
// R2, tier "potential": the index derives from a libc numeric input (a call
// of atoi/atol/atoll/strtol/strtoll/strtoul/strtoull with their full result
// range, rand/random/lrand48 with [0, RAND_MAX] of glibc, mrand48 with
// [-2^31, 2^31), or a load of a stack integer whose address only goes to the
// variadic arguments of scanf/fscanf/sscanf), through casts, arithmetic
// (ConstantRange), PHI/select, parameters and returns. The interval R starts
// as the contract range and is cut by every dominating branch edge that
// compares the value (or a load of the same scanf cell with no writer in
// between) with a constant. Claim (STATEMENT below): every value in R is
// permitted by the documented contract of the libc source and passes every
// comparison the program makes on the index before the access, and some
// value in R is out of bounds. It does not prove the path is taken. The rule
// abstains when the value, or an intermediate of it, meets any other
// comparison, a switch, a store or a call (other than the one that passes it
// down the chain) at a point that can reach the access.
//
// Assumptions, as everywhere in this tool: no undefined behaviour before the
// access, no data race on the cells read, and calls that the walk passes
// return normally (an unknown call is only allowed where its return does not
// decide which index reaches the access). The scanf cell model assumes the
// scanf family does not keep the pointer.
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include <deque>
#include <memory>

static const char *POTENTIAL_STATEMENT=
  "every value in interval R is permitted by the documented contract of the libc source and passes every "
  "comparison the program makes on the index before the access, and some value in R is out of bounds. "
  "It does not prove the path is taken.";

struct Linear { const Value *base=nullptr; int64_t off=0; const Value *idx=nullptr; int64_t scale=0; bool ok=false; };
// base + off + scale*idx, idx sign-extended to 64 bits as a GEP index is.
static Linear linear(const Value *p,const DataLayout &dl) {
  Linear r;
  for(unsigned guard=0;guard<16;++guard) {
    p=p->stripPointerCasts();
    auto *g=dyn_cast<GEPOperator>(p);
    if(!g) { r.base=p; r.ok=true; return r; }
    if(g->getType()->isVectorTy() || dl.getIndexTypeSizeInBits(g->getType())!=64) return r;
    for(auto it=gep_type_begin(g),e=gep_type_end(g);it!=e;++it) {
      const Value *op=it.getOperand();
      if(op->getType()->isVectorTy()) return r;
      if(auto *st=it.getStructTypeOrNull()) {
        r.off+=int64_t(dl.getStructLayout(st)->getElementOffset(unsigned(cast<ConstantInt>(op)->getZExtValue())));
        continue;
      }
      Type *t=it.getIndexedType();
      if(!t->isSized()) return r;
      int64_t size=int64_t(dl.getTypeAllocSize(t));
      if(auto *c=dyn_cast<ConstantInt>(op)) {
        if(c->getValue().getMinSignedBits()>40) return r;
        r.off+=c->getSExtValue()*size; continue;
      }
      if(!size) continue;
      if(r.idx || !op->getType()->isIntegerTy() || op->getType()->getIntegerBitWidth()>64) return r;
      r.idx=op; r.scale=size;
    }
    if(r.off>(int64_t(1)<<44) || r.off<-(int64_t(1)<<44)) return r;
    p=g->getPointerOperand();
  }
  return r;
}
// The one varying value under casts and arithmetic with a constant.
static const Value *root_of(const Value *v) {
  for(unsigned guard=0;guard<16;++guard) {
    if(isa<SExtInst>(v) || isa<ZExtInst>(v) || isa<TruncInst>(v)) { v=cast<CastInst>(v)->getOperand(0); continue; }
    if(auto *b=dyn_cast<BinaryOperator>(v)) {
      if(isa<ConstantInt>(b->getOperand(1))) { v=b->getOperand(0); continue; }
      if(isa<ConstantInt>(b->getOperand(0))) { v=b->getOperand(1); continue; }
    }
    break;
  }
  return v;
}
static bool named(const CallBase *c,std::initializer_list<const char*> names) {
  if(!c || !library_call(*c)) return false;
  for(auto *n:names) if(c->getCalledFunction()->getName()==n) return true;
  return false;
}
// The documented result range of a libc numeric input, or None.
static Optional<ConstantRange> source_range(const Value *v) {
  auto *c=dyn_cast<CallInst>(v);
  if(!c || !c->getType()->isIntegerTy() || c->getType()->getIntegerBitWidth()>64) return None;
  unsigned w=c->getType()->getIntegerBitWidth();
  if(named(c,{"atoi","atol","atoll","strtol","strtoll","strtoul","strtoull"})) return ConstantRange::getFull(w);
  // glibc: RAND_MAX is 2^31-1; random() and lrand48() return [0, 2^31).
  if(named(c,{"rand","random","lrand48"}) && w>=32) return ConstantRange(APInt(w,0),APInt(w,uint64_t(1)<<31));
  if(named(c,{"mrand48"}) && w>=32) return ConstantRange(APInt(w,uint64_t(-(int64_t(1)<<31)),true),APInt(w,uint64_t(1)<<31));
  return None;
}
static bool scanf_like(const CallBase *c) {
  return named(c,{"scanf","fscanf","sscanf","__isoc99_scanf","__isoc99_fscanf","__isoc99_sscanf"});
}

struct Accesses {
  Module &m; Objects &ob; const Returning &rets; const Live &live;
  std::map<const Function*,Chain> &callers;
  const DataLayout &dl;
  // Work spent: folds and pointer queries. Past the limit no more accesses are examined.
  uint64_t work=0; bool spent=false;
  static constexpr uint64_t LIMIT=3000000;
  unsigned examined=0, candidates=0;
  Accesses(Module &mod,Objects &o,const Returning &r,const Live &l,std::map<const Function*,Chain> &c)
    :m(mod),ob(o),rets(r),live(l),callers(c),dl(mod.getDataLayout()) { find_total(); }

  struct Fn {
    DominatorTree dt; LoopInfo li; AssumptionCache ac; std::unique_ptr<ScalarEvolution> se;
    std::map<const Loop*,bool> ends; std::map<const BasicBlock*,bool> cycle; bool natural=true;
    Fn(Function &f,TargetLibraryInfo &tli):dt(f),li(dt),ac(f),se(new ScalarEvolution(f,tli,ac,dt,li)) {
      SmallVector<std::pair<const BasicBlock*,const BasicBlock*>,8> back;
      FindFunctionBackedges(f,back);
      for(auto &e:back) {
        auto *l=li.getLoopFor(e.second);
        if(!l || l->getHeader()!=e.second || !l->contains(e.first)) natural=false;
      }
    }
  };
  std::map<const Function*,std::unique_ptr<Fn>> fns;
  Fn &fn(const Function *f) {
    auto &p=fns[f];
    if(!p) p.reset(new Fn(*const_cast<Function*>(f),ob.tli));
    return *p;
  }
  // The block lies on a CFG cycle.
  bool cyclic(const BasicBlock *b) {
    auto &cache=fn(b->getParent()).cycle;
    auto it=cache.find(b);
    if(it!=cache.end()) return it->second;
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo(succ_begin(b),succ_end(b));
    bool found=false;
    while(!todo.empty() && !found) {
      auto *x=todo.back(); todo.pop_back();
      if(x==b) found=true;
      else if(seen.insert(x).second) for(auto *s:successors(x)) todo.push_back(s);
    }
    return cache[b]=found;
  }
  // A loop that is left on every execution: natural, br/switch only, every
  // call returns and every instruction hands on (Returning::completes), and
  // it and every loop inside it have a computable backedge-taken count.
  bool terminates(const Loop *l) {
    auto &f=fn(l->getHeader()->getParent());
    auto it=f.ends.find(l);
    if(it!=f.ends.end()) return it->second;
    bool ok=f.natural && rets.completes(*l);
    for(auto *b:l->blocks()) if(ok && !isa<BranchInst>(b->getTerminator()) && !isa<SwitchInst>(b->getTerminator())) ok=false;
    if(ok) for(auto *inner:l->getLoopsInPreorder())
      if(isa<SCEVCouldNotCompute>(f.se->getBackedgeTakenCount(inner))) { ok=false; break; }
    return f.ends[l]=ok;
  }
  // Successors of a block in the context (a condition with one value picks one).
  void succs(const BasicBlock *b,const Ctx &ctx,std::vector<const BasicBlock*> &out) {
    ++work;
    ob.successors_of(b,ctx,2000,out);
  }
  static bool stopped(const BasicBlock *b,const Returning &rets) {
    for(auto &i:*b) if(auto *c=dyn_cast<CallInst>(&i)) if(rets.stops(*c)) return true;
    return false;
  }
  // Blocks reachable from the entry with folded conditions, and each one's
  // folded successors. False: too large to tell (nothing may be concluded
  // from what is not reached).
  struct Graph { std::map<const BasicBlock*,std::vector<const BasicBlock*>> next; };
  bool reach(const Function *f,const Ctx &ctx,Graph &g) {
    if(f->size()>3000) return false;
    std::vector<const BasicBlock*> todo{&f->getEntryBlock()};
    while(!todo.empty()) {
      auto *b=todo.back(); todo.pop_back();
      if(g.next.count(b)) continue;
      auto &out=g.next[b];
      if(stopped(b,rets)) continue;
      succs(b,ctx,out);
      for(auto *s:out) todo.push_back(s);
    }
    return true;
  }
  // An allocation-failure exit: the block ends the process (a call that never
  // returns, then `unreachable`) and is entered only from branches taken when
  // a pointer just returned by an allocation function is null. Such a path
  // does not depend on any value the context fixes.
  bool alloc_failure(const BasicBlock *x) {
    if(!isa<UnreachableInst>(x->getTerminator()) || !stopped(x,rets) || pred_empty(x)) return false;
    for(auto *p:predecessors(x)) {
      auto *br=dyn_cast<BranchInst>(p->getTerminator());
      auto *cmp=br && br->isConditional()?dyn_cast<ICmpInst>(br->getCondition()):nullptr;
      if(!cmp || !cmp->isEquality() || br->getSuccessor(0)==br->getSuccessor(1)) return false;
      const Value *v=cmp->getOperand(0), *n=cmp->getOperand(1);
      if(isa<ConstantPointerNull>(v)) std::swap(v,n);
      if(!isa<ConstantPointerNull>(n) || !ob.heap(v->stripPointerCasts())) return false;
      bool null_way=(cmp->getPredicate()==ICmpInst::ICMP_EQ)==(br->getSuccessor(0)==x);
      if(!null_way) return false;
    }
    return true;
  }
  // Returning::returns(), the C99 scanf entry points of glibc, and a call
  // that reaches a function that always returns through an alias or a
  // compatible cast (Objects::target(): complete-object constructors).
  bool returns(const CallInst &c) const {
    if(isa<IntrinsicInst>(c)) return !rets.stops(c);
    if(rets.returns(c) || scanf_like(&c)) return true;
    const Function *f=ob.target(&c);
    return f && total.count(f) && !c.doesNotReturn() && !c.isInlineAsm();
  }
  // Bodies that run when called (Objects::walkable, so also ODR bodies) and
  // that come back on every execution: br/switch/ret only, every call
  // returns (returns(), with this set), every cycle a counted natural loop.
  std::set<const Function*> total;
  void find_total() {
    std::map<const Function*,bool> finite;
    for(bool changed=true;changed;) {
      changed=false;
      for(auto &f:m) if(!total.count(&f) && ob.walkable(&f)) {
        bool ok=true;
        std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{&f.getEntryBlock()};
        while(ok && !todo.empty()) {
          auto *b=todo.back(); todo.pop_back();
          if(!seen.insert(b).second) continue;
          auto *end=b->getTerminator();
          if(!isa<ReturnInst>(end) && !isa<BranchInst>(end) && !isa<SwitchInst>(end)) ok=false;
          for(auto &i:*b) if(auto *c=dyn_cast<CallInst>(&i)) if(!returns(*c)) ok=false;
          for(auto *x:successors(b)) todo.push_back(x);
        }
        if(!ok) continue;
        auto it=finite.find(&f);
        if(it==finite.end()) it=finite.emplace(&f,rets.bounded(f)).first;
        if(it->second) changed|=total.insert(&f).second;
      }
    }
  }
  // Returning::clear() over the folded CFG of the context, except that the
  // calls of an allocation-failure exit do not count: every other call
  // executed between the entry and `site` returns.
  bool clear(const Instruction &site,const Ctx &ctx) {
    auto *sb=site.getParent();
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{&sb->getParent()->getEntryBlock()};
    while(!todo.empty()) {
      auto *b=todo.back(); todo.pop_back();
      if(!seen.insert(b).second) continue;
      if(seen.size()>3000) return false;
      if(b!=sb && alloc_failure(b)) continue;
      for(auto &i:*b) {
        if(&i==&site) break;
        if(auto *c=dyn_cast<CallInst>(&i)) if(!returns(*c)) return false;
        if(isa<InvokeInst>(&i)) return false;
      }
      if(b!=sb) succs(b,ctx,todo);
    }
    return true;
  }
  // Every path from the entry reaches `site` (reconverges() with folded edges
  // removed; a loop that terminates and whose exits all lead to the site
  // leads there as well; an allocation-failure exit is no way around it).
  // Calls on the way are clear()'s matter.
  // `forced`: branches taken one way by assumption (the comparisons a potential claim is conditional on).
  bool unavoidable(const BasicBlock *site,const Ctx &ctx,const std::map<const BasicBlock*,const BasicBlock*> *forced=nullptr) {
    const Function *f=site->getParent();
    if(f->size()>3000) return false;
    const auto *entry=&f->getEntryBlock();
    std::map<const BasicBlock*,std::vector<const BasicBlock*>> next;
    auto out=[&](const BasicBlock *b) -> const std::vector<const BasicBlock*>& {
      auto it=next.find(b);
      if(it==next.end()) {
        std::vector<const BasicBlock*> v;
        auto f=forced?forced->find(b):std::map<const BasicBlock*,const BasicBlock*>::const_iterator();
        if(forced && f!=forced->end()) v.push_back(f->second); else succs(b,ctx,v);
        it=next.emplace(b,std::move(v)).first;
      }
      return it->second;
    };
    std::set<const BasicBlock*> proven{site};
    std::vector<const BasicBlock*> work{site};
    for(auto &b:*f) if(&b!=site && alloc_failure(&b)) proven.insert(&b);
    auto &info=fn(f);
    auto order=info.li.getLoopsInPreorder();
    std::vector<const Loop*> loops(order.begin(),order.end());
    std::set<const Loop*> done;
    unsigned checks=0;
    for(;;) {
      while(!work.empty()) {
        auto *b=work.back(); work.pop_back();
        if(b==entry) return true;
        for(auto *pred:predecessors(b)) {
          if(proven.count(pred)) continue;
          if(++checks>8192) return false;
          auto *end=pred->getTerminator();
          if(!isa<BranchInst>(end) && !isa<SwitchInst>(end)) continue;
          bool all=true;
          for(auto *s:out(pred)) if(!proven.count(s)) { all=false;break; }
          if(all && proven.insert(pred).second) work.push_back(pred);
        }
      }
      bool grew=false;
      for(auto *l:loops) {
        if(done.count(l) || l->contains(site)) continue;
        SmallVector<BasicBlock*,4> exits; l->getExitBlocks(exits);
        bool all=!exits.empty();
        for(auto *e:exits) if(!proven.count(e)) { all=false;break; }
        if(!all || !terminates(l)) continue;
        done.insert(l);
        for(auto *b:l->blocks()) if(proven.insert(b).second) { work.push_back(b); grew=true; }
      }
      if(!grew) return proven.count(entry)!=0;
    }
  }
  // The value set of an integer in the context, every member a ConstantInt.
  bool set_of(const Value *v,const Ctx &ctx,std::vector<APInt> &out) {
    ob.steps=8000; ob.evals=256; ++work;
    std::vector<Constant*> cs;
    if(!ob.values(v,ctx,cs,0) || cs.empty()) return false;
    for(auto *c:cs) { auto *k=dyn_cast<ConstantInt>(c); if(!k || k->getBitWidth()>64) return false; out.push_back(k->getValue()); }
    return true;
  }
  struct Bind {
    Objects &ob;
    Bind(Objects &o,const Value *v,Constant *c,const Chain &chain):ob(o) { ob.bound=v; ob.bound_to=c; ob.bound_chain=chain; }
    ~Bind() { ob.bound=nullptr; ob.bound_to=nullptr; ob.bound_chain.clear(); }
  };
  // With no caller frame: a call that may not return between a folded branch
  // and the access (in the folded graph `g`).
  bool risky(const Instruction &at,const Graph &g) {
    const BasicBlock *b=at.getParent();
    std::map<const BasicBlock*,std::vector<const BasicBlock*>> prev;
    for(auto &e:g.next) for(auto *s:e.second) prev[s].push_back(e.first);
    std::set<const BasicBlock*> back{b}; std::vector<const BasicBlock*> todo{b};
    while(!todo.empty()) { auto *x=todo.back(); todo.pop_back(); for(auto *p:prev[x]) if(back.insert(p).second) todo.push_back(p); }
    std::set<const BasicBlock*> region;
    for(auto &e:g.next) {
      const BasicBlock *x=e.first;
      if(e.second.size()!=1 || !back.count(x)) continue;
      auto *t=x->getTerminator();
      unsigned ways=0; std::set<const BasicBlock*> distinct(succ_begin(x),succ_end(x)); ways=unsigned(distinct.size());
      if(!(isa<BranchInst>(t) || isa<SwitchInst>(t)) || ways<2) continue;
      // Folded: everything from the chosen successor on to the access.
      std::vector<const BasicBlock*> w{e.second[0]}; std::set<const BasicBlock*> fwd;
      while(!w.empty()) {
        auto *y=w.back(); w.pop_back();
        if(!back.count(y) || !fwd.insert(y).second) continue;
        auto it=g.next.find(y);
        if(it!=g.next.end()) for(auto *s:it->second) w.push_back(s);
      }
      region.insert(fwd.begin(),fwd.end());
    }
    for(auto *y:region) for(auto &i:*y) {
      if(&i==&at) break;
      if(auto *c=dyn_cast<CallInst>(&i)) if(!returns(*c)) return true;
      if(isa<InvokeInst>(&i)) return true;
    }
    return false;
  }
  // Calling contexts: none, then chains of up to four distinct caller frames (at most 64).
  void chains_of(const Function *f,std::vector<Chain> &out) {
    out.push_back({});
    std::function<void(Chain&)> grow=[&](Chain &c) {
      if(c.size()>=4) return;
      const Function *top=c.empty()?f:c.back()->getFunction();
      for(auto *q:callers[top]) {
        if(out.size()>=65) return;
        bool again=q->getFunction()==f;
        for(auto *x:c) if(x->getFunction()==q->getFunction()) again=true;
        if(again) continue;
        c.push_back(q); out.push_back(c); grow(c); c.pop_back();
      }
    };
    Chain c; grow(c);
  }
  // --- R2 -------------------------------------------------------------------
  struct Use { const Value *v; const CallBase *down; const BasicBlock *use; };
  struct Range {
    Accesses &a; unsigned budget=96; int arith=0; bool abstain=false;
    std::set<std::tuple<const Value*,const Chain*,unsigned>> open;
    std::set<const ICmpInst*> consumed; std::vector<Use> roots; std::deque<Chain> inner;
    // The guard edges taken by assumption: branch block -> successor.
    std::map<const BasicBlock*,const BasicBlock*> forced;
    explicit Range(Accesses &x):a(x) {}
    // A stack integer whose address goes only to scanf-family variadic
    // arguments; `writers` gets its stores and those calls.
    static const AllocaInst *cell(const LoadInst *l,std::vector<const Instruction*> &writers) {
      auto *al=dyn_cast<AllocaInst>(l->getPointerOperand());
      if(!al || !al->getAllocatedType()->isIntegerTy() || al->isArrayAllocation() || !l->isSimple()) return nullptr;
      bool input=false;
      for(auto *u:al->users()) {
        if(auto *ld=dyn_cast<LoadInst>(u)) { if(!ld->isSimple()) return nullptr; continue; }
        if(auto *s=dyn_cast<StoreInst>(u)) { if(s->getPointerOperand()!=al || !s->isSimple()) return nullptr; writers.push_back(s); continue; }
        auto *c=dyn_cast<CallInst>(u);
        if(!c || !scanf_like(c)) return nullptr;
        for(unsigned k=0;k<c->arg_size();++k) if(c->getArgOperand(k)==al && k<c->getFunctionType()->getNumParams()) return nullptr;
        writers.push_back(c); input=true;
      }
      return input?al:nullptr;
    }
    // `first` dominates `second` and no writer of the cell can run after the
    // last execution of `first` and before `second`.
    bool same_value(const LoadInst *first,const LoadInst *second,const std::vector<const Instruction*> &writers) {
      if(first==second) return true;
      auto &dt=a.fn(first->getFunction()).dt;
      if(!dt.dominates(first,second)) return false;
      const BasicBlock *fb=first->getParent(), *sb=second->getParent();
      // Blocks on a path from after `first` to `second` that does not pass `first` again.
      std::set<const BasicBlock*> fwd, back;
      std::vector<const BasicBlock*> todo(succ_begin(fb),succ_end(fb));
      while(!todo.empty()) { auto *b=todo.back(); todo.pop_back(); if(b==fb || !fwd.insert(b).second) continue; for(auto *s:successors(b)) todo.push_back(s); }
      todo.assign(pred_begin(sb),pred_end(sb));
      while(!todo.empty()) { auto *b=todo.back(); todo.pop_back(); if(b==fb || !back.insert(b).second) continue; for(auto *p:predecessors(b)) todo.push_back(p); }
      // sb reached again from itself without passing fb: a writer anywhere in sb may come between.
      bool loops=fb!=sb && fwd.count(sb) && back.count(sb);
      for(auto *w:writers) {
        auto *wb=w->getParent();
        if(wb==fb) { if(dt.dominates(first,w) && (fb!=sb || dt.dominates(w,second))) return false; if(fb!=sb && dt.dominates(first,w)) return false; continue; }
        if(wb==sb) { if(dt.dominates(w,second) || loops) return false; continue; }
        if(fwd.count(wb) && back.count(wb)) return false;
      }
      return true;
    }
    // A load of any other cell: what the stores that can reach it put there
    // (Objects::load_defs). Every other read of the same cell that can still
    // reach the access abstains (a check on it would not be seen), and a
    // stored value is no root: any comparison of it abstains.
    Optional<ConstantRange> through_memory(const LoadInst *l,const Chain *chain,unsigned depth,const BasicBlock *use,bool &tainted) {
      auto &ob=a.ob;
      if(!ob.memory || !l->isSimple() || !l->getType()->isIntegerTy()) return None;
      Ctx ctx{*chain,depth,0};
      Root cell;
      ob.budget=64; ob.steps=4000;
      if(!ob.root(l->getPointerOperand(),ctx,cell,0) || cell.fresh || !cell.exact) return None;
      // Other reads of the cell in this frame, and of a global anywhere.
      for(auto &f:a.m) {
        bool here=&f==l->getFunction();
        if(!here && !isa<GlobalVariable>(cell.obj)) continue;
        for(auto &b:f) for(auto &i:b) if(auto *o=dyn_cast<LoadInst>(&i)) {
          if(o==l || o->use_empty()) continue;
          Root other;
          if(!ob.root(o->getPointerOperand(),here?ctx:Ctx{},other,0)) {
            // Not resolved: the same cell only if it is the same address expression.
            if(here && o->getPointerOperand()->stripPointerCasts()==l->getPointerOperand()->stripPointerCasts()) { abstain=true; return None; }
            continue;
          }
          int64_t w=int64_t(a.dl.getTypeStoreSize(o->getType())), lw=int64_t(a.dl.getTypeStoreSize(l->getType()));
          if(other.obj!=cell.obj || other.off+w<=cell.off || cell.off+lw<=other.off) continue;
          if(!here || (!use || reaches(o->getParent(),use))) { abstain=true; return None; }
        }
      }
      std::vector<Def> defs;
      if(!ob.load_defs(l,ctx,defs,0) || defs.empty()) return None;
      Optional<ConstantRange> r;
      for(auto &d:defs) {
        inner.emplace_back(Chain(d.ctx.chain.begin()+std::min<size_t>(d.ctx.depth,d.ctx.chain.size()),d.ctx.chain.end()));
        auto x=range(d.value,&inner.back(),0,nullptr,tainted,false,nullptr);
        if(!x || x->getBitWidth()!=l->getType()->getIntegerBitWidth()) return None;
        r=r?r->unionWith(*x):*x;
      }
      return r;
    }
    static bool reaches(const BasicBlock *from,const BasicBlock *to) {
      std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{from};
      while(!todo.empty()) {
        auto *b=todo.back(); todo.pop_back();
        if(b==to) return true;
        if(!seen.insert(b).second) continue;
        for(auto *s:successors(b)) todo.push_back(s);
      }
      return false;
    }
    // Dominating branch edges into `use`: condition, the value it had, the edge.
    struct Guard { const Value *cond; bool want; const BasicBlock *from, *to; };
    std::vector<Guard> guards(const BasicBlock *use) {
      std::vector<Guard> out;
      auto &dt=a.fn(use->getParent()).dt;
      for(auto &p:*use->getParent()) {
        auto *br=dyn_cast<BranchInst>(p.getTerminator());
        if(!br || !br->isConditional() || br->getSuccessor(0)==br->getSuccessor(1)) continue;
        for(unsigned k=0;k<2;++k) if(dt.dominates(BasicBlockEdge(&p,br->getSuccessor(k)),use)) out.push_back(Guard{br->getCondition(),k==0,&p,br->getSuccessor(k)});
      }
      return out;
    }
    Optional<ConstantRange> constant(const Value *v,const Chain *chain,unsigned depth) {
      std::vector<APInt> s;
      auto saved=a.ob.bound; a.ob.bound=nullptr;
      bool ok=a.set_of(v,Ctx{*chain,depth,0},s);
      a.ob.bound=saved;
      if(!ok || s.size()!=1) return None;
      return ConstantRange(s[0]);
    }
    Optional<ConstantRange> range(const Value *v,const Chain *chain,unsigned depth,const BasicBlock *use,bool &tainted,bool rootlevel,const CallBase *down) {
      if(!v->getType()->isIntegerTy() || v->getType()->getIntegerBitWidth()>64) return None;
      unsigned w=v->getType()->getIntegerBitWidth();
      if(auto *c=dyn_cast<ConstantInt>(v)) return ConstantRange(c->getValue());
      if(!budget) return None;
      --budget;
      Optional<ConstantRange> r;
      std::vector<const Value*> same{v};
      if(auto *arg=dyn_cast<Argument>(v)) {
        if(depth>=chain->size() || arg->getParent()!=a.ob.target((*chain)[depth]) || arg->hasByValAttr() || arg->hasInAllocaAttr()) return None;
        auto *call=(*chain)[depth];
        r=range(call->getArgOperand(arg->getArgNo()),chain,depth+1,call->getParent(),tainted,true,call);
      } else if(auto s=source_range(v)) { tainted=true; r=*s; }
      else if(auto *l=dyn_cast<LoadInst>(v)) {
        std::vector<const Instruction*> writers;
        auto *al=cell(l,writers);
        if(!al) {
          // The loaded value itself is still the root: its own comparisons apply below.
          r=through_memory(l,chain,depth,use,tainted);
          if(!r) return None;
        } else {
          tainted=true; r=ConstantRange::getFull(w);
          same.clear();
          for(auto *u:al->users()) if(auto *o=dyn_cast<LoadInst>(u)) {
            if(o==l || same_value(o,l,writers)) same.push_back(o);
            // Another read of the cell that can still reach the access: a check on it is not modelled.
            else if(!o->use_empty() && (!use || reaches(o->getParent(),use))) abstain=true;
          }
          if(std::find(same.begin(),same.end(),l)==same.end()) same.push_back(l);
        }
      } else if(isa<SExtInst>(v) || isa<ZExtInst>(v) || isa<TruncInst>(v)) {
        auto *c=cast<CastInst>(v);
        auto in=range(c->getOperand(0),chain,depth,use,tainted,rootlevel,down);
        if(!in) return None;
        r=in->castOp(c->getOpcode(),w);
      } else if(auto *b=dyn_cast<BinaryOperator>(v)) {
        ++arith;
        auto x=range(b->getOperand(0),chain,depth,use,tainted,false,nullptr);
        auto y=x?range(b->getOperand(1),chain,depth,use,tainted,false,nullptr):None;
        --arith;
        if(!x || !y || x->getBitWidth()!=y->getBitWidth()) return None;
        r=x->binaryOp(b->getOpcode(),*y);
      } else if(isa<PHINode>(v) || isa<SelectInst>(v)) {
        auto key=std::make_tuple(v,chain,depth);
        if(!open.insert(key).second) { if(arith) return None; return ConstantRange::getEmpty(w); }
        std::vector<const Value*> ops;
        if(auto *phi=dyn_cast<PHINode>(v)) for(auto &u:phi->incoming_values()) ops.push_back(u.get());
        else { ops.push_back(cast<SelectInst>(v)->getTrueValue()); ops.push_back(cast<SelectInst>(v)->getFalseValue()); }
        for(auto *op:ops) {
          auto x=range(op,chain,depth,use,tainted,false,nullptr);
          if(!x) { open.erase(key); return None; }
          r=r?r->unionWith(*x):*x;
        }
        open.erase(key);
        // A select decides by a condition: that condition is a comparison of its own.
        if(auto *s=dyn_cast<SelectInst>(v)) if(!isa<Constant>(s->getCondition())) abstain=true;
      } else if(auto *c=dyn_cast<CallInst>(v)) {
        const Function *dest=a.ob.target(c);
        if(!dest || !a.ob.walkable(dest) || !dest->hasExactDefinition() || c->hasOperandBundles() || dest->getReturnType()!=c->getType()) return None;
        auto key=std::make_tuple((const Value*)dest,chain,depth);
        if(!open.insert(key).second || chain->size()>12) return None;
        inner.emplace_back(Chain{c}); Chain &in=inner.back();
        in.insert(in.end(),chain->begin()+std::min<size_t>(depth,chain->size()),chain->end());
        for(auto &bb:*dest) if(auto *ret=dyn_cast<ReturnInst>(bb.getTerminator())) {
          if(!ret->getReturnValue()) { open.erase(key); return None; }
          auto x=range(ret->getReturnValue(),&in,0,&bb,tainted,false,nullptr);
          if(!x) { open.erase(key); return None; }
          r=r?r->unionWith(*x):*x;
        }
        open.erase(key);
      }
      if(!r) return None;
      if(rootlevel) {
        // Dominating comparisons of this very value with a constant.
        for(auto &g:guards(use)) {
          auto *ic=dyn_cast<ICmpInst>(g.cond);
          if(!ic) continue;
          for(unsigned side=0;side<2;++side) {
            if(std::find(same.begin(),same.end(),ic->getOperand(side))==same.end()) continue;
            unsigned keep=budget; int sa=arith;
            auto k=constant(ic->getOperand(1-side),chain,depth);
            budget=keep; arith=sa;
            if(!k || k->getBitWidth()!=w) { abstain=true; continue; }
            auto pred=side==0?ic->getPredicate():ic->getSwappedPredicate();
            if(!g.want) pred=CmpInst::getInversePredicate(pred);
            r=r->intersectWith(ConstantRange::makeAllowedICmpRegion(pred,*k));
            consumed.insert(ic); forced[g.from]=g.to;
          }
        }
        for(auto *s:same) roots.push_back(Use{s,down,use});
      } else {
        // A comparison of this value, also after a cast.
        std::vector<const Value*> todo{v}; std::set<const Value*> seen;
        while(!todo.empty() && seen.size()<32) {
          auto *x=todo.back(); todo.pop_back();
          if(!seen.insert(x).second) continue;
          for(auto *u:x->users()) {
            if(isa<ICmpInst>(u) || isa<SwitchInst>(u)) abstain=true;
            else if(isa<SExtInst>(u) || isa<ZExtInst>(u) || isa<TruncInst>(u)) todo.push_back(u);
          }
        }
      }
      return r;
    }
    // Every other user of the index values that can still precede the access
    // is arithmetic followed further, an address computation, a consumed
    // comparison or the call passing the value down; anything else abstains.
    bool only_consumed() {
      std::set<const Value*> seen; std::vector<Use> todo=roots;
      while(!todo.empty()) {
        auto cur=todo.back(); todo.pop_back();
        if(!seen.insert(cur.v).second) continue;
        if(seen.size()>64) return false;
        for(auto *u:cur.v->users()) {
          auto *ui=dyn_cast<Instruction>(u);
          if(!ui) return false;
          if(ui->getFunction()==cur.use->getParent() && !reaches(ui->getParent(),cur.use)) continue;
          if(auto *ic=dyn_cast<ICmpInst>(u)) { if(!consumed.count(ic)) return false; continue; }
          if(isa<GetElementPtrInst>(u)) continue;
          if(auto *c=dyn_cast<CallBase>(u)) { if(c!=cur.down) return false; continue; }
          if(isa<CastInst>(u) || isa<BinaryOperator>(u) || isa<PHINode>(u) || isa<SelectInst>(u)) { todo.push_back(Use{u,cur.down,cur.use}); continue; }
          return false;
        }
      }
      return true;
    }
  };

  // `v` computed from `root` and constants by casts, arithmetic and integer
  // comparisons only (no PHI, select, load or call); with `at`, its value
  // when the root is *at (None: not such an expression, or no constant).
  static Optional<APInt> pure(const Value *v,const Value *root,const APInt *at=nullptr,unsigned depth=0) {
    if(depth>12) return None;
    if(v==root) return at?*at:APInt(1,0);
    if(auto *c=dyn_cast<ConstantInt>(v)) return c->getValue();
    auto *i=dyn_cast<Instruction>(v);
    if(!i || !i->getType()->isIntegerTy() || i->getType()->getIntegerBitWidth()>64) return None;
    unsigned w=i->getType()->getIntegerBitWidth();
    if(isa<SExtInst>(i) || isa<ZExtInst>(i) || isa<TruncInst>(i)) {
      auto x=pure(i->getOperand(0),root,at,depth+1);
      if(!x) return None;
      if(!at) return APInt(w,0);
      return isa<SExtInst>(i)?x->sext(w):isa<ZExtInst>(i)?x->zext(w):x->trunc(w);
    }
    if(!isa<BinaryOperator>(i) && !isa<ICmpInst>(i)) return None;
    auto x=pure(i->getOperand(0),root,at,depth+1), y=x?pure(i->getOperand(1),root,at,depth+1):None;
    if(!x || !y) return None;
    if(!at) return APInt(w,0);
    auto &cx=i->getContext();
    Constant *a=ConstantInt::get(cx,*x), *b=ConstantInt::get(cx,*y);
    Constant *k=isa<ICmpInst>(i)?ConstantExpr::getICmp(cast<ICmpInst>(i)->getPredicate(),a,b):ConstantExpr::get(i->getOpcode(),a,b);
    auto *n=dyn_cast_or_null<ConstantInt>(k);
    if(!n) return None;
    return n->getValue();
  }
  // A branch edge that dominates `b` has a condition that is a pure
  // expression of `root` and is false for root == r: no execution with that
  // root value reaches `b` (the edge's last traversal comes after the root's
  // last definition, and the condition read the root's latest value).
  bool excluded(const BasicBlock *b,const Value *root,const APInt &r) {
    auto &dt=fn(b->getParent()).dt;
    for(auto &p:*b->getParent()) {
      auto *br=dyn_cast<BranchInst>(p.getTerminator());
      if(!br || !br->isConditional() || br->getSuccessor(0)==br->getSuccessor(1)) continue;
      for(unsigned k=0;k<2;++k) if(dt.dominates(BasicBlockEdge(&p,br->getSuccessor(k)),b)) {
        if(!pure(br->getCondition(),root)) continue;
        auto c=pure(br->getCondition(),root,&r);
        if(c && c->getBitWidth()==1 && c->getBoolValue()!=(k==0)) return true;
      }
    }
    return false;
  }
  // --- One access in one context ------------------------------------------
  enum Outcome { Unknown, Settled };
  Outcome evaluate(const Instruction &at,const Linear &lin,int64_t width,const Chain &chain,json::Array &rows) {
    if(work>LIMIT) { spent=true; return Settled; }
    ++work;
    auto fact=ob.pointer(lin.base,chain,true);
    auto room=fact.getInteger("allocation_remaining"), under=fact.getInteger("before_allocation");
    if(!room && !under) return Unknown;
    int64_t lead=fact.getInteger("allocation_offset").getValueOr(0);
    const Function *f=at.getFunction();
    Ctx ctx{chain,0,0};
    // Index members: (root value, offset from the base pointer).
    struct Member { APInt root; int64_t off; bool exceeds, before; };
    std::vector<Member> members;
    unsigned gone=0;
    const Value *root=lin.idx?root_of(lin.idx):nullptr;
    auto place=[&](const APInt &idx,Member &mem) {
      if(idx.getMinSignedBits()>40) return false;
      mem.off=lin.off+lin.scale*idx.sextOrTrunc(64).getSExtValue();
      if(room) { mem.exceeds=mem.off+width>*room; mem.before=mem.off+lead<0; }
      else { mem.exceeds=false; mem.before=mem.off<*under; }
      return true;
    };
    // The root can be fixed to one value per execution of the frame.
    bool fixable=lin.idx && !isa<Constant>(root) &&
                 (isa<Argument>(root) || (isa<Instruction>(root) && !cyclic(cast<Instruction>(root)->getParent())));
    if(!lin.idx) { Member mem; place(APInt(64,0),mem); members.push_back(mem); }
    else if(!fixable) {
      std::vector<APInt> idx;
      if(isa<Constant>(root) || !pure(lin.idx,root)) {
        // No member can be dropped: the index's own value set.
        if(!set_of(lin.idx,ctx,idx)) return potential(at,lin,width,chain,fact,rows);
        for(auto &v:idx) { Member mem; if(!place(v,mem)) return Settled; members.push_back(mem); }
      } else {
        // A root on a cycle: a member goes only by a dominating edge whose
        // condition is a pure expression of the root (excluded(); the
        // SSA value a condition reads is the root's latest one, the same
        // the access reads).
        std::vector<APInt> roots;
        if(!set_of(root,ctx,roots)) return potential(at,lin,width,chain,fact,rows);
        for(auto &r:roots) {
          if(excluded(at.getParent(),root,r)) { ++gone; continue; }
          auto v=pure(lin.idx,root,&r);
          Member mem;
          if(!v || !place(*v,mem)) return Settled;
          members.push_back(mem);
        }
        if(members.empty()) return Settled;
      }
    } else {
      std::vector<APInt> roots;
      if(!set_of(root,ctx,roots)) return potential(at,lin,width,chain,fact,rows);
      for(auto &r:roots) {
        Member mem; mem.root=r;
        std::vector<APInt> idx;
        if(root==lin.idx) idx.push_back(r);
        else {
          Bind bind(ob,root,ConstantInt::get(root->getType(),r),chain);
          if(!set_of(lin.idx,ctx,idx) || idx.size()!=1) return Settled;
        }
        if(!place(idx[0],mem)) return Settled;
        members.push_back(mem);
      }
    }
    ++examined;
    bool any=false;
    for(auto &mem:members) any|=mem.exceeds || mem.before;
    if(!any) return Settled;
    ++candidates;
    // Context: the access, and each call of the chain, can be reached.
    Graph g;
    bool sized=reach(f,ctx,g);
    // Too large to fold: with no caller frame risky() could not be checked.
    if((sized && !g.next.count(at.getParent())) || (!sized && chain.empty())) return Settled;
    for(size_t k=0;k<chain.size();++k) {
      Graph up;
      if(live.past.count(chain[k])) return Settled;
      if(reach(chain[k]->getFunction(),Ctx{chain,unsigned(k+1),0},up) && !up.next.count(chain[k]->getParent())) return Settled;
    }
    // Members that cannot reach the access with the root fixed to them go.
    std::vector<Member> kept;
    std::vector<Graph> graphs;
    for(auto &mem:members) {
      if(fixable && members.size()>1) {
        Bind bind(ob,root,ConstantInt::get(root->getType(),mem.root),chain);
        Graph h;
        if(reach(f,ctx,h) && !h.next.count(at.getParent())) continue;
        graphs.push_back(std::move(h));
      } else graphs.push_back(g);
      kept.push_back(mem);
    }
    if(kept.empty()) return Settled;
    bool exceeds=true, before=true;
    for(auto &mem:kept) { exceeds&=mem.exceeds; before&=mem.before; }
    if(!exceeds && !before) return Settled;
    if(exceeds && before) before=false;
    if(chain.empty()) {
      // A call that may not return between a folded branch and the access.
      for(size_t k=0;k<kept.size();++k) {
        if(fixable && kept.size()>1) {
          Bind bind(ob,root,ConstantInt::get(root->getType(),kept[k].root),chain);
          if(risky(at,graphs[k])) return Settled;
        } else if(risky(at,graphs[k])) return Settled;
      }
    } else {
      if(!unavoidable(at.getParent(),ctx) || !clear(at,ctx)) return Settled;
      for(size_t k=0;k<chain.size();++k)
        if(!unavoidable(chain[k]->getParent(),Ctx{chain,unsigned(k+1),0}) || !isa<CallInst>(chain[k]) || !clear(*chain[k],Ctx{chain,unsigned(k+1),0})) return Settled;
    }
    json::Array calls; for(auto *q:chain) calls.push_back(pos(*q));
    json::Array offsets; for(auto &mem:kept) offsets.push_back(mem.off);
    json::Object row{{"callers",std::move(calls)},{"tier","must"},{"exceeds",exceeds},{"before_start",before},
                     {"offsets",std::move(offsets)},{"members_dropped",int64_t(gone+members.size()-kept.size())},
                     {"frames",int64_t(chain.size())}};
    if(room) { row["allocation_remaining"]=*room; row["allocation_offset"]=lead; } else row["before_allocation"]=*under;
    if(fact.getBoolean("through_memory").getValueOr(false)) row["through_memory"]=true;
    if(fact.getBoolean("null_or_undef_origin_ignored").getValueOr(false)) row["null_or_undef_origin_ignored"]=true;
    rows.push_back(std::move(row));
    return Settled;
  }
  Outcome potential(const Instruction &at,const Linear &lin,int64_t width,const Chain &chain,const json::Object &fact,json::Array &rows) {
    auto room=fact.getInteger("allocation_remaining");
    if(!room) return Unknown;
    int64_t lead=fact.getInteger("allocation_offset").getValueOr(0);
    Range ev(*this);
    bool tainted=false;
    auto r=ev.range(lin.idx,&chain,0,at.getParent(),tainted,true,nullptr);
    if(!r) return Unknown;
    if(!tainted || ev.abstain || r->isEmptySet() || r->getBitWidth()>64 || !ev.only_consumed()) return Settled;
    // The GEP sign-extends a narrower index.
    APInt lo=r->getSignedMin().sextOrTrunc(64), hi=r->getSignedMax().sextOrTrunc(64);
    __int128 first=__int128(lin.off)+__int128(lin.scale)*__int128(lo.getSExtValue());
    __int128 last=__int128(lin.off)+__int128(lin.scale)*__int128(hi.getSExtValue());
    bool over=last+width>*room, before=first+lead<0;
    if(!over && !before) return Settled;
    if(!chain.empty()) {
      // The claim does not say the path is taken: the frames need not be clear() of calls.
      if(!unavoidable(at.getParent(),Ctx{chain,0,0},&ev.forced)) return Settled;
      for(size_t k=0;k<chain.size();++k)
        if(!unavoidable(chain[k]->getParent(),Ctx{chain,unsigned(k+1),0},&ev.forced) || !isa<CallInst>(chain[k])) return Settled;
    }
    json::Array calls; for(auto *q:chain) calls.push_back(pos(*q));
    json::Object row{{"callers",std::move(calls)},{"tier","potential"},{"exceeds",over},{"before_start",before},
                     {"index_min",lo.getSExtValue()},{"index_max",hi.getSExtValue()},{"allocation_remaining",*room},
                     {"allocation_offset",lead},{"frames",int64_t(chain.size())},{"statement",POTENTIAL_STATEMENT}};
    if(fact.getBoolean("through_memory").getValueOr(false)) row["through_memory"]=true;
    rows.push_back(std::move(row));
    ++candidates;
    return Settled;
  }
  void run(json::Array &out) {
    for(auto &f:m) if(!f.isDeclaration()) {
      std::vector<Chain> chains; bool listed=false;
      for(auto &b:f) for(auto &i:b) {
        if(spent) return;
        if(!live(i)) continue;
        const Value *ptr=nullptr; Type *t=nullptr; bool write=false;
        if(auto *s=dyn_cast<StoreInst>(&i)) { if(s->isVolatile()) continue; ptr=s->getPointerOperand(); t=s->getValueOperand()->getType(); write=true; }
        else if(auto *l=dyn_cast<LoadInst>(&i)) { if(l->isVolatile()) continue; ptr=l->getPointerOperand(); t=l->getType(); }
        else continue;
        if(!t->isSized() || pos(i).empty()) continue;
        int64_t width=int64_t(dl.getTypeStoreSize(t));
        if(width<=0) continue;
        Linear lin=linear(ptr,dl);
        if(!lin.ok) continue;
        json::Array rows;
        if(evaluate(i,lin,width,{},rows)==Unknown) {
          if(!listed) { chains_of(&f,chains); listed=true; }
          for(size_t k=1;k<chains.size() && !spent;++k) evaluate(i,lin,width,chains[k],rows);
        }
        if(!rows.empty())
          out.push_back(json::Object{{"where",pos(i)},{"access",write?"store":"load"},{"width",width},{"contexts",std::move(rows)}});
      }
    }
  }
};
