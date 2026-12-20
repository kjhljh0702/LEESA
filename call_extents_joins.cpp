// Variant of call_extents.cpp: also resolves joined pointer origins, returned
// pointers, pointers kept in memory cells and up to four caller frames. The
// original tool is unchanged.
//
// Modes: "<file.bc>" (call sites), "--loop-accesses <file.bc>" (counted loops)
// and "--report <file.bc>" (one object: sites, loops, dead_calls,
// call_positions, functions, functions_complete, guard_stops: the calls judged
// unable to return for the arguments they pass). "--no-memory" before the
// file turns off everything that reads memory cells (loads stay unresolved,
// no memory-based constant conditions, no proven indirect callees).
// "--no-strings" turns off everything that reads string contents
// (extent_strings.h): the "strings" list of the report (one record per string
// copy call: strcpy, strncat, wcsncpy, ... with must string lengths),
// "string_count"/"source_length" on call sites and loops bounded by a string
// length.
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/CFG.h"
#include "llvm/Analysis/ConstantFolding.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/MemoryBuiltins.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ScalarEvolutionExpressions.h"
#include "llvm/IR/Dominators.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/ConstantRange.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/GlobalAlias.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
#include <algorithm>
#include <functional>
#include <map>
#include <set>
#include <tuple>
using namespace llvm;
using Chain=std::vector<const CallBase*>;
// A calling context. chain[depth] is the call that entered the current frame;
// frames with an index below `inner` belong to callees that have returned.
struct Ctx { Chain chain; unsigned depth=0, inner=0; };
// An identified object (alloca, global, allocation call, byval parameter) and
// a byte offset into it. `fresh`: created in a frame that has returned, so it
// is never taken to be the same object as another root. `exact`: the offset
// is known (no variable index on the way).
struct Root { const Value *obj=nullptr; int64_t off=0; bool fresh=false, exact=true; };
// A value held in a memory cell, with the context its operands live in.
struct Def { const Value *value; Ctx ctx; };

static json::Array pos(const Instruction &i) {
  auto d=i.getDebugLoc();
  if(!d || !d.getLine() || !d.getCol() || d->getFilename().empty()) return {};
  SmallString<256> path;
  if(!sys::path::is_absolute(d->getFilename())) path=d->getDirectory();
  sys::path::append(path,d->getFilename()); sys::path::remove_dots(path,true);
  return json::Array{path.str().str(),int64_t(d.getLine()),int64_t(d.getCol())};
}
struct Objects {
  const DataLayout &dl;
  TargetLibraryInfo tli;
  // Pointers and integers read from memory are followed to the stores that
  // can reach the load (see reaching()). Off: a load is never resolved.
  bool memory=true;
  // A call that certainly does not come back (set once Returning is built).
  std::function<bool(const CallInst&)> stops;
  // Indirect calls whose function pointer the memory walk proves.
  std::map<const CallBase*,const Function*> devirt;
  unsigned budget=0, steps=0, evals=0;
  // Instructions walked for this module; past the limit loads stay unresolved.
  uint64_t spent=0;
  static constexpr uint64_t LIMIT=40000000;
  // `lead` keeps "allocation_offset", the pointer's distance from the start of
  // its object (the largest one over joined origins). Call-site rows omit it.
  json::Object pointer(const Value *p,const Chain &chain,bool lead=false) {
    budget=64; steps=4000;
    std::set<const Value*> open;
    auto fact=resolve(p,chain,0,0,0,open);
    // Only null/undef origins: no object to measure.
    if(!fact.getInteger("allocation_remaining") && !fact.getInteger("before_allocation")) return {};
    if(!lead) fact.erase("allocation_offset");
    return fact;
  }
  bool heap(const Value *p) const {
    auto *c=dyn_cast<CallBase>(p);
    return c && c->getCalledFunction() && c->getCalledFunction()->isDeclaration() && !c->isNoBuiltin() &&
           !c->getFunction()->hasFnAttribute("no-builtins") && isAllocationFn(c,&tli);
  }
  // The function a call transfers control to: a direct callee, a callee behind
  // a non-replaceable alias or a pointer cast whose signature passes the same
  // values (K&R declarations, constructor aliases), or a function pointer the
  // memory walk proved. Null: unknown.
  const Function *target(const CallBase *c) const {
    const Value *v=c->getCalledOperand();
    if(auto *f=dyn_cast<Function>(v)) return f->getCallingConv()==c->getCallingConv()?f:nullptr;
    for(unsigned n=0;n<4;++n) {
      v=v->stripPointerCasts();
      auto *a=dyn_cast<GlobalAlias>(v);
      if(!a) break;
      if(a->isInterposable() || !(a->hasLocalLinkage() || a->isDSOLocal())) return nullptr;
      v=a->getAliasee();
    }
    auto *f=dyn_cast<Function>(v);
    if(!f) { auto it=devirt.find(c); if(it==devirt.end()) return nullptr; f=it->second; }
    if(f->isVarArg() || f->arg_size()!=c->arg_size() || f->getCallingConv()!=c->getCallingConv()) return nullptr;
    auto same=[](Type *a,Type *b) { return a==b || (a->isPointerTy() && b->isPointerTy() && a->getPointerAddressSpace()==b->getPointerAddressSpace()); };
    if(!same(f->getReturnType(),c->getType())) return nullptr;
    for(unsigned i=0;i<c->arg_size();++i) {
      if(!same(f->getFunctionType()->getParamType(i),c->getArgOperand(i)->getType())) return nullptr;
      for(auto kind:{Attribute::ByVal,Attribute::StructRet,Attribute::InAlloca})
        if(f->hasParamAttribute(i,kind)!=c->paramHasAttr(i,kind)) return nullptr;
    }
    return f;
  }
  // A body that is what runs when the function is called: it cannot be
  // replaced at link or load time. A linkonce_odr/weak_odr body stands for
  // every definition of that function (the one-definition rule).
  bool walkable(const Function *f) const {
    if(f->isDeclaration() || f->isVarArg() || !(f->hasLocalLinkage() || f->isDSOLocal())) return false;
    return f->hasExactDefinition() || f->hasLinkOnceODRLinkage() || f->hasWeakODRLinkage();
  }
  // --- Local objects whose address stays in sight -------------------------
  // `derived` holds every SSA value that can point into the object; `hidden`
  // says that the address is never stored, returned, converted or handed to
  // code that is not a walkable definition. Only an instruction that uses a
  // derived value can then write the object.
  struct Exposure { bool hidden=false; std::set<const Value*> derived; };
  std::map<const Value*,Exposure> exposure;
  bool escapes(const Value *v,unsigned depth,std::set<const Value*> &visited) {
    if(!visited.insert(v).second) return false;
    if(visited.size()>256) return true;
    for(auto *u:v->users()) {
      if(isa<LoadInst>(u) || isa<ICmpInst>(u)) continue;
      if(auto *s=dyn_cast<StoreInst>(u)) { if(s->getValueOperand()==v) return true; continue; }
      if(isa<GetElementPtrInst>(u) || isa<BitCastInst>(u) || isa<PHINode>(u) || isa<SelectInst>(u)) {
        if(escapes(u,depth,visited)) return true;
        continue;
      }
      auto *cb=dyn_cast<CallBase>(u);
      if(!cb || cb->getCalledOperand()==v) return true;
      // Copies or fills bytes; frees: the address itself goes nowhere.
      if(isa<MemIntrinsic>(cb)) continue;
      if(auto *ii=dyn_cast<IntrinsicInst>(cb)) {
        if(ii->getIntrinsicID()==Intrinsic::lifetime_start || ii->getIntrinsicID()==Intrinsic::lifetime_end) continue;
        return true;
      }
      if(isFreeCall(cb,&tli) && !cb->isNoBuiltin() && !cb->getFunction()->hasFnAttribute("no-builtins")) continue;
      const Function *f=target(cb);
      if(!f || !walkable(f) || depth>=4 || cb->hasOperandBundles()) return true;
      for(unsigned i=0;i<cb->arg_size();++i) if(cb->getArgOperand(i)==v && escapes(f->getArg(i),depth+1,visited)) return true;
    }
    return false;
  }
  const Exposure &exposed(const Value *obj) {
    auto it=exposure.find(obj);
    if(it==exposure.end()) {
      Exposure e;
      e.hidden=(isa<AllocaInst>(obj) || heap(obj)) && !escapes(obj,0,e.derived);
      it=exposure.emplace(obj,std::move(e)).first;
    }
    return it->second;
  }
  // --- Memory cells -------------------------------------------------------
  // The object a pointer is based on: through constant offsets, parameters
  // bound by the context, and loads that have exactly one reaching store.
  bool root(const Value *p,Ctx ctx,Root &out,unsigned level) {
    int64_t off=0; bool exact=true;
    for(unsigned guard=0;guard<32;++guard) {
      if(!p->getType()->isPointerTy()) return false;
      unsigned bits=dl.getIndexTypeSizeInBits(p->getType());
      if(!bits || bits>64) return false;
      APInt step(bits,0);
      p=p->stripAndAccumulateConstantOffsets(dl,step,false);
      if(step.getMinSignedBits()>40 || off>(INT64_MAX>>2) || off<-(INT64_MAX>>2)) return false;
      off+=step.getSExtValue();
      if(auto *a=dyn_cast<Argument>(p)) {
        if(a->hasInAllocaAttr()) return false;
        // A byval parameter is the callee's own copy.
        if(a->hasByValAttr()) { out=Root{p,off,ctx.depth<ctx.inner,exact}; return true; }
        if(ctx.depth>=ctx.chain.size() || a->getParent()!=target(ctx.chain[ctx.depth])) return false;
        p=ctx.chain[ctx.depth]->getArgOperand(a->getArgNo()); ++ctx.depth; continue;
      }
      if(auto *l=dyn_cast<LoadInst>(p)) {
        if(level>=3) return false;
        std::vector<Def> defs;
        if(!load_defs(l,ctx,defs,level+1) || defs.size()!=1) return false;
        p=defs[0].value; ctx=defs[0].ctx; continue;
      }
      // A variable index stays inside the object the pointer is based on.
      if(auto *gep=dyn_cast<GEPOperator>(p)) { p=gep->getPointerOperand(); exact=false; continue; }
      if(auto *g=dyn_cast<GlobalVariable>(p)) {
        if(g->isThreadLocal()) return false;
        out=Root{p,off,false,exact}; return true;
      }
      if(isa<AllocaInst>(p) || heap(p)) { out=Root{p,off,ctx.depth<ctx.inner,exact}; return true; }
      return false;
    }
    return false;
  }
  static bool fits(Type *stored,Type *want) {
    return stored==want || (stored->isPointerTy() && want->isPointerTy() && stored->getPointerAddressSpace()==want->getPointerAddressSpace());
  }
  // The scalar at byte `off` of a constant initializer, read as `want`.
  const Constant *field(const Constant *c,uint64_t off,Type *want) const {
    for(unsigned guard=0;c && guard<16;++guard) {
      Type *t=c->getType();
      if(!t->isSized() || off>=dl.getTypeAllocSize(t)) return nullptr;
      if(off==0 && fits(t,want)) return c;
      if(auto *st=dyn_cast<StructType>(t)) {
        auto *layout=dl.getStructLayout(st); unsigned i=layout->getElementContainingOffset(off);
        off-=layout->getElementOffset(i); c=c->getAggregateElement(i);
      } else if(auto *at=dyn_cast<ArrayType>(t)) {
        uint64_t each=dl.getTypeAllocSize(at->getElementType());
        if(!each || off/each>=at->getNumElements()) return nullptr;
        c=c->getAggregateElement(unsigned(off/each)); off%=each;
      } else return nullptr;
    }
    return nullptr;
  }
  const Constant *initial(const Root &cell,Type *type,bool &constant) const {
    auto *g=dyn_cast<GlobalVariable>(cell.obj);
    constant=g && g->isConstant() && g->hasDefinitiveInitializer();
    return constant && cell.off>=0?field(g->getInitializer(),uint64_t(cell.off),type):nullptr;
  }
  // Every value the loaded cell can hold when the load executes in `ctx`, or
  // false when some path reaches the load through code the walk cannot
  // account for. Assumes no earlier undefined behaviour and no data race.
  bool load_defs(const LoadInst *l,const Ctx &ctx,std::vector<Def> &defs,unsigned level) {
    Type *type=l->getType();
    if(!memory || spent>LIMIT || !l->isSimple() || !type->isSized() || !(type->isPointerTy() || type->isIntegerTy())) return false;
    Root cell;
    if(!root(l->getPointerOperand(),ctx,cell,level) || cell.fresh || !cell.exact || cell.off<0) return false;
    uint64_t width=dl.getTypeStoreSize(type), size;
    ObjectSizeOpts opts; opts.NullIsUnknownSize=true;
    if(!isa<Argument>(cell.obj) && getObjectSize(cell.obj,size,dl,&tli,opts) && uint64_t(cell.off)+width>size) return false;
    bool constant;
    auto *c=initial(cell,type,constant);
    if(constant) { if(c) defs.push_back(Def{c,ctx}); return c!=nullptr; }
    return reaching(cell,type,ctx,l,defs,level);
  }
  bool on_stack(const Function *f,const Ctx &ctx,const Function *current) const {
    if(f==current) return true;
    for(size_t i=std::min<size_t>(ctx.depth,ctx.chain.size());i<ctx.chain.size();++i)
      if(ctx.chain[i]->getFunction()==f || target(ctx.chain[i])==f) return true;
    return false;
  }
  // A store whose address is being worked out; see reaching().
  struct Pending { const Value *obj; int64_t off; Chain chain; unsigned depth; };
  std::map<const Instruction*,Pending> pending;
  // Backward walk from `load` over every path, collecting the stores that can
  // be the last write of the cell:
  //  - a store of the cell's type to exactly the cell: a definition;
  //  - a write to another object, or to other bytes of this one: passed; an
  //    overlapping, variable-offset or unidentified write: abstain;
  //  - a constant-length copy over the whole cell: continue with the source
  //    cell; a zero fill: the zero value;
  //  - a call of a walkable definition: its body, backward from each return,
  //    then on above the call; a call that never returns ends the path;
  //  - any other call that may write memory: abstain, unless the object is
  //    hidden and the call receives no pointer derived from it, or the call
  //    allocates/frees other identified objects;
  //  - the function entry: on above the call that the context names, else
  //    abstain; the object's own allocation: abstain (nothing stored yet);
  //  - an unwind edge, indirectbr, a volatile or atomic write, inline
  //    assembly, a setjmp-like call: abstain.
  // A store met again while its own address is being resolved for the same
  // cell and frame is taken not to write the cell: by induction over the
  // execution, its address derives from what the cell held before.
  bool reaching(Root start,Type *type,const Ctx &at,const Instruction *load,std::vector<Def> &defs,unsigned level) {
    struct Item { Root cell; Ctx ctx; const BasicBlock *bb; const Instruction *from; };
    const int64_t width=int64_t(dl.getTypeStoreSize(type));
    std::vector<Item> todo;
    todo.push_back(Item{start,at,load->getParent(),load});
    std::map<Chain,unsigned> frames;
    std::set<std::tuple<unsigned,const void*,const Value*,int64_t>> seen;
    auto frame=[&](const Ctx &c) {
      Chain rest(c.chain.begin()+std::min<size_t>(c.depth,c.chain.size()),c.chain.end());
      unsigned next=unsigned(frames.size());
      return frames.emplace(std::move(rest),next).first->second;
    };
    auto add=[&](const Value *v,const Ctx &c) {
      for(auto &d:defs) if(d.value==v && d.ctx.depth==c.depth && d.ctx.inner==c.inner && d.ctx.chain==c.chain) return;
      defs.push_back(Def{v,c});
    };
    while(!todo.empty()) {
      Item item=std::move(todo.back()); todo.pop_back();
      Root cell=item.cell; const Ctx &ctx=item.ctx; const BasicBlock *bb=item.bb;
      const Function *fn=bb->getParent();
      bool ended=false;
      if(!steps) return false;
      --steps;
      auto it=item.from?item.from->getIterator():bb->end();
      while(it!=bb->begin() && !ended) {
        --it; const Instruction &I=*it;
        if(!steps) return false;
        --steps; ++spent;
        if(&I==cell.obj) return false;
        const Value *dest=nullptr;
        if(auto *s=dyn_cast<StoreInst>(&I)) dest=s->getPointerOperand();
        else if(auto *m=dyn_cast<MemIntrinsic>(&I)) dest=m->getRawDest();
        if(dest) {
          const Exposure &ex=exposed(cell.obj);
          if(ex.hidden && !ex.derived.count(dest)) continue;
          auto waiting=pending.find(&I);
          if(waiting!=pending.end()) {
            auto &w=waiting->second;
            if(w.obj==cell.obj && w.off==cell.off && w.depth==ctx.depth && w.chain==ctx.chain) continue;
            return false;
          }
          pending.emplace(&I,Pending{cell.obj,cell.off,ctx.chain,ctx.depth});
          Root r; bool known=root(dest,ctx,r,level);
          pending.erase(&I);
          if(!known) return false;
          if(r.fresh || r.obj!=cell.obj) continue;
          if(!r.exact) return false;
          if(auto *s=dyn_cast<StoreInst>(&I)) {
            Type *held=s->getValueOperand()->getType();
            int64_t size=int64_t(dl.getTypeStoreSize(held));
            if(r.off+size<=cell.off || cell.off+width<=r.off) continue;
            if(!s->isSimple() || r.off!=cell.off || size!=width || !fits(held,type)) return false;
            add(s->getValueOperand(),ctx); ended=true; continue;
          }
          auto *m=cast<MemIntrinsic>(&I);
          auto *n=dyn_cast<ConstantInt>(m->getLength());
          if(m->isVolatile() || !n || n->getValue().getActiveBits()>40) return false;
          int64_t len=int64_t(n->getZExtValue());
          if(r.off+len<=cell.off || cell.off+width<=r.off) continue;
          if(r.off>cell.off || cell.off+width>r.off+len) return false;
          if(auto *fill=dyn_cast<MemSetInst>(m)) {
            auto *byte=dyn_cast<ConstantInt>(fill->getValue());
            if(!byte || !byte->isZero()) return false;
            add(Constant::getNullValue(type),ctx); ended=true; continue;
          }
          // An aggregate copy: the cell holds what the source cell held.
          Root src;
          if(!root(cast<MemTransferInst>(m)->getRawSource(),ctx,src,level) || src.fresh || !src.exact) return false;
          cell=Root{src.obj,src.off+(cell.off-r.off),false,true};
          if(cell.off<0) return false;
          bool constant;
          auto *c=initial(cell,type,constant);
          if(constant) { if(!c) return false; add(c,ctx); ended=true; }
          continue;
        }
        if(auto *cb=dyn_cast<CallBase>(&I)) {
          if(isa<DbgInfoIntrinsic>(cb)) continue;
          // Control can come back here from a later longjmp, past stores the
          // walk never sees; inline assembly is not modelled.
          if(cb->isInlineAsm() || cb->hasFnAttr(Attribute::ReturnsTwice)) return false;
          // Execution does not continue past this call: no path through it.
          if(auto *ci=dyn_cast<CallInst>(cb)) if(stops && stops(*ci)) { ended=true; continue; }
          const Exposure &ex=exposed(cell.obj);
          if(ex.hidden) {
            bool passed=false;
            for(auto &u:cb->operands()) if(ex.derived.count(u.get())) { passed=true;break; }
            if(!passed) continue;
          }
          const Function *f=target(cb);
          if(f && !f->isDeclaration()) {
            if(!walkable(f) || cb->hasOperandBundles() || on_stack(f,ctx,fn) || ctx.chain.size()>12) return false;
            Ctx in; in.chain.push_back(cb);
            in.chain.insert(in.chain.end(),ctx.chain.begin()+std::min<size_t>(ctx.depth,ctx.chain.size()),ctx.chain.end());
            in.inner=1+(ctx.inner>ctx.depth?ctx.inner-ctx.depth:0);
            unsigned id=frame(in);
            // Paths that reach the callee's entry go on above this call.
            for(auto &b:*f) if(auto *r=dyn_cast<ReturnInst>(b.getTerminator()))
              if(seen.insert(std::make_tuple(id,(const void*)&b,cell.obj,cell.off)).second) todo.push_back(Item{cell,in,&b,r});
            ended=true; continue;
          }
          if(auto *ii=dyn_cast<IntrinsicInst>(cb))
            if(ii->getIntrinsicID()==Intrinsic::lifetime_start || ii->getIntrinsicID()==Intrinsic::lifetime_end) {
              Root r;
              if(!root(ii->getArgOperand(1),ctx,r,level) || (!r.fresh && r.obj==cell.obj)) return false;
              continue;
            }
          if(!cb->mayWriteToMemory()) continue;
          if(f && !cb->isNoBuiltin() && !cb->getFunction()->hasFnAttribute("no-builtins") &&
             (isAllocationFn(cb,&tli) || isFreeCall(cb,&tli))) {
            bool touched=false;
            for(auto &arg:cb->args()) if(arg->getType()->isPointerTy()) {
              Root r;
              if(!root(arg.get(),ctx,r,level) || (!r.fresh && r.obj==cell.obj)) { touched=true;break; }
            }
            if(touched) return false;
            continue;
          }
          return false;
        }
        if(I.mayWriteToMemory()) return false;
      }
      if(ended) continue;
      if(bb==&fn->getEntryBlock()) {
        if(ctx.depth>=ctx.chain.size() || target(ctx.chain[ctx.depth])!=fn) return false;
        auto *call=ctx.chain[ctx.depth];
        Ctx up{ctx.chain,ctx.depth+1,ctx.inner};
        // A byval parameter holds the caller's bytes at the call.
        auto *a=dyn_cast<Argument>(cell.obj);
        if(a && a->getParent()==fn) {
          Root r;
          if(!root(call->getArgOperand(a->getArgNo()),up,r,level) || r.fresh || !r.exact) return false;
          cell=Root{r.obj,r.off+cell.off,false,true};
          if(cell.off<0) return false;
          bool constant;
          auto *c=initial(cell,type,constant);
          if(constant) { if(!c) return false; add(c,up); continue; }
        }
        if(seen.insert(std::make_tuple(frame(up),(const void*)call,cell.obj,cell.off)).second)
          todo.push_back(Item{cell,up,call->getParent(),call});
        continue;
      }
      unsigned id=frame(ctx);
      for(auto *pred:predecessors(bb)) {
        auto *term=pred->getTerminator();
        if(auto *inv=dyn_cast<InvokeInst>(term)) { if(inv->getUnwindDest()==bb) return false; }
        else if(!isa<BranchInst>(term) && !isa<SwitchInst>(term)) return false;
        if(seen.insert(std::make_tuple(id,(const void*)pred,cell.obj,cell.off)).second) todo.push_back(Item{cell,ctx,pred,nullptr});
      }
    }
    return true;
  }
  // The one function an indirect call's callee can be on every execution of
  // the call (a vtable slot of an object built in this function, a constant
  // table), whatever the caller.
  const Function *function_pointer(const Value *v) {
    Ctx ctx; steps=4000;
    for(unsigned guard=0;guard<8;++guard) {
      v=v->stripPointerCasts();
      if(auto *f=dyn_cast<Function>(v)) return f;
      auto *l=dyn_cast<LoadInst>(v);
      std::vector<Def> defs;
      if(!l || !load_defs(l,ctx,defs,0) || defs.size()!=1) return nullptr;
      v=defs[0].value; ctx=defs[0].ctx;
    }
    return nullptr;
  }
  // --- Constant conditions --------------------------------------------------
  // The constants a value can take (at most eight), or false. Sources:
  //  - a call of an exact definition: what its returns give with its
  //    parameters bound to the call (if the call returns at all, its value is
  //    one of them);
  //  - a load that reads back a store of the same block to the same address,
  //    with nothing in between that can write there (stores to another stack
  //    object or to other bytes of the same object are passed; any call stops
  //    the search);
  //  - any other load: the stores that can reach it (load_defs);
  //  - a PHI or select: every incoming value;
  //  - a comparison, arithmetic or cast: every combination of its operands.
  // A parameter is bound only inside such a callee, or inside one the memory
  // walk went through; a function's own parameters stay unknown.
  // One evaluation may fix a value (extent_accesses.h): `bound` reads as
  // `bound_to` in frame 0 of `bound_chain`. Set only while a caller asks what
  // follows from that one value; the caller states why it is sound.
  const Value *bound=nullptr; Constant *bound_to=nullptr; Chain bound_chain;
  bool values(const Value *v,const Ctx &ctx,std::vector<Constant*> &out,unsigned depth) {
    auto put=[&](Constant *c) { if(std::find(out.begin(),out.end(),c)==out.end()) out.push_back(c); return out.size()<=8; };
    // An undefined value is no particular constant.
    if(isa<UndefValue>(v)) return false;
    if(bound && v==bound && ctx.depth==0 && ctx.chain==bound_chain) return put(bound_to);
    if(auto *c=dyn_cast<Constant>(v)) return put(const_cast<Constant*>(c));
    if(depth>8 || !evals) return false;
    --evals;
    if(auto *a=dyn_cast<Argument>(v)) {
      if(ctx.depth>=ctx.chain.size() || a->getParent()!=target(ctx.chain[ctx.depth]) || a->hasByValAttr() || a->hasInAllocaAttr()) return false;
      return values(ctx.chain[ctx.depth]->getArgOperand(a->getArgNo()),Ctx{ctx.chain,ctx.depth+1,ctx.inner},out,depth+1);
    }
    auto *i=dyn_cast<Instruction>(v);
    if(!i) return false;
    if(auto *call=dyn_cast<CallInst>(i)) {
      auto *f=call->getCalledFunction();
      if(!f || f->isDeclaration() || !f->hasExactDefinition() || f->isVarArg() || f->getReturnType()!=call->getType() ||
         target(call)!=f || ctx.chain.size()>12) return false;
      // Inside the callee its parameters bind to this call. The callee's
      // frame is live while its return value is computed.
      Ctx in; in.chain.push_back(call);
      in.chain.insert(in.chain.end(),ctx.chain.begin()+std::min<size_t>(ctx.depth,ctx.chain.size()),ctx.chain.end());
      in.inner=ctx.inner>ctx.depth?ctx.inner-ctx.depth:0;
      bool any=false;
      for(auto &b:*f) if(auto *r=dyn_cast<ReturnInst>(b.getTerminator())) {
        if(!r->getReturnValue() || !values(r->getReturnValue(),in,out,depth+1)) return false;
        any=true;
      }
      return any;
    }
    if(auto *load=dyn_cast<LoadInst>(i)) {
      if(!load->isSimple() || !load->getType()->isSized()) return false;
      // A variable no other unit can name and nothing in this one stores to
      // (its only uses are loads of it) holds its initializer.
      if(auto *g=dyn_cast<GlobalVariable>(load->getPointerOperand()))
        if(memory && g->hasLocalLinkage() && g->hasDefinitiveInitializer() && !g->isThreadLocal() && g->getValueType()==load->getType()) {
          bool settled=true;
          for(auto *u:g->users()) if(!isa<LoadInst>(u)) { settled=false;break; }
          if(settled) return put(const_cast<Constant*>(g->getInitializer()));
        }
      auto place=[&](const Value *p,APInt &off) {
        off=APInt(dl.getIndexTypeSizeInBits(p->getType()),0);
        return p->stripAndAccumulateConstantOffsets(dl,off,true);
      };
      APInt at; auto *base=place(load->getPointerOperand(),at);
      int64_t lo=at.getSExtValue(), hi=lo+int64_t(dl.getTypeStoreSize(load->getType()));
      for(auto *p=load->getPrevNode();p;p=p->getPrevNode()) {
        if(auto *st=dyn_cast<StoreInst>(p)) {
          if(!st->isSimple()) break;
          APInt to; auto *other=place(st->getPointerOperand(),to);
          int64_t from=to.getSExtValue(), end=from+int64_t(dl.getTypeStoreSize(st->getValueOperand()->getType()));
          if(other==base && from==lo && st->getValueOperand()->getType()==load->getType())
            return values(st->getValueOperand(),ctx,out,depth+1);
          if(other==base ? (end<=lo || hi<=from) : (isa<AllocaInst>(base) && isa<AllocaInst>(other))) continue;
          break;
        }
        if(isa<DbgInfoIntrinsic>(p)) continue;
        if(isa<CallBase>(p) || p->mayWriteToMemory()) break;
      }
      std::vector<Def> defs;
      if(!load_defs(load,ctx,defs,0) || defs.empty()) return false;
      for(auto &d:defs) if(!values(d.value,d.ctx,out,depth+1)) return false;
      return true;
    }
    if(auto *phi=dyn_cast<PHINode>(i)) {
      for(auto &u:phi->incoming_values()) if(u.get()!=i && !values(u.get(),ctx,out,depth+1)) return false;
      return !out.empty();
    }
    if(auto *s=dyn_cast<SelectInst>(i))
      return values(s->getTrueValue(),ctx,out,depth+1) && values(s->getFalseValue(),ctx,out,depth+1);
    if(!(isa<CmpInst>(i) || isa<BinaryOperator>(i) || isa<CastInst>(i))) return false;
    std::vector<std::vector<Constant*>> ops;
    size_t combos=1;
    for(auto &u:i->operands()) {
      ops.emplace_back();
      if(!values(u.get(),ctx,ops.back(),depth+1) || ops.back().empty()) return false;
      combos*=ops.back().size();
    }
    if(combos>64) return false;
    for(size_t k=0;k<combos;++k) {
      SmallVector<Constant*,2> pick; size_t rest=k;
      for(auto &o:ops) { pick.push_back(o[rest%o.size()]); rest/=o.size(); }
      Constant *c=isa<CmpInst>(i)?ConstantFoldCompareInstOperands(cast<CmpInst>(i)->getPredicate(),pick[0],pick[1],dl)
                                 :ConstantFoldInstOperands(const_cast<Instruction*>(i),pick,dl);
      if(!c || !put(c)) return false;
    }
    return true;
  }
  // A condition that has one value on every execution selects one successor;
  // the other arm is not executed.
  Constant *fold(const Value *v,const Ctx &ctx=Ctx{},unsigned limit=8000) {
    steps=limit; evals=256;
    std::vector<Constant*> out;
    return values(v,ctx,out,0) && out.size()==1?out[0]:nullptr;
  }
  // The successors a block can hand control to.
  void successors_of(const BasicBlock *block,const Ctx &ctx,unsigned limit,std::vector<const BasicBlock*> &todo) {
    auto *end=block->getTerminator();
    if(auto *br=dyn_cast<BranchInst>(end)) {
      if(br->isConditional()) if(auto *c=dyn_cast_or_null<ConstantInt>(fold(br->getCondition(),ctx,limit))) {
        todo.push_back(br->getSuccessor(c->isZero()?1:0)); return;
      }
    } else if(auto *sw=dyn_cast<SwitchInst>(end)) {
      if(auto *c=dyn_cast_or_null<ConstantInt>(fold(sw->getCondition(),ctx,limit))) {
        todo.push_back(sw->findCaseValue(c)->getCaseSuccessor()); return;
      }
    }
    for(auto *s:successors(block)) todo.push_back(s);
  }
  // Functions that hold a call which never comes back, directly or in a
  // callee: the only ones a call can fail to return from for some arguments.
  std::set<const Function*> stopping;
  uint64_t guard_spent=0;
  void find_stopping(const Module &m) {
    for(bool changed=true;changed;) {
      changed=false;
      for(auto &f:m) if(!f.isDeclaration() && !stopping.count(&f)) {
        bool found=false;
        for(auto &b:f) for(auto &i:b) if(auto *c=dyn_cast<CallInst>(&i)) {
          auto *dest=target(c);
          if((stops && stops(*c)) || (dest && stopping.count(dest))) found=true;
        }
        if(found) changed|=stopping.insert(&f).second;
      }
    }
  }
  // This call does not come back: with the callee's parameters bound to it,
  // every path from the callee's entry runs into a call that never returns
  // (a guard helper that exits for the capacity it is handed here). Branch
  // conditions are evaluated as in values(); `ctx` is the caller's context.
  bool cannot_return(const CallBase *q,const Ctx &ctx,unsigned depth=0) {
    const Function *f=target(q);
    if(!f || !stopping.count(f) || !walkable(f) || q->hasOperandBundles() || f->size()>64 || depth>2 ||
       ctx.chain.size()>12 || guard_spent>4000000) return false;
    Ctx in; in.chain.push_back(q);
    in.chain.insert(in.chain.end(),ctx.chain.begin()+std::min<size_t>(ctx.depth,ctx.chain.size()),ctx.chain.end());
    in.inner=ctx.inner>ctx.depth?ctx.inner-ctx.depth:0;
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{&f->getEntryBlock()};
    while(!todo.empty()) {
      auto *b=todo.back(); todo.pop_back();
      if(!seen.insert(b).second) continue;
      bool cut=false;
      for(auto &i:*b) if(auto *c=dyn_cast<CallInst>(&i)) if((stops && stops(*c)) || cannot_return(c,in,depth+1)) { cut=true;break; }
      if(cut) continue;
      if(isa<ReturnInst>(b->getTerminator())) return false;
      uint64_t before=spent;
      successors_of(b,in,2000,todo);
      guard_spent+=spent-before+1;
    }
    return true;
  }
  // --- Pointer origins ------------------------------------------------------
  // Several origins are resolved only when every one other than null/undef
  // resolves; the capacity is the largest one (an upper bound).
  json::Object join(const std::vector<Def> &defs,int64_t off,std::set<const Value*> &open) {
    int64_t best=-1,before=-1,lead=0; unsigned used=0; bool skipped=false,stored=false;
    Optional<int64_t> text; bool same_text=true;
    for(auto &d:defs) {
      auto *base=d.value->stripPointerCasts();
      if(isa<ConstantPointerNull>(base) || isa<UndefValue>(base)) {skipped=true;continue;}
      auto fact=resolve(d.value,d.ctx.chain,d.ctx.depth,off,d.ctx.inner,open);
      // Null reached through a parameter, a return or a cell: as a literal null.
      if(fact.getBoolean("null_origin").getValueOr(false)) {skipped=true;continue;}
      auto size=fact.getInteger("allocation_remaining");
      if(fact.getBoolean("null_or_undef_origin_ignored").getValueOr(false)) skipped=true;
      if(fact.getBoolean("through_memory").getValueOr(false)) stored=true;
      if(auto under=fact.getInteger("before_allocation")) { before=before<0?*under:std::min(before,*under); ++used; continue; }
      if(!size) return {};
      best=std::max(best,*size); ++used;
      lead=std::max(lead,fact.getInteger("allocation_offset").getValueOr(0));
      auto lit=fact.getInteger("literal_bytes");
      if(!lit || (text && *text!=*lit)) same_text=false; else text=*lit;
    }
    if(!used) return skipped?json::Object{{"null_origin",true}}:json::Object{};
    if(before>=0 && best>=0) return {};
    if(before>=0) {
      json::Object under{{"before_allocation",before},{"joined_origins",int64_t(used)}};
      if(skipped) under["null_or_undef_origin_ignored"]=true;
      if(stored) under["through_memory"]=true;
      return under;
    }
    json::Object result{{"allocation_remaining",best},{"allocation_offset",lead},{"joined_origins",int64_t(used)}};
    if(skipped) result["null_or_undef_origin_ignored"]=true;
    if(stored) result["through_memory"]=true;
    if(same_text && text) result["literal_bytes"]=*text;
    return result;
  }
  // A PHI/select joins its incoming values. A defined callee's result is
  // followed through all of its returns.
  // `dead` counts the leading frames of `chain` that belong to callees which
  // have already returned: their stack objects no longer exist.
  json::Object merge(const std::vector<const Value*> &values,const Chain &chain,unsigned depth,int64_t off,
                     unsigned dead,std::set<const Value*> &open,const Chain *inside=nullptr) {
    // In the re-based chain frame 0 is the returned callee; frame k>0 is the
    // old frame depth+k-1.
    unsigned returned=1+(dead>depth?dead-depth:0);
    std::vector<Def> defs;
    for(auto *v:values) defs.push_back(inside?Def{v,Ctx{*inside,0,returned}}:Def{v,Ctx{chain,depth,dead}});
    return join(defs,off,open);
  }
  json::Object resolve(const Value *p,const Chain &chain,unsigned depth,int64_t off,unsigned dead,std::set<const Value*> &open) {
    for(;;++depth) {
      unsigned bits=dl.getIndexTypeSizeInBits(p->getType());
      if(!bits || bits>64) return {};
      APInt step(bits,0);
      p=p->stripAndAccumulateConstantOffsets(dl,step,false);
      // Offsets are summed signed: a pointer before its object is reported, not dropped.
      if(step.getMinSignedBits()>62 || off>(INT64_MAX>>2) || off<-(INT64_MAX>>2)) return {};
      off+=step.getSExtValue();
      if(auto *a=dyn_cast<Argument>(p)) {
        if(depth>=chain.size() || a->getParent()!=target(chain[depth]) ||
           a->hasByValAttr() || a->hasInAllocaAttr()) return {};
        p=chain[depth]->getArgOperand(a->getArgNo()); continue;
      }
      if(isa<PHINode>(p) || isa<SelectInst>(p)) {
        if(!budget || !open.insert(p).second) return {};
        --budget;
        std::vector<const Value*> values;
        if(auto *phi=dyn_cast<PHINode>(p)) { for(auto &v:phi->incoming_values()) if(v.get()!=p) values.push_back(v.get()); }
        else { values.push_back(cast<SelectInst>(p)->getTrueValue()); values.push_back(cast<SelectInst>(p)->getFalseValue()); }
        auto result=merge(values,chain,depth,off,dead,open);
        open.erase(p);
        return result;
      }
      // No object: the enclosing join skips it like a literal null operand.
      if(isa<ConstantPointerNull>(p) || isa<UndefValue>(p)) return json::Object{{"null_origin",true}};
      if(auto *l=dyn_cast<LoadInst>(p)) {
        if(!budget || !open.insert(p).second) return {};
        --budget;
        std::vector<Def> defs;
        json::Object result;
        if(load_defs(l,Ctx{chain,depth,dead},defs,0) && !defs.empty()) result=join(defs,off,open);
        open.erase(p);
        if(result.getInteger("allocation_remaining") || result.getInteger("before_allocation")) {
          result["through_memory"]=true; result["memory_origins"]=int64_t(defs.size());
        }
        return result;
      }
      auto *g=dyn_cast<GlobalVariable>(p);
      auto *c=dyn_cast<CallInst>(p);
      if(c && c->getCalledFunction() && !c->getCalledFunction()->isDeclaration()) {
        auto *dest=c->getCalledFunction();
        if(!budget || !dest->hasExactDefinition() || !(dest->hasLocalLinkage() || dest->isDSOLocal()) || dest->isVarArg() ||
           dest->getFunctionType()!=c->getFunctionType() || c->hasOperandBundles() || !open.insert(dest).second) return {};
        --budget;
        std::vector<const Value*> values;
        for(auto &b:*dest) if(auto *r=dyn_cast<ReturnInst>(b.getTerminator())) values.push_back(r->getReturnValue());
        // Inside the callee its parameters bind to this call; outer frames follow.
        Chain inside{c};
        inside.insert(inside.end(),chain.begin()+std::min<size_t>(depth,chain.size()),chain.end());
        auto result=values.empty()?json::Object{}:merge(values,chain,depth,off,dead,open,&inside);
        open.erase(dest);
        if(result.getInteger("allocation_remaining") || result.getInteger("before_allocation")) result["through_return"]=true;
        return result;
      }
      // A returned callee's stack object is dead, also when its address came
      // back through a further helper (the frame is then deeper in the chain).
      if(depth<dead && isa<AllocaInst>(p)) return {};
      if(!isa<AllocaInst>(p) && !(g && g->hasDefinitiveInitializer()) && !heap(p)) return {};
      uint64_t size;
      ObjectSizeOpts opts; opts.NullIsUnknownSize=true;
      if(!getObjectSize(p,size,dl,&tli,opts) || size>INT64_MAX) return {};
      if(off<0) return json::Object{{"before_allocation",-off}};
      if(uint64_t(off)>size) return {};
      json::Object result{{"allocation_remaining",int64_t(size-off)},{"allocation_offset",off}};
      StringRef bytes;
      if(g && g->isConstant() && getConstantStringInfo(g,bytes,0,false) && uint64_t(off)<bytes.size()) {
        auto nul=bytes.drop_front(off).find('\0');
        if(nul!=StringRef::npos) result["literal_bytes"]=int64_t(nul);
      }
      return result;
    }
  }
  Optional<uint64_t> count(const Value *v,const Chain &chain) {
    for(auto *call:chain) {
      auto *a=dyn_cast<Argument>(v);
      if(!a || a->getParent()!=target(call)) break;
      v=call->getArgOperand(a->getArgNo());
    }
    auto *n=dyn_cast<ConstantInt>(v);
    if(!n || n->getValue().getActiveBits()>63) return None;
    return n->getZExtValue();
  }
  // strlen range of p when every origin in this context is an immutable C
  // string. Anything else (null/undef, stack, heap, a call) gives no range.
  bool lengths(const Value *p,const Chain &chain,unsigned depth,int64_t off,int64_t &lo,int64_t &hi,std::set<const Value*> &open) {
    for(;;++depth) {
      unsigned bits=dl.getIndexTypeSizeInBits(p->getType());
      if(!bits || bits>64) return false;
      APInt step(bits,0);
      p=p->stripAndAccumulateConstantOffsets(dl,step,false);
      if(step.getMinSignedBits()>62 || off>(INT64_MAX>>2) || off<-(INT64_MAX>>2)) return false;
      off+=step.getSExtValue();
      if(auto *a=dyn_cast<Argument>(p)) {
        if(depth>=chain.size() || a->getParent()!=target(chain[depth]) ||
           a->hasByValAttr() || a->hasInAllocaAttr()) return false;
        p=chain[depth]->getArgOperand(a->getArgNo()); continue;
      }
      if(isa<PHINode>(p) || isa<SelectInst>(p)) {
        if(!budget || !open.insert(p).second) return false;
        --budget;
        std::vector<const Value*> values;
        if(auto *phi=dyn_cast<PHINode>(p)) { for(auto &v:phi->incoming_values()) if(v.get()!=p) values.push_back(v.get()); }
        else { values.push_back(cast<SelectInst>(p)->getTrueValue()); values.push_back(cast<SelectInst>(p)->getFalseValue()); }
        bool all=!values.empty();
        for(auto *v:values) if(!lengths(v,chain,depth,off,lo,hi,open)) { all=false;break; }
        open.erase(p);
        return all;
      }
      // A pointer kept in a cell: every string a reaching store put there.
      if(auto *l=dyn_cast<LoadInst>(p)) {
        if(!budget || !open.insert(p).second) return false;
        --budget;
        std::vector<Def> defs;
        bool all=load_defs(l,Ctx{chain,depth,0},defs,0) && !defs.empty();
        if(all) for(auto &d:defs) if(!lengths(d.value,d.ctx.chain,d.ctx.depth,off,lo,hi,open)) { all=false;break; }
        open.erase(p);
        return all;
      }
      auto *g=dyn_cast<GlobalVariable>(p); StringRef bytes;
      if(!g || !g->isConstant() || !g->hasDefinitiveInitializer() || off<0 ||
         !getConstantStringInfo(g,bytes,0,false) || uint64_t(off)>=bytes.size()) return false;
      auto nul=bytes.drop_front(off).find('\0');
      if(nul==StringRef::npos) return false;
      lo=std::min(lo,int64_t(nul)); hi=std::max(hi,int64_t(nul)); return true;
    }
  }
  // The site, or a call of its chain, is reached only over an edge of
  // `strlen(q) pred constant`, where q is a constant offset from the pointer the
  // transfer source derives from and no constant-string origin of that pointer
  // in this context satisfies the test: the site cannot run in this context.
  // Two reads of one cell count as the same pointer (if a write came between
  // them, the claim is dropped all the same: that only removes reports).
  bool excluded(const Instruction &site,const Value *src,const Chain &chain) {
    const Instruction *at=&site;
    auto same=[](const Value *a,const Value *b) {
      if(a==b) return true;
      auto *x=dyn_cast<LoadInst>(a); auto *y=dyn_cast<LoadInst>(b);
      return x && y && x->getType()==y->getType() &&
             x->getPointerOperand()->stripPointerCasts()==y->getPointerOperand()->stripPointerCasts();
    };
    for(unsigned depth=0;;++depth) {
      unsigned bits=dl.getIndexTypeSizeInBits(src->getType());
      if(!bits || bits>64) return false;
      APInt step(bits,0);
      const Value *base=src->stripAndAccumulateConstantOffsets(dl,step,false);
      unsigned walked=0;
      for(const BasicBlock *b=at->getParent();++walked<4096;) {
        auto *pred=b->getSinglePredecessor();
        if(!pred) break;
        auto *br=dyn_cast<BranchInst>(pred->getTerminator());
        auto *cmp=br && br->isConditional() && br->getSuccessor(0)!=br->getSuccessor(1)?dyn_cast<ICmpInst>(br->getCondition()):nullptr;
        if(cmp) {
          auto pr=cmp->getPredicate(); const Value *l=cmp->getOperand(0),*r=cmp->getOperand(1);
          if(isa<ConstantInt>(l)) { std::swap(l,r); pr=ICmpInst::getSwappedPredicate(pr); }
          auto *n=dyn_cast<ConstantInt>(r); auto *call=dyn_cast<CallInst>(l);
          LibFunc lf;
          if(n && n->getBitWidth()==64 && call && call->getCalledFunction() && call->getCalledFunction()->isDeclaration() &&
             !call->isNoBuiltin() && !call->getFunction()->hasFnAttribute("no-builtins") &&
             tli.getLibFunc(*call->getCalledFunction(),lf) && lf==LibFunc_strlen) {
            APInt xs(bits,0);
            const Value *xb=call->getArgOperand(0)->stripAndAccumulateConstantOffsets(dl,xs,false);
            int64_t lo=INT64_MAX,hi=-1; budget=64; steps=4000; std::set<const Value*> open;
            if(same(xb,base) && xs.getMinSignedBits()<=62 && lengths(base,chain,depth,xs.getSExtValue(),lo,hi,open) && lo<=hi) {
              if(br->getSuccessor(0)!=b) pr=ICmpInst::getInversePredicate(pr);
              ConstantRange have(APInt(64,uint64_t(lo)),APInt(64,uint64_t(hi)+1));
              if(ConstantRange::makeExactICmpRegion(pr,n->getValue()).intersectWith(have).isEmptySet()) return true;
            }
          }
        }
        b=pred;
      }
      auto *a=dyn_cast<Argument>(base);
      if(!a || depth>=chain.size() || a->getParent()!=target(chain[depth]) ||
         a->hasByValAttr() || a->hasInAllocaAttr()) return false;
      at=chain[depth]; src=chain[depth]->getArgOperand(a->getArgNo());
    }
  }
};
static StringRef api(const CallInst &c) {
  if(auto *m=dyn_cast<MemTransferInst>(&c)) {
    if(m->isVolatile()) return {};
    return isa<MemMoveInst>(m)?"memmove":"memcpy";
  }
  auto *f=c.getCalledFunction();
  if(!f || !f->isDeclaration() || !f->hasExternalLinkage() || c.isNoBuiltin() ||
     c.getFunction()->hasFnAttribute("no-builtins") || c.getFunctionType()!=f->getFunctionType() ||
     c.getCallingConv()!=CallingConv::C || c.getFunction()->hasFnAttribute(("no-builtin-"+f->getName()).str())) return {};
  auto *byte=Type::getInt8PtrTy(c.getContext()); auto *t=f->getFunctionType();
  if(f->getName()=="sprintf" && t->isVarArg() && t->getNumParams()==2 && t->getReturnType()->isIntegerTy(32) &&
     t->getParamType(0)==byte && t->getParamType(1)==byte) return f->getName();
  if(f->getName()=="snprintf" && t->isVarArg() && t->getNumParams()==3 && t->getReturnType()->isIntegerTy(32) &&
     t->getParamType(0)==byte && t->getParamType(1)->isIntegerTy(64) && t->getParamType(2)==byte) return f->getName();
  return {};
}
// What string contents add to a call-site row (defined with the string engine).
static void string_inputs(const CallInst &c,const Chain &chain,Objects &objects,StringRef name,json::Object &row);
static json::Object measure(const CallInst &c,const Chain &chain,Objects &objects,StringRef name) {
  json::Object row, pointers;
  for(unsigned i=0;i<c.arg_size();++i) if(c.getArgOperand(i)->getType()->isPointerTy()) {
    auto fact=objects.pointer(c.getArgOperand(i),chain);
    if(!fact.empty()) pointers[std::to_string(i)]=std::move(fact);
  }
  if(name!="sprintf" && name!="snprintf") if(auto n=objects.count(c.getArgOperand(2),chain)) row["count"]=int64_t(*n);
  if((name=="memcpy" || name=="memmove") && objects.excluded(c,c.getArgOperand(1),chain))
    row["source_length_guard_excludes_origins"]=true;
  string_inputs(c,chain,objects,name,row);
  json::Array calls; for(auto *q:chain) calls.push_back(pos(*q));
  row["pointers"]=std::move(pointers); row["callers"]=std::move(calls); return row;
}

// Calls after which control is known to reach the next instruction. A site is
// bound to a caller's objects only if every call executed between function
// entry and the site is such a call: a guard that exits, jumps or throws
// (fatal(), error(), an unknown extern, a callee that may loop forever) would
// otherwise make the site unreachable for exactly the callers it rejects.
struct Returning {
  const TargetLibraryInfo &tli;
  std::set<const Function*> never,total;
  Returning(const Module &m,const TargetLibraryInfo &t):tli(t) {
    std::map<const Function*,bool> finite;
    for(bool changed=true;changed;) {
      changed=false;
      for(auto &f:m) if(!f.isDeclaration()) {
        if(!never.count(&f) && !reaches_return(f)) changed|=never.insert(&f).second;
        if(!total.count(&f) && f.hasExactDefinition() && always(f)) {
          auto it=finite.find(&f);
          if(it==finite.end()) it=finite.emplace(&f,bounded(f)).first;
          if(it->second) changed|=total.insert(&f).second;
        }
      }
    }
  }
  // A call that certainly does not come back.
  bool stops(const CallInst &c) const {
    auto *f=c.getCalledFunction();
    return c.doesNotReturn() || (f && never.count(f));
  }
  bool reaches_return(const Function &f) const {
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{&f.getEntryBlock()};
    while(!todo.empty()) {
      auto *b=todo.back();todo.pop_back();
      if(!seen.insert(b).second) continue;
      bool cut=false;
      for(auto &i:*b) if(auto *c=dyn_cast<CallInst>(&i)) if(stops(*c)) {cut=true;break;}
      if(cut) continue;
      if(isa<ReturnInst>(b->getTerminator())) return true;
      for(auto *s:successors(b)) todo.push_back(s);
    }
    return false;
  }
  // Every reachable block ends in ret/br/switch and every call returns.
  bool always(const Function &f) const {
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{&f.getEntryBlock()};
    while(!todo.empty()) {
      auto *b=todo.back();todo.pop_back();
      if(!seen.insert(b).second) continue;
      auto *end=b->getTerminator();
      if(!isa<ReturnInst>(end) && !isa<BranchInst>(end) && !isa<SwitchInst>(end)) return false;
      for(auto &i:*b) if(auto *c=dyn_cast<CallInst>(&i)) if(!returns(*c)) return false;
      for(auto *s:successors(b)) todo.push_back(s);
    }
    return true;
  }
  // Every cycle is a natural loop with a computable backedge-taken count.
  bool bounded(const Function &f) const {
    SmallVector<std::pair<const BasicBlock*,const BasicBlock*>,8> back;
    FindFunctionBackedges(f,back);
    if(back.empty()) return true;
    auto &fn=const_cast<Function&>(f);
    DominatorTree dt(fn); LoopInfo li(dt); AssumptionCache ac(fn);
    TargetLibraryInfo lib=tli;
    ScalarEvolution se(fn,lib,ac,dt,li);
    for(auto &e:back) {
      auto *loop=li.getLoopFor(e.second);
      if(!loop || loop->getHeader()!=e.second || !loop->contains(e.first)) return false;
    }
    for(auto *loop:li.getLoopsInPreorder()) if(isa<SCEVCouldNotCompute>(se.getBackedgeTakenCount(loop))) return false;
    return true;
  }
  bool returns(const CallInst &c) const {
    if(stops(c)) return false;
    if(isa<IntrinsicInst>(c)) return true;
    auto *f=c.getCalledFunction();
    if(!f || c.isInlineAsm()) return false;
    if(!f->isDeclaration()) return total.count(f)!=0;
    if(c.isNoBuiltin() || c.getFunction()->hasFnAttribute("no-builtins") || !f->hasExternalLinkage()) return false;
    // Wide-character routines LLVM 10's library table does not list.
    static const std::set<std::string> wide{"wmemset","wmemcpy","wmemmove","wcscpy","wcsncpy","wcscat","wcsncat","wcslen"};
    if(wide.count(f->getName().str())) return true;
    LibFunc id;
    if(!tli.getLibFunc(*f,id) || !tli.has(id)) return false;
    // exec* replaces the process; qsort runs a caller-supplied function.
    return !f->getName().startswith("exec") && id!=LibFunc_qsort;
  }
  // Every call executed between function entry and the site returns. Only
  // meaningful once the site is known to post-dominate the entry.
  bool clear(const Instruction &site) const {
    auto *sb=site.getParent();
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{&sb->getParent()->getEntryBlock()};
    while(!todo.empty()) {
      auto *b=todo.back();todo.pop_back();
      if(!seen.insert(b).second) continue;
      for(auto &i:*b) {
        if(&i==&site) break;
        if(auto *c=dyn_cast<CallInst>(&i)) if(!returns(*c)) return false;
      }
      if(b!=sb) for(auto *s:successors(b)) todo.push_back(s);
    }
    return true;
  }
  // Nothing in the loop can leave it other than through a CFG exit.
  bool completes(const Loop &loop) const {
    for(auto *b:loop.blocks()) for(auto &i:*b) {
      if(auto *c=dyn_cast<CallInst>(&i)) { if(!returns(*c)) return false; }
      else if(!isGuaranteedToTransferExecutionToSuccessor(&i)) return false;
    }
    return true;
  }
};

#include "extent_strings.h"
// Null: string contents are not consulted ("--no-strings").
static Strings *string_engine=nullptr;
static json::Object length_json(const Strings::Fact &f) {
  json::Object o{{"min",f.min},{"exact",f.exact}};
  if(f.differs()) o["if_initialized"]=json::Object{{"min",f.amin},{"exact",f.aexact}};
  return o;
}
// What a row takes from string contents, and how far up the chain the
// objects behind it live.
struct Used {
  bool any=false; unsigned frames=0;
  void add(unsigned frame) { any=true; frames=std::max(frames,frame); }
};
// An element count that is no IR constant but is fixed by exact string
// lengths: {"value", "basis": "must" | "if_initialized"}.
static void string_count(const Value *v,const Chain &chain,json::Object &row,Used &used) {
  for(bool assumed:{false,true}) {
    auto n=string_engine->eval(v,chain,0,assumed);
    if(!n.ok || !n.fact || n.v.getActiveBits()>40) continue;
    row["string_count"]=json::Object{{"value",int64_t(n.v.getZExtValue())},{"basis",assumed?"if_initialized":"must"}};
    used.add(n.frame);
    return;
  }
}
// {"min", "exact"[, "if_initialized": {"min","exact"}]}: the leading non-zero
// elements of the string at p when the call runs. Omitted when nothing is known.
static void string_length(const Value *p,unsigned width,const CallInst &c,const Chain &chain,json::Object &row,const char *key,Used &used) {
  auto f=string_engine->length(p,width,&c,chain);
  if(!f.ok || !(f.min || f.amin)) return;
  row[key]=length_json(f);
  used.add(f.frame);
}
// "facts_usable": the gate every claim built on these facts needs (Strings::executes).
static void string_inputs(const CallInst &c,const Chain &chain,Objects &objects,StringRef name,json::Object &row) {
  if(!string_engine) return;
  Strings::Charge charge(*string_engine);
  Used used;
  if(name=="memcpy" || name=="memmove") { if(!row.get("count")) string_count(c.getArgOperand(2),chain,row,used); }
  else {
    // The format "%s" alone: the output is the argument string and its
    // terminator, cut to the size given.
    unsigned format=name=="snprintf"?2:1;
    StringRef text;
    if(c.arg_size()!=format+2 || !getConstantStringInfo(c.getArgOperand(format),text) || text!="%s" ||
       c.getArgOperand(format+1)->getType()!=Type::getInt8PtrTy(c.getContext())) return;
    row["format_is_one_string"]=true;
    string_length(c.getArgOperand(format+1),1,c,chain,row,"source_length",used);
    if(name=="snprintf") {
      if(auto n=objects.count(c.getArgOperand(1),chain)) row["size"]=int64_t(*n);
      else string_count(c.getArgOperand(1),chain,row,used);
    }
  }
  if(used.any) row["facts_usable"]=string_engine->executes(&c,chain,used.frames);
}
// One calling context of a string copy call (strcpy, strncat, wcsncpy, ...):
// where both pointers point, the element count, and what is known about the
// strings involved. The verdict is drawn in call_extents_joins.py.
static json::Object measure_string(const CallInst &c,const Chain &chain,Objects &objects,const StringApi &api) {
  Strings::Charge charge(*string_engine);
  json::Object row, pointers;
  for(unsigned i=0;i<2;++i) {
    auto fact=objects.pointer(c.getArgOperand(i),chain);
    if(!fact.empty()) pointers[std::to_string(i)]=std::move(fact);
  }
  Used used;
  if(api.count>=0) {
    if(auto n=objects.count(c.getArgOperand(api.count),chain)) row["count"]=int64_t(*n);
    else string_count(c.getArgOperand(api.count),chain,row,used);
  }
  if(api.kind!='m') {
    string_length(c.getArgOperand(1),api.width,c,chain,row,"source_length",used);
    if(api.kind=='a' || api.kind=='A') string_length(c.getArgOperand(0),api.width,c,chain,row,"dest_length",used);
  }
  if(used.any) row["facts_usable"]=string_engine->executes(&c,chain,used.frames);
  json::Array calls; for(auto *q:chain) calls.push_back(pos(*q));
  row["pointers"]=std::move(pointers); row["callers"]=std::move(calls);
  return row;
}
// The calling contexts a site is measured in: none, then up to four caller
// frames, each added only while the call below it is `eligible`. Returns
// whether the list was cut at 65.
static bool enumerate(const Instruction *site,std::map<const Function*,Chain> &callers,
                      const std::function<bool(const Instruction*)> &eligible,std::vector<Chain> &out) {
  const Function *f=site->getFunction();
  out.push_back({});
  if(eligible(site)) for(auto *q:callers[f]) {
    if(out.size()>=65) return true;
    out.push_back({q});
    if(eligible(q)) for(auto *z:callers[q->getFunction()]) {
      if(z->getFunction()==f) continue;
      if(out.size()>=65) return true;
      out.push_back({q,z});
      if(eligible(z)) for(auto *y:callers[z->getFunction()]) {
        if(y->getFunction()==f || y->getFunction()==q->getFunction()) continue;
        if(out.size()>=65) return true;
        out.push_back({q,z,y});
        if(eligible(y)) for(auto *x:callers[y->getFunction()]) {
          if(x->getFunction()==f || x->getFunction()==q->getFunction() || x->getFunction()==z->getFunction()) continue;
          if(out.size()>=65) return true;
          out.push_back({q,z,y,x});
        }
      }
    }
  }
  return false;
}

// Instructions that can execute: their block is reachable once constant
// conditions are folded, and no call before them in it is known never to return.
struct Live {
  std::set<const BasicBlock*> blocks;
  std::set<const Instruction*> past;
  bool operator()(const Instruction &i) const { return blocks.count(i.getParent()) && !past.count(&i); }
};

// Least fixed point: every branch must lead to the site before an exit or
// an unproved cycle. Returning::clear() covers the intervening calls.
static bool reconverges(const BasicBlock &site) {
  const auto *entry=&site.getParent()->getEntryBlock();
  std::set<const BasicBlock*> proven{&site};
  std::vector<const BasicBlock*> work{&site};
  unsigned checks=0;
  while(!work.empty()) {
    auto *b=work.back(); work.pop_back();
    if(b==entry) return true;
    for(auto *pred:predecessors(b)) {
      if(proven.count(pred)) continue;
      if(++checks>4096) return false;
      auto *end=pred->getTerminator();
      if(!isa<BranchInst>(end) && !isa<SwitchInst>(end)) continue;
      bool all=true;
      for(auto *succ:successors(pred)) if(!proven.count(succ)) { all=false;break; }
      if(all && proven.insert(pred).second) work.push_back(pred);
    }
  }
  return false;
}

#include "extent_accesses.h"

// Counted loops. An access is reported only if its block dominates the latch
// of a loop whose backedge-taken count N is an exact constant and in which
// every instruction hands control to its successor (no call that may exit,
// jump, throw or hang) and every nested loop is bounded: the access then runs
// in iterations 0..N-1, and also in the final pass over the header when its
// block dominates every exiting block (a do-while body, an access in the loop
// condition).
// low/high are relative to the SCEV pointer base; before_start is measured
// from the start of the object that base points into.
// "reloaded_base": the base is a pointer read from memory inside the loop, in
// every iteration (`(*pp)[i]`, a global or member pointer); the offset from
// that load is the recurrence and its contexts hold what the load can yield.
// "string_bound": N is no constant of the function but is fixed, per calling
// context, by exact string lengths (`for(i=0;i<strlen(s);i++)` with the length
// taken before the loop). Each context then carries its own iterations, low,
// high and "basis"; only contexts in which the loop is reached on every
// execution are listed (Strings::executes).
static void loop_accesses(Module &m,Objects &objects,std::map<const Function*,Chain> &callers,
                          const std::function<bool(const Instruction*)> &eligible,const Returning &rets,
                          const Live &live,json::Array &out) {
  for(auto &f:m) if(!f.isDeclaration()) {
    DominatorTree dt(f); LoopInfo li(dt); AssumptionCache ac(f);
    ScalarEvolution se(f,objects.tli,ac,dt,li);
    std::map<const Loop*,bool> completes;
    // A cycle that is no natural loop has no trip count to reason about.
    SmallVector<std::pair<const BasicBlock*,const BasicBlock*>,8> back;
    FindFunctionBackedges(f,back);
    bool natural=true;
    for(auto &e:back) {
      auto *l=li.getLoopFor(e.second);
      if(!l || l->getHeader()!=e.second || !l->contains(e.first)) natural=false;
    }
    if(!natural) continue;
    for(auto &b:f) for(auto &i:b) if(live(i)) {
      // (pointer, bytes, is a write); an aggregate assignment is a constant-length transfer.
      std::vector<std::tuple<const Value*,int64_t,bool>> uses;
      auto sized=[&](Type *t) { return t->isSized()?int64_t(objects.dl.getTypeStoreSize(t)):int64_t(0); };
      if(auto *s=dyn_cast<StoreInst>(&i)) { if(!s->isVolatile()) uses.emplace_back(s->getPointerOperand(),sized(s->getValueOperand()->getType()),true); }
      else if(auto *l=dyn_cast<LoadInst>(&i)) { if(!l->isVolatile()) uses.emplace_back(l->getPointerOperand(),sized(l->getType()),false); }
      else if(auto *t=dyn_cast<MemTransferInst>(&i)) {
        auto *len=dyn_cast<ConstantInt>(t->getLength());
        if(!t->isVolatile() && len && len->getValue().getActiveBits()<=31) {
          uses.emplace_back(t->getRawDest(),int64_t(len->getZExtValue()),true);
          uses.emplace_back(t->getRawSource(),int64_t(len->getZExtValue()),false);
        }
      }
      auto *loop=li.getLoopFor(&b);
      if(uses.empty() || !loop || pos(i).empty()) continue;
      auto *latch=loop->getLoopLatch();
      if(!latch || !dt.dominates(&b,latch)) continue;
      auto done=completes.find(loop);
      if(done==completes.end()) {
        bool all=rets.completes(*loop);
        // An inner loop that may spin forever (`if(i>=16) for(;;);`) stops the count as well.
        if(all) for(auto *inner:loop->getLoopsInPreorder())
          if(inner!=loop && isa<SCEVCouldNotCompute>(se.getBackedgeTakenCount(inner))) { all=false;break; }
        done=completes.emplace(loop,all).first;
      }
      if(!done->second) continue;
      // The access also precedes the exit taken in the last pass.
      bool final_pass=true;
      SmallVector<BasicBlock*,4> exiting; loop->getExitingBlocks(exiting);
      for(auto *e:exiting) if(!dt.dominates(&b,e)) { final_pass=false;break; }
      for(auto &use:uses) {
      const Value *ptr=std::get<0>(use); int64_t width=std::get<1>(use); bool write=std::get<2>(use);
      if(width<=0) continue;
      const SCEV *whole=se.getSCEV(const_cast<Value*>(ptr));
      auto *rec=dyn_cast<SCEVAddRecExpr>(whole);
      const SCEVUnknown *base=nullptr; const SCEV *offset=nullptr; bool reloaded=false;
      if(rec) {
        base=dyn_cast<SCEVUnknown>(se.getPointerBase(rec->getStart()));
        if(base) offset=se.getMinusSCEV(rec->getStart(),base);
      } else if(objects.memory) {
        // The base pointer is read from memory in every iteration: the offset
        // from it is the recurrence, and the fact resolved for the load covers
        // every value it can produce.
        base=dyn_cast<SCEVUnknown>(se.getPointerBase(whole));
        if(base && isa<LoadInst>(base->getValue()) && li.getLoopFor(cast<LoadInst>(base->getValue())->getParent())==loop)
          rec=dyn_cast<SCEVAddRecExpr>(se.getMinusSCEV(whole,base));
        if(rec) { offset=rec->getStart(); reloaded=true; }
      }
      if(!rec || rec->getLoop()!=loop || !rec->isAffine() || !base || !offset) continue;
      auto *step=dyn_cast<SCEVConstant>(rec->getStepRecurrence(se));
      const SCEV *taken=se.getBackedgeTakenCount(loop);
      auto *trips=dyn_cast<SCEVConstant>(taken);
      auto *first=dyn_cast<SCEVConstant>(offset);
      if(!step || !first) continue;
      const APInt &d=step->getAPInt(), &o=first->getAPInt();
      if(d.getMinSignedBits()>31 || o.getMinSignedBits()>40) continue;
      int64_t stride=d.getSExtValue(), start=o.getSExtValue();
      int64_t count=0, low=0, high=0;
      auto span=[&](const APInt &n) {
        if(n.getActiveBits()>31 || n.isNullValue()) return false;
        count=n.getZExtValue()+(final_pass?1:0);
        int64_t last=start+stride*(count-1);
        low=std::min(start,last); high=std::max(start,last)+width;
        return true;
      };
      json::Array facts;
      auto measure=[&](const Chain &chain) {
        auto fact=objects.pointer(base->getValue(),chain,true);
        json::Array calls; for(auto *q:chain) calls.push_back(pos(*q));
        json::Object row{{"callers",std::move(calls)}};
        auto room=fact.getInteger("allocation_remaining"); auto under=fact.getInteger("before_allocation");
        if(room) {
          int64_t lead=fact.getInteger("allocation_offset").getValueOr(0);
          row["allocation_remaining"]=*room; row["allocation_offset"]=lead;
          row["exceeds"]=high>*room; row["before_start"]=low+lead<0;
        }
        else if(under) { row["before_allocation"]=*under; row["exceeds"]=false; row["before_start"]=low<*under; }
        else { row["exceeds"]=false; row["before_start"]=false; }
        if(auto ignored=fact.getBoolean("null_or_undef_origin_ignored")) row["null_or_undef_origin_ignored"]=*ignored;
        if(auto stored=fact.getBoolean("through_memory")) row["through_memory"]=*stored;
        facts.push_back(std::move(row));
      };
      if(!trips) {
        // A trip count made of values that exact string lengths fix.
        if(!string_engine || isa<SCEVCouldNotCompute>(taken)) continue;
        Strings::Charge charge(*string_engine);
        struct Finder {
          std::vector<const Value*> values;
          bool follow(const SCEV *s) { if(auto *u=dyn_cast<SCEVUnknown>(s)) values.push_back(u->getValue()); return true; }
          bool isDone() const { return false; }
        } finder;
        visitAll(taken,finder);
        if(finder.values.empty() || finder.values.size()>4) continue;
        std::vector<Chain> chains;
        bool cut=enumerate(&loop->getHeader()->front(),callers,eligible,chains);
        for(auto &chain:chains) for(bool assumed:{false,true}) {
          ValueToValueMap fixed; bool ok=true, fact=false; unsigned frames=0;
          for(auto *v:finder.values) {
            Strings::Num n;
            if(v->getType()->isIntegerTy()) n=string_engine->eval(v,chain,0,assumed);
            if(!n.ok || n.v.getBitWidth()!=v->getType()->getIntegerBitWidth()) { ok=false;break; }
            fact|=n.fact; frames=std::max(frames,n.frame);
            fixed[v]=ConstantInt::get(v->getContext(),n.v);
          }
          if(!ok || !fact) continue;
          auto *known=dyn_cast<SCEVConstant>(SCEVParameterRewriter::rewrite(taken,se,fixed,true));
          if(!known || !span(known->getAPInt()) || !string_engine->executes(loop->getHeader()->getTerminator(),chain,frames)) break;
          measure(chain);
          auto &row=*facts.back().getAsObject();
          row["iterations"]=count; row["low"]=low; row["high"]=high; row["basis"]=assumed?"if_initialized":"must";
          break;
        }
        if(!facts.empty())
          out.push_back(json::Object{{"where",pos(i)},{"access",write?"store":"load"},{"string_bound",true},
            {"first_offset",start},{"stride",stride},{"width",width},{"final_pass",final_pass},{"capped",cut},
            {"reloaded_base",reloaded},{"contexts",std::move(facts)}});
        continue;
      }
      if(!span(trips->getAPInt())) continue;
      measure({});
      bool capped=false;
      if(eligible(&loop->getHeader()->front())) for(auto *q:callers[&f]) {
        if(facts.size()>=65) {capped=true;break;}
        measure({q});
        if(eligible(q)) for(auto *z:callers[q->getFunction()]) {
          if(z->getFunction()==&f) continue;
          if(facts.size()>=65) {capped=true;break;}
          measure({q,z});
          if(eligible(z)) for(auto *y:callers[z->getFunction()]) {
            if(y->getFunction()==&f || y->getFunction()==q->getFunction()) continue;
            if(facts.size()>=65) {capped=true;break;}
            measure({q,z,y});
          }
        }
      }
      out.push_back(json::Object{{"where",pos(i)},{"access",write?"store":"load"},{"iterations",count},
        {"first_offset",start},{"stride",stride},{"width",width},{"low",low},{"high",high},
        {"final_pass",final_pass},{"capped",capped},{"reloaded_base",reloaded},{"contexts",std::move(facts)}});
      }
    }
  }
}
int main(int argc,char **argv) {
  bool loops=false,report=false,memory=true,contents=true,plain=true,accesses_only=false;
  const char *input=nullptr;
  for(int k=1;k<argc;++k) {
    StringRef arg(argv[k]);
    if(arg=="--loop-accesses") loops=true;
    else if(arg=="--report") report=true;
    else if(arg=="--no-memory") memory=false;
    else if(arg=="--no-strings") contents=false;
    else if(arg=="--no-accesses") plain=false;
    else if(arg=="--accesses") accesses_only=true;
    else if(arg.startswith("--") || input) return 2;
    else input=argv[k];
  }
  if(!input || int(loops)+int(report)+int(accesses_only)>1) return 2;
  LLVMContext ctx; SMDiagnostic err; auto m=parseIRFile(input,err,ctx);
  if(!m) {err.print(argv[0],errs());return 2;}
  TargetLibraryInfoImpl tli(Triple(m->getTargetTriple()));
  Objects objects{m->getDataLayout(),TargetLibraryInfo(tli)};
  objects.memory=memory;
  std::map<const Function*,Chain> callers;
  std::set<const BasicBlock*> straight;
  // Calls found not to return for the arguments they pass (for audit).
  json::Array guards;
  Live live;
  Returning rets(*m,objects.tli);
  objects.stops=[&](const CallInst &c) { return rets.stops(c); };
  objects.find_stopping(*m);
  // An indirect call whose callee is read from memory and can only be one
  // function there (a virtual call on an object built in the same function, a
  // constant table of functions) is a call of that function.
  if(memory) for(auto &f:*m) for(auto &b:f) for(auto &i:b) if(auto *q=dyn_cast<CallBase>(&i)) {
    if(!isa<CallInst>(q) && !isa<InvokeInst>(q)) continue;
    auto *v=q->getCalledOperand()->stripPointerCasts();
    if(!isa<LoadInst>(v)) continue;
    if(auto *dest=objects.function_pointer(v)) objects.devirt[q]=dest;
  }
  for(auto &f:*m) if(!f.isDeclaration()) {
    const BasicBlock *b=&f.getEntryBlock();
    for(;b && straight.insert(b).second;) {
      auto *br=dyn_cast<BranchInst>(b->getTerminator());
      b=br && br->isUnconditional()?br->getSuccessor(0):nullptr;
    }
    std::vector<const BasicBlock*> todo{&f.getEntryBlock()};
    while(!todo.empty()) {
      auto *block=todo.back();todo.pop_back();
      if(!live.blocks.insert(block).second) continue;
      // Calls in a folded-away arm, or after a call that never returns, are
      // not caller frames either.
      bool cut=false;
      for(auto &i:*block) {
        if(cut) { live.past.insert(&i); continue; }
        auto *q=dyn_cast<CallBase>(&i);
        if(!q || !(isa<CallInst>(q) || isa<InvokeInst>(q))) continue;
        // target(): also through an alias, a compatible cast or a proven
        // function pointer; walkable(): the body that runs.
        auto *dest=objects.target(q);
        if(dest && objects.walkable(dest) && dest!=&f && !q->hasOperandBundles() && !pos(i).empty())
          callers[dest].push_back(q);
        // Also a call that cannot return for the arguments it passes here.
        if(auto *plain=dyn_cast<CallInst>(q)) {
          cut=rets.stops(*plain);
          if(!cut && objects.cannot_return(plain,Ctx{})) { cut=true; if(!pos(i).empty()) guards.push_back(pos(i)); }
        }
      }
      if(!cut) objects.successors_of(block,Ctx{},8000,todo);
    }
  }
  Strings strings(*m,objects,rets);
  if(contents) string_engine=&strings;
  json::Array sites;
  std::map<const BasicBlock*,bool> cache;
  std::function<bool(const Instruction*)> eligible=[&](const Instruction *site) {
    const BasicBlock *b=site->getParent();
    if(!straight.count(b)) {
      auto it=cache.find(b);
      if(it==cache.end()) it=cache.emplace(b,reconverges(*b)).first;
      if(!it->second) return false;
    }
    return rets.clear(*site);
  };
  if(accesses_only) {
    Accesses acc(*m,objects,rets,live,callers);
    acc.run(sites);
    outs()<<json::Value(std::move(sites))<<"\n";
    return 0;
  }
  if(loops) {
    loop_accesses(*m,objects,callers,eligible,rets,live,sites);
    outs()<<json::Value(std::move(sites))<<"\n";
    return 0;
  }
  for(auto &f:*m) for(auto &b:f) for(auto &i:b) if(live(i)) {
    auto *c=dyn_cast<CallInst>(&i); StringRef name=c?api(*c):StringRef();
    if(name.empty() || pos(i).empty()) continue;
    json::Array facts;
    bool capped=false;
    facts.push_back(measure(*c,{},objects,name));
    if(eligible(c)) for(auto *q:callers[&f]) {
      if(facts.size()>=65) {capped=true;break;}
      facts.push_back(measure(*c,{q},objects,name));
      if(eligible(q)) for(auto *z:callers[q->getFunction()]) {
        if(z->getFunction()==&f) continue;
        if(facts.size()>=65) {capped=true;break;}
        facts.push_back(measure(*c,{q,z},objects,name));
        // Two further frames, under the same reconvergence condition.
        if(eligible(z)) for(auto *y:callers[z->getFunction()]) {
          if(y->getFunction()==&f || y->getFunction()==q->getFunction()) continue;
          if(facts.size()>=65) {capped=true;break;}
          facts.push_back(measure(*c,{q,z,y},objects,name));
          if(eligible(y)) for(auto *x:callers[y->getFunction()]) {
            if(x->getFunction()==&f || x->getFunction()==q->getFunction() || x->getFunction()==z->getFunction()) continue;
            if(facts.size()>=65) {capped=true;break;}
            facts.push_back(measure(*c,{q,z,y,x},objects,name));
          }
        }
      }
    }
    sites.push_back(json::Object{{"where",pos(i)},{"api",name},{"contexts",std::move(facts)},{"capped",capped},
      {"direct_callers",int64_t(callers[&f].size())},{"unavoidable_block",eligible(c)},
      // A length check that exact string lengths decide leaves no path to the call.
      {"never_runs",string_engine && string_engine->dead(c)}});
  }
  if(!report) { outs()<<json::Value(std::move(sites))<<"\n"; return 0; }
  // Every call instruction at a source position where some call instruction
  // cannot execute: [file, line, column, callee, constant length or null,
  // can execute]. An AST site none of whose instructions can execute is never
  // executed, and a call there is no caller context. Calls of one macro
  // expansion share a position; callee and length tell them apart.
  std::map<std::tuple<std::string,int64_t,int64_t>,std::vector<const CallBase*>> placed;
  std::set<std::tuple<std::string,int64_t,int64_t>> dead;
  for(auto &f:*m) for(auto &b:f) for(auto &i:b) if(auto *call=dyn_cast<CallBase>(&i)) {
    auto at=pos(i);
    if(at.empty()) continue;
    auto key=std::make_tuple(at[0].getAsString()->str(),*at[1].getAsInteger(),*at[2].getAsInteger());
    placed[key].push_back(call);
    if(!live(i)) dead.insert(key);
  }
  json::Array gone;
  for(auto &key:dead) for(auto *call:placed[key]) {
    json::Value length=nullptr; std::string name;
    if(auto *mem=dyn_cast<MemIntrinsic>(call)) {
      name=isa<MemSetInst>(mem)?"memset":isa<MemMoveInst>(mem)?"memmove":"memcpy";
      if(auto *n=dyn_cast<ConstantInt>(mem->getLength())) if(n->getValue().getActiveBits()<=62) length=int64_t(n->getZExtValue());
    } else if(auto *callee=call->getCalledFunction()) name=callee->getName().str();
    gone.push_back(json::Array{std::get<0>(key),std::get<1>(key),std::get<2>(key),name,std::move(length),live(*call)});
  }
  // What clang emitted at all, live or not. "call_positions": [file, line,
  // column, callee] of every call instruction (callee as in dead_calls, empty
  // when indirect). "functions": [file, line] of every defined function, as
  // its debug info places it; "functions_complete" says that each defined
  // function has such a place. A source call that has no instruction although
  // its function was emitted was dropped by the front end: it never executes.
  std::set<std::tuple<std::string,int64_t,int64_t,std::string>> emitted;
  for(auto &entry:placed) for(auto *call:entry.second) {
    std::string name;
    if(auto *mem=dyn_cast<MemIntrinsic>(call)) name=isa<MemSetInst>(mem)?"memset":isa<MemMoveInst>(mem)?"memmove":"memcpy";
    else if(auto *callee=dyn_cast<Function>(call->getCalledOperand()->stripPointerCasts())) name=callee->getName().str();
    emitted.emplace(std::get<0>(entry.first),std::get<1>(entry.first),std::get<2>(entry.first),name);
  }
  json::Array positions;
  for(auto &e:emitted) positions.push_back(json::Array{std::get<0>(e),std::get<1>(e),std::get<2>(e),std::get<3>(e)});
  std::set<std::pair<std::string,int64_t>> bodies; bool complete=true;
  for(auto &f:*m) if(!f.isDeclaration()) {
    auto *sp=f.getSubprogram();
    if(!sp || !sp->getLine() || sp->getFilename().empty()) { complete=false; continue; }
    SmallString<256> path;
    if(!sys::path::is_absolute(sp->getFilename())) path=sp->getDirectory();
    sys::path::append(path,sp->getFilename()); sys::path::remove_dots(path,true);
    bodies.emplace(path.str().str(),int64_t(sp->getLine()));
  }
  json::Array functions;
  for(auto &b:bodies) functions.push_back(json::Array{b.first,b.second});
  json::Array counted;
  loop_accesses(*m,objects,callers,eligible,rets,live,counted);
  // String copy calls: IR-only records, like the loops.
  json::Array texts;
  if(string_engine) for(auto &f:*m) for(auto &b:f) for(auto &i:b) if(live(i)) {
    auto *c=dyn_cast<CallInst>(&i);
    auto api=c?string_api(*c,m->getDataLayout()):None;
    if(!api || pos(i).empty()) continue;
    std::vector<Chain> chains;
    bool capped=enumerate(c,callers,eligible,chains);
    json::Array facts;
    for(auto &chain:chains) facts.push_back(measure_string(*c,chain,objects,*api));
    texts.push_back(json::Object{{"where",pos(i)},{"api",api->name},{"kind",std::string(1,api->kind)},
      {"width",int64_t(api->width)},{"contexts",std::move(facts)},{"capped",capped},
      {"direct_callers",int64_t(callers[&f].size())},{"never_runs",strings.dead(c)}});
  }
  // Plain loads and stores (extent_accesses.h): IR-only records, last, so
  // that their walks cannot use up the budget of the records above.
  json::Array plain_rows;
  Accesses acc(*m,objects,rets,live,callers);
  if(plain) acc.run(plain_rows);
  outs()<<json::Value(json::Object{{"sites",std::move(sites)},{"loops",std::move(counted)},{"dead_calls",std::move(gone)},
    {"accesses",std::move(plain_rows)},{"access_stats",json::Object{{"examined",int64_t(acc.examined)},{"candidates",int64_t(acc.candidates)},
      {"work",int64_t(acc.work)},{"budget_spent",acc.spent}}},
    {"call_positions",std::move(positions)},{"functions",std::move(functions)},{"functions_complete",complete},
    {"guard_stops",std::move(guards)},{"strings",std::move(texts)},
    {"string_work",int64_t(strings.work)},{"string_budget_spent",strings.spent()}})<<"\n";
}
