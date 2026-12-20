// String contents of identified objects, for call_extents_joins.cpp (included
// there once Objects and Returning are defined).
//
// One engine answers "how long is the string at p when instruction `at` runs
// in this calling context": a forward must-dataflow over the bytes of the one
// object p points into, from the frame that creates the object down the chain
// to `at`. Each byte is a known value, "never written since the object was
// created", or unknown; paths join to unknown where they disagree.
//
//   must fact       on every execution of `at` in the context the first `min`
//                   elements are non-zero (and, when `exact`, the next one is
//                   zero: strlen/wcslen returns exactly `min`).
//   if_initialized  the same on every execution that has stored all those
//                   elements; any other execution reads an element of a fresh
//                   alloca/malloc/new object that was never written. Such a
//                   fact supports only "overflow or uninitialized read"
//                   (tier "potential"), never a must claim.
//
// The engine abstains (no fact) on: a pointer with more than one origin, an
// object created in a frame that has returned, in a CFG cycle or larger than
// CAP bytes, a mutable global, recursion, a function it cannot iterate to a
// fixed point, and when its work budget is spent. A write it cannot place
// makes the bytes it may touch unknown:
//   - a store/fill/copy through a pointer that is this object at an unknown
//     offset, or that may be this object (the address has escaped and the
//     pointer is not shown to be another object);
//   - a library string write (unknown from its destination offset on);
//   - any call that may write memory once the address has escaped; a call or
//     any other instruction that receives a pointer into the object and is
//     not modelled (which also counts as an escape); an unwind edge.
// The address has escaped once a pointer into the object is stored, converted
// or handed to code that is not walked. Before that only SSA values derived
// from the allocation can point into it (`derived`, a superset over the whole
// module). Callees with a body that runs (Objects::walkable) are analysed in
// place with their parameters bound to the call.
//
// Assumptions, as for the memory walk: no undefined behaviour before `at`, no
// concurrent writer (thread, signal handler), wchar_t as the module declares.
//
// A fact about contents does not say that the site runs: a hand-written bound
// (`if(strlen(s)<sizeof d) strcpy(d,s);`) makes the site dead exactly when the
// fact would matter. Claims built on a fact therefore need executes(): in the
// site's frame and in every frame up to the one that created the object, the
// site (the call) can be reached, conditions are folded with the context and with
// exact string lengths, and every branch that decides whether the site is
// reached, and every call on the way that may not return, must be unable to
// depend on memory contents (an allocation-failure exit or a test of a plain
// parameter passes; `if(!fits(s,n)) return;` and `if(n<cap)` with n a string
// length do not; an unknown function called with constants passes only while
// nothing read from memory can have been left where it could look, and only
// where neither a branch decided by a string length nor a branch that may
// depend on memory chooses whether it is met: `if(strlen(s)>=n) error(1,0,
// "..."); strcpy(d,s);` is refused, since error() may not come back). A
// write of a constant counts as leaving something where it could look when
// a branch that may depend on memory decides whether it runs: `if(b[60]!=0)
// g_flag=1; ext0(); strcpy(d,b);` is refused too (handed_before()).
#include "llvm/ADT/PostOrderIterator.h"
#include <memory>

struct StringApi {
  StringRef name;
  char kind=0;        // 'c' copy, 'n' counted copy, 'a' append, 'A' counted append, 'm' wide block transfer
  unsigned width=1;   // bytes per element
  int count=-1;       // index of the element-count argument
};
// An external declaration called with its own prototype and no builtin opt-out.
static bool library_call(const CallBase &c) {
  auto *f=c.getCalledFunction();
  return f && f->isDeclaration() && !f->isIntrinsic() && f->hasExternalLinkage() && !c.isNoBuiltin() &&
         !c.getFunction()->hasFnAttribute("no-builtins") && c.getFunctionType()==f->getFunctionType() &&
         c.getCallingConv()==CallingConv::C && !c.getFunction()->hasFnAttribute(("no-builtin-"+f->getName()).str());
}
static unsigned wide_width(const Module &m) {
  auto *v=mdconst::extract_or_null<ConstantInt>(m.getModuleFlag("wchar_size"));
  return v && (v->getZExtValue()==2 || v->getZExtValue()==4)?unsigned(v->getZExtValue()):0;
}
// Recognised by name and exact prototype: E(E,E[,Z[,Z]]) with E a pointer to
// the element type and Z the size type. The trailing object size of a _chk
// variant plays no part.
static Optional<StringApi> string_api(const CallBase &c,const DataLayout &dl) {
  if(!library_call(c)) return None;
  auto *f=c.getCalledFunction(); auto *t=f->getFunctionType();
  if(t->isVarArg() || t->getNumParams()<2) return None;
  struct Row { const char *name; char kind; bool wide; unsigned params; };
  static const Row rows[]={
    {"strcpy",'c',false,2},{"stpcpy",'c',false,2},{"strncpy",'n',false,3},{"stpncpy",'n',false,3},
    {"strcat",'a',false,2},{"strncat",'A',false,3},
    {"__strcpy_chk",'c',false,3},{"__stpcpy_chk",'c',false,3},{"__strncpy_chk",'n',false,4},{"__stpncpy_chk",'n',false,4},
    {"__strcat_chk",'a',false,3},{"__strncat_chk",'A',false,4},
    {"wcscpy",'c',true,2},{"wcpcpy",'c',true,2},{"wcsncpy",'n',true,3},{"wcpncpy",'n',true,3},
    {"wcscat",'a',true,2},{"wcsncat",'A',true,3},{"wmemcpy",'m',true,3},{"wmemmove",'m',true,3},{"wmempcpy",'m',true,3},
    {"__wcscpy_chk",'c',true,3},{"__wcpcpy_chk",'c',true,3},{"__wcsncpy_chk",'n',true,4},{"__wcpncpy_chk",'n',true,4},
    {"__wcscat_chk",'a',true,3},{"__wcsncat_chk",'A',true,4},{"__wmemcpy_chk",'m',true,4},{"__wmemmove_chk",'m',true,4}};
  for(auto &r:rows) if(f->getName()==r.name) {
    unsigned w=r.wide?wide_width(*f->getParent()):1;
    if(!w || t->getNumParams()!=r.params) return None;
    auto *elem=Type::getIntNPtrTy(c.getContext(),8*w);
    auto *size=dl.getIntPtrType(c.getContext());
    if(t->getReturnType()!=elem || t->getParamType(0)!=elem || t->getParamType(1)!=elem) return None;
    for(unsigned i=2;i<r.params;++i) if(t->getParamType(i)!=size) return None;
    bool counted=r.kind=='n' || r.kind=='A' || r.kind=='m';
    return StringApi{f->getName(),r.kind,w,counted?2:-1};
  }
  return None;
}
// strlen / wcslen with the prototype Z(E): the element width, else 0.
static unsigned length_call(const CallBase &c,const DataLayout &dl) {
  if(!library_call(c)) return 0;
  auto *f=c.getCalledFunction(); auto *t=f->getFunctionType();
  bool wide=f->getName()=="wcslen";
  if(!wide && f->getName()!="strlen") return 0;
  unsigned w=wide?wide_width(*f->getParent()):1;
  if(!w || t->isVarArg() || t->getNumParams()!=1 || t->getReturnType()!=dl.getIntPtrType(c.getContext()) ||
     t->getParamType(0)!=Type::getIntNPtrTy(c.getContext(),8*w)) return 0;
  return w;
}
// wmemset with the prototype E(E,wchar_t,Z): the element width, else 0.
static unsigned wide_fill(const CallBase &c,const DataLayout &dl) {
  if(!library_call(c) || c.getCalledFunction()->getName()!="wmemset") return 0;
  auto *t=c.getFunctionType(); unsigned w=wide_width(*c.getModule());
  if(!w || t->isVarArg() || t->getNumParams()!=3) return 0;
  auto *elem=Type::getIntNPtrTy(c.getContext(),8*w);
  if(t->getReturnType()!=elem || t->getParamType(0)!=elem || !t->getParamType(1)->isIntegerTy(8*w) ||
     t->getParamType(2)!=dl.getIntPtrType(c.getContext())) return 0;
  return w;
}

struct Strings {
  Module &m; Objects &objects; const Returning &rets; const DataLayout &dl;
  static constexpr uint64_t CAP=4096;            // largest object tracked, bytes
  static constexpr uint64_t LIMIT=24000000;      // work per module; past it every query abstains
  uint64_t work=0, held=0;
  unsigned nesting=0, reentered=0;
  Strings(Module &mod,Objects &o,const Returning &r):m(mod),objects(o),rets(r),dl(mod.getDataLayout()) {
    for(auto &f:m) for(auto &b:f) for(auto &i:b) if(auto *cb=dyn_cast<CallBase>(&i))
      if(auto *dest=objects.target(cb)) calls_of[dest].push_back(cb);
  }
  bool spent() const { return work>LIMIT; }
  // Memory walks made for strings are charged to this engine, not to the
  // budget the pointer queries of the other rules share.
  struct Charge {
    Strings &s; uint64_t before;
    explicit Charge(Strings &owner):s(owner),before(owner.objects.spent) {}
    ~Charge() { s.work+=s.objects.spent-before; s.objects.spent=before; }
  };
  std::map<const Function*,std::vector<const CallBase*>> calls_of;
  std::map<Chain,unsigned> chains;
  unsigned id(const Chain &c) { unsigned next=unsigned(chains.size()); return chains.emplace(c,next).first->second; }
  static Chain above(const Chain &chain,size_t k) { return Chain(chain.begin()+std::min(k,chain.size()),chain.end()); }

  // --- One object and offset ------------------------------------------------
  // Objects::root() extended over PHI/select whose incoming pointers (other
  // than null/undef) all give the same place, and over the returns of a
  // walkable callee. `end`: the context in which the object was named.
  bool single(const Value *p,Ctx ctx,Root &out,std::set<const Value*> &open,unsigned level,Ctx *end=nullptr) {
    int64_t off=0; bool exact=true;
    auto agree=[&](const std::vector<const Value*> &values,const Ctx &in) {
      Root first; bool have=false;
      for(auto *v:values) {
        auto *base=v->stripPointerCasts();
        if(isa<ConstantPointerNull>(base) || isa<UndefValue>(base)) continue;
        Root r;
        if(!single(v,in,r,open,level+1,end)) return false;
        if(!have) { first=r; have=true; continue; }
        if(r.obj!=first.obj || r.fresh!=first.fresh || r.exact!=first.exact || (r.exact && r.off!=first.off)) return false;
      }
      if(!have) return false;
      out=first; out.off+=off; out.exact=out.exact && exact;
      return true;
    };
    for(unsigned guard=0;guard<32;++guard) {
      if(!p->getType()->isPointerTy() || level>6) return false;
      unsigned bits=dl.getIndexTypeSizeInBits(p->getType());
      if(!bits || bits>64) return false;
      APInt step(bits,0);
      p=p->stripAndAccumulateConstantOffsets(dl,step,false);
      if(step.getMinSignedBits()>40 || off>(INT64_MAX>>2) || off<-(INT64_MAX>>2)) return false;
      off+=step.getSExtValue();
      if(auto *a=dyn_cast<Argument>(p)) {
        if(a->hasInAllocaAttr() || a->hasByValAttr()) return false;
        if(ctx.depth>=ctx.chain.size() || a->getParent()!=objects.target(ctx.chain[ctx.depth])) return false;
        p=ctx.chain[ctx.depth]->getArgOperand(a->getArgNo()); ++ctx.depth; continue;
      }
      if(auto *l=dyn_cast<LoadInst>(p)) {
        std::vector<Def> defs;
        if(level>=3 || !objects.load_defs(l,ctx,defs,level+1) || defs.size()!=1) return false;
        p=defs[0].value; ctx=defs[0].ctx; continue;
      }
      if(isa<PHINode>(p) || isa<SelectInst>(p)) {
        if(open.size()>24 || !open.insert(p).second) return false;
        std::vector<const Value*> values;
        if(auto *phi=dyn_cast<PHINode>(p)) { for(auto &v:phi->incoming_values()) if(v.get()!=p) values.push_back(v.get()); }
        else { values.push_back(cast<SelectInst>(p)->getTrueValue()); values.push_back(cast<SelectInst>(p)->getFalseValue()); }
        bool same=agree(values,ctx);
        open.erase(p);
        return same;
      }
      if(auto *gep=dyn_cast<GEPOperator>(p)) { p=gep->getPointerOperand(); exact=false; continue; }
      if(auto *g=dyn_cast<GlobalVariable>(p)) {
        if(g->isThreadLocal()) return false;
        out=Root{p,off,false,exact}; if(end) *end=ctx; return true;
      }
      if(isa<AllocaInst>(p) || objects.heap(p)) { out=Root{p,off,ctx.depth<ctx.inner,exact}; if(end) *end=ctx; return true; }
      auto *c=dyn_cast<CallBase>(p);
      const Function *f=c?objects.target(c):nullptr;
      if(!f || !objects.walkable(f) || c->hasOperandBundles() || ctx.chain.size()>12 || open.size()>24 || !open.insert(f).second) return false;
      // Inside the callee its parameters bind to this call; its frame has returned.
      Ctx in; in.chain.push_back(c);
      in.chain.insert(in.chain.end(),ctx.chain.begin()+std::min<size_t>(ctx.depth,ctx.chain.size()),ctx.chain.end());
      in.inner=1+(ctx.inner>ctx.depth?ctx.inner-ctx.depth:0);
      std::vector<const Value*> values;
      for(auto &b:*f) if(auto *r=dyn_cast<ReturnInst>(b.getTerminator())) if(r->getReturnValue()) values.push_back(r->getReturnValue());
      bool same=agree(values,in);
      open.erase(f);
      return same;
    }
    return false;
  }
  bool locate(const Value *p,const Ctx &ctx,Root &out,Ctx *end=nullptr) {
    objects.steps=2000;
    std::set<const Value*> open;
    return single(p,ctx,out,open,0,end);
  }

  // --- The object under analysis --------------------------------------------
  struct Scope {
    const Instruction *obj=nullptr; uint64_t size=0;
    // Every SSA value that can point into the object while its address has
    // not escaped; `content`: some write through one of them can make a byte
    // non-zero; `leaves`: the address is stored somewhere; `open`: it is
    // stored, converted or handed to code that could keep it.
    std::set<const Value*> derived;
    bool ok=true, content=false, leaves=false, open=false;
  };
  std::map<const Value*,std::unique_ptr<Scope>> scopes;
  Scope *cur=nullptr;
  Scope &scope(const Instruction *obj) {
    auto &slot=scopes[obj];
    if(slot) return *slot;
    slot=std::make_unique<Scope>();
    Scope &s=*slot; s.obj=obj;
    std::vector<const Value*> todo{obj};
    s.derived.insert(obj);
    auto add=[&](const Value *v) { if(s.derived.insert(v).second) todo.push_back(v); };
    while(!todo.empty() && s.ok) {
      auto *v=todo.back(); todo.pop_back();
      if(s.derived.size()>2048) { s.ok=false; break; }
      for(auto *u:v->users()) {
        if(isa<GetElementPtrInst>(u)) { if(cast<GetElementPtrInst>(u)->getPointerOperand()==v) add(u); }
        else if(isa<BitCastInst>(u) || isa<PHINode>(u)) add(u);
        else if(auto *sel=dyn_cast<SelectInst>(u)) { if(sel->getCondition()!=v) add(u); }
        else if(auto *st=dyn_cast<StoreInst>(u)) {
          if(st->getValueOperand()==v) s.leaves=s.open=true;
          else if(auto *k=dyn_cast<ConstantInt>(st->getValueOperand())) { if(!k->isZero()) s.content=true; }
        }
        else if(auto *ret=dyn_cast<ReturnInst>(u)) { for(auto *call:calls_of[ret->getFunction()]) add(call); }
        else if(auto *cb=dyn_cast<CallBase>(u)) {
          if(auto *fill=dyn_cast<MemSetInst>(cb)) { auto *k=dyn_cast<ConstantInt>(fill->getValue()); if(fill->getRawDest()==v && k && !k->isZero()) s.content=true; continue; }
          if(auto *copy=dyn_cast<MemTransferInst>(cb)) { if(copy->getRawDest()==v) s.content=true; continue; }
          if(isa<DbgInfoIntrinsic>(cb) || length_call(*cb,dl)) continue;
          if(wide_fill(*cb,dl)) { if(cb->getArgOperand(0)==v) { s.content=true; add(cb); } continue; }
          // The library string writers return a pointer into their destination.
          if(string_api(*cb,dl)) { if(cb->getArgOperand(0)==v) add(cb); continue; }
          const Function *f=objects.target(cb);
          if(f && objects.walkable(f) && !cb->hasOperandBundles() && cb->getCalledOperand()!=v) {
            for(unsigned i=0;i<cb->arg_size();++i) if(cb->getArgOperand(i)==v) add(f->getArg(i));
          } else s.open=true;
        }
        else if(!isa<LoadInst>(u) && !isa<ICmpInst>(u)) s.open=true;
      }
    }
    return s;
  }

  // --- Byte states ----------------------------------------------------------
  // -1 unknown, -2 never written since the object was created, 0..255 the
  // value, value|256 the value on every path that wrote the byte at all.
  struct St {
    bool reached=false, esc=false;
    std::vector<int16_t> b;
    bool operator==(const St &o) const { return reached==o.reached && esc==o.esc && b==o.b; }
  };
  static void kill(St &s) { std::fill(s.b.begin(),s.b.end(),int16_t(-1)); }
  static void kill_from(St &s,int64_t off) { if(off<0) kill(s); else for(size_t i=size_t(off);i<s.b.size();++i) s.b[i]=-1; }
  static void write(St &s,int64_t off,const std::vector<int16_t> &bytes) {
    if(off<0 || uint64_t(off)+bytes.size()>s.b.size()) { kill(s); return; }
    std::copy(bytes.begin(),bytes.end(),s.b.begin()+off);
  }
  static St lost(size_t size) { St s; s.reached=true; s.esc=true; s.b.assign(size,int16_t(-1)); return s; }
  void join(St &a,const St &b) {
    if(!b.reached) return;
    if(!a.reached) { a=b; return; }
    work+=1+a.b.size()/32;
    a.esc=a.esc || b.esc;
    for(size_t i=0;i<a.b.size();++i) {
      int16_t x=a.b[i], y=b.b[i];
      if(x==y) continue;
      if(x==-1 || y==-1) a.b[i]=-1;
      else if(x==-2 || y==-2) a.b[i]=int16_t(((x==-2?y:x)&255)|256);
      else a.b[i]=(x&255)==(y&255)?int16_t((x&255)|256):int16_t(-1);
    }
  }
  std::map<const GlobalVariable*,std::vector<int16_t>> images;
  // The initializer bytes of a constant global (unknown where it has none).
  const std::vector<int16_t> &image(const GlobalVariable *g) {
    auto it=images.find(g);
    if(it!=images.end()) return it->second;
    auto &out=images[g];
    if(!g->isConstant() || !g->hasDefinitiveInitializer() || !g->getValueType()->isSized()) return out;
    uint64_t total=dl.getTypeAllocSize(g->getValueType());
    if(total>(1u<<16)) return out;
    out.assign(total,-1);
    auto *i8=Type::getInt8Ty(m.getContext());
    auto *base=ConstantExpr::getBitCast(const_cast<GlobalVariable*>(g),i8->getPointerTo(g->getAddressSpace()));
    for(uint64_t i=0;i<total;++i) {
      auto *at=ConstantExpr::getGetElementPtr(i8,base,ConstantInt::get(Type::getInt64Ty(m.getContext()),i));
      if(auto *c=dyn_cast_or_null<ConstantInt>(ConstantFoldLoadFromConstPtr(at,i8,dl))) out[i]=int16_t(c->getZExtValue());
    }
    work+=total;
    return out;
  }
  std::vector<int16_t> copied(const Value *src,uint64_t n) {
    std::vector<int16_t> out(n,-1);
    unsigned bits=dl.getIndexTypeSizeInBits(src->getType());
    if(!bits || bits>64) return out;
    APInt k(bits,0);
    auto *g=dyn_cast<GlobalVariable>(src->stripAndAccumulateConstantOffsets(dl,k,false));
    if(!g || k.isNegative() || k.getActiveBits()>40) return out;
    auto &bytes=image(g);
    for(uint64_t i=0;i<n && k.getZExtValue()+i<bytes.size();++i) out[i]=bytes[k.getZExtValue()+i];
    return out;
  }
  std::vector<int16_t> scalar(const APInt &v,unsigned bytes) {
    std::vector<int16_t> out(bytes,-1);
    if(!dl.isLittleEndian() || v.getBitWidth()!=bytes*8) return out;
    for(unsigned i=0;i<bytes;++i) out[i]=int16_t(v.extractBits(8,i*8).getZExtValue());
    return out;
  }

  // --- Where a written pointer points ---------------------------------------
  enum Where { Same, Other, Unknown };
  struct Place { Where where=Unknown; bool exact=false; int64_t off=0; };
  std::map<std::tuple<const Value*,const Value*,unsigned>,Place> places;
  Place place(const Value *p,const Ctx &ctx,const St &st) {
    auto key=std::make_tuple((const Value*)cur->obj,p,id(ctx.chain));
    auto it=places.find(key);
    if(it==places.end()) {
      Place w; Root r;
      if(locate(p,ctx,r)) {
        if(r.obj==cur->obj && !r.fresh) { w.where=Same; w.exact=r.exact; w.off=r.off; }
        else w.where=Other;
      } else if(cur->derived.count(p) || cur->derived.count(p->stripPointerCasts())) { w.where=Same; w.exact=false; }
      it=places.emplace(key,w).first;
    }
    Place w=it->second;
    // No pointer into the object exists outside `derived` before it escapes.
    if(w.where==Unknown && !st.esc) w.where=Other;
    return w;
  }

  // --- Transfer -------------------------------------------------------------
  struct Flow {
    std::map<const BasicBlock*,St> out;
    std::set<const BasicBlock*> entered;
    St ret; bool done=false, failed=false;
  };
  std::map<std::tuple<const Value*,const Function*,unsigned,bool,std::vector<int16_t>>,std::unique_ptr<Flow>> flows;
  void step(const Instruction &i,const Ctx &ctx,St &st,unsigned depth) {
    ++work;
    auto der=[&](const Value *v) { return cur->derived.count(v)!=0; };
    if(&i==cur->obj) {
      int16_t fresh=isa<AllocaInst>(i)?-2:isCallocLikeFn(&i,&objects.tli)?0:isMallocLikeFn(&i,&objects.tli)?-2:-1;
      std::fill(st.b.begin(),st.b.end(),fresh);
      return;
    }
    if(auto *s=dyn_cast<StoreInst>(&i)) {
      if(der(s->getValueOperand())) st.esc=true;
      Place w=place(s->getPointerOperand(),ctx,st);
      if(w.where==Other) return;
      Type *held=s->getValueOperand()->getType();
      if(w.where==Unknown || !w.exact || !held->isSized()) { kill(st); return; }
      unsigned n=unsigned(dl.getTypeStoreSize(held));
      auto *k=dyn_cast<ConstantInt>(s->getValueOperand());
      write(st,w.off,k && s->isSimple()?scalar(k->getValue(),n):std::vector<int16_t>(n,-1));
      return;
    }
    if(auto *mem=dyn_cast<MemIntrinsic>(&i)) {
      Place w=place(mem->getRawDest(),ctx,st);
      if(w.where==Other) return;
      if(w.where==Unknown || !w.exact) { kill(st); return; }
      auto *n=dyn_cast<ConstantInt>(mem->getLength());
      if(!n || n->getValue().getActiveBits()>31) { kill_from(st,w.off); return; }
      uint64_t len=n->getZExtValue();
      if(auto *fill=dyn_cast<MemSetInst>(mem)) {
        auto *v=dyn_cast<ConstantInt>(fill->getValue());
        write(st,w.off,std::vector<int16_t>(len,v && !mem->isVolatile()?int16_t(v->getZExtValue()&255):int16_t(-1)));
      } else write(st,w.off,mem->isVolatile()?std::vector<int16_t>(len,-1):copied(cast<MemTransferInst>(mem)->getRawSource(),len));
      return;
    }
    if(isa<DbgInfoIntrinsic>(i) || isa<GetElementPtrInst>(i) || isa<BitCastInst>(i) || isa<PHINode>(i) || isa<SelectInst>(i) ||
       isa<LoadInst>(i) || isa<ICmpInst>(i) || isa<ReturnInst>(i) || isa<BranchInst>(i) || isa<SwitchInst>(i) || isa<UnreachableInst>(i)) return;
    bool passes=false;
    for(auto &op:i.operands()) if(der(op.get())) { passes=true;break; }
    auto *cb=dyn_cast<CallBase>(&i);
    if(!cb || isa<IntrinsicInst>(cb)) {
      if(passes) st.esc=true;
      if((passes || st.esc) && (i.mayWriteToMemory() || passes)) kill(st);
      return;
    }
    // Inline assembly is not modelled. Control can come back to a setjmp-like
    // call from any later point, with whatever was written until then.
    if(cb->isInlineAsm() || cb->hasFnAttr(Attribute::ReturnsTwice)) { st=lost(st.b.size()); return; }
    // Execution does not continue past a call that never returns.
    if(auto *ci=dyn_cast<CallInst>(cb)) if(rets.stops(*ci)) { st=St{}; return; }
    if(length_call(*cb,dl)) return;
    if(unsigned w=wide_fill(*cb,dl)) {
      Place at=place(cb->getArgOperand(0),ctx,st);
      if(at.where==Other) return;
      if(at.where==Unknown || !at.exact) { kill(st); return; }
      auto *v=dyn_cast<ConstantInt>(cb->getArgOperand(1)); auto *n=dyn_cast<ConstantInt>(cb->getArgOperand(2));
      if(!v || !n || n->getValue().getActiveBits()>20) { kill_from(st,at.off); return; }
      auto one=scalar(v->getValue(),w); std::vector<int16_t> all;
      for(uint64_t k=0;k<n->getZExtValue();++k) all.insert(all.end(),one.begin(),one.end());
      write(st,at.off,all);
      return;
    }
    if(string_api(*cb,dl)) {
      Place at=place(cb->getArgOperand(0),ctx,st);
      if(at.where==Other) return;
      if(at.where==Unknown || !at.exact) kill(st); else kill_from(st,at.off);
      return;
    }
    // Reads only and hands no pointer back: not a write. A result wide enough
    // to carry the address counts as an escape.
    if(cb->onlyReadsMemory() && !cb->getType()->isPointerTy() && isa<CallInst>(cb)) {
      Type *t=cb->getType();
      bool narrow=t->isVoidTy() || t->isFloatingPointTy() || (t->isIntegerTy() && t->getIntegerBitWidth()<dl.getPointerSizeInBits(0));
      if(passes && !narrow) st.esc=true;
      return;
    }
    const Function *f=objects.target(cb);
    if(f && library_call(*cb) && (isAllocationFn(cb,&objects.tli) || isFreeCall(cb,&objects.tli))) {
      for(auto &arg:cb->args()) if(arg->getType()->isPointerTy() && place(arg.get(),ctx,st).where!=Other) {
        if(der(arg.get())) st.esc=true;
        kill(st);
      }
      return;
    }
    if(f && !f->isDeclaration()) {
      // Code that receives no pointer into the object cannot reach it before it escapes.
      if(!passes && !st.esc) return;
      if(objects.walkable(f) && !cb->hasOperandBundles() && depth<4 && ctx.chain.size()<=12 &&
         !objects.on_stack(f,ctx,cb->getFunction())) {
        Ctx in; in.chain.push_back(cb);
        in.chain.insert(in.chain.end(),ctx.chain.begin()+std::min<size_t>(ctx.depth,ctx.chain.size()),ctx.chain.end());
        if(Flow *inner=flow(f,in,st,depth+1)) { st=inner->failed?lost(st.b.size()):inner->ret; return; }
      }
      st.esc=true; kill(st);
      return;
    }
    if(passes) { st.esc=true; kill(st); return; }
    if(st.esc && !cb->onlyReadsMemory()) kill(st);
  }
  St through(const BasicBlock *b,const Ctx &ctx,St st,unsigned depth,const Instruction *stop) {
    if(!st.reached) return st;
    for(auto &i:*b) {
      if(&i==stop) break;
      step(i,ctx,st,depth);
      if(!st.reached) break;
    }
    return st;
  }

  // --- Feasible control flow ------------------------------------------------
  // The one successor a block's terminator selects in this context: its
  // condition folds (Objects::fold) or is fixed by exact string lengths.
  std::map<std::pair<const BasicBlock*,unsigned>,const BasicBlock*> selected;
  const BasicBlock *taken(const BasicBlock *from,const Ctx &ctx) {
    auto *term=from->getTerminator();
    const Value *cond=nullptr;
    if(auto *br=dyn_cast<BranchInst>(term)) { if(br->isConditional()) cond=br->getCondition(); }
    else if(auto *sw=dyn_cast<SwitchInst>(term)) cond=sw->getCondition();
    if(!cond) return nullptr;
    auto key=std::make_pair(from,id(ctx.chain));
    auto it=selected.find(key);
    if(it!=selected.end()) return it->second;
    unsigned before=reentered;
    auto *c=dyn_cast_or_null<ConstantInt>(objects.fold(cond,ctx,2000));
    bool measured=false;
    if(!c) {
      Num n=eval(cond,ctx.chain,ctx.depth,false);
      if(n.ok) { c=ConstantInt::get(m.getContext(),n.v); measured=n.fact; }
    }
    const BasicBlock *only=nullptr;
    if(c && c->getType()==cond->getType()) {
      if(auto *br=dyn_cast<BranchInst>(term)) only=br->getSuccessor(c->isZero()?1:0);
      else only=cast<SwitchInst>(term)->findCaseValue(c)->getCaseSuccessor();
    }
    // An answer weakened by a query that was already under way is not kept.
    if(only || reentered==before) { selected[key]=only; if(only && measured) by_length.insert(key); }
    return only;
  }
  // Branches that taken() decided with a string length.
  std::set<std::pair<const BasicBlock*,unsigned>> by_length;
  bool length_decided(const BasicBlock *from,const Ctx &ctx) { return by_length.count(std::make_pair(from,id(ctx.chain)))!=0; }
  bool feasible(const BasicBlock *from,const BasicBlock *to,const Ctx &ctx) {
    auto *only=taken(from,ctx);
    return !only || only==to;
  }
  struct Shape {
    DominatorTree dt; LoopInfo li; AssumptionCache ac; ScalarEvolution se;
    Shape(Function &f,TargetLibraryInfo &tli):dt(f),li(dt),ac(f),se(f,tli,ac,dt,li) {}
  };
  std::map<const Function*,std::unique_ptr<Shape>> shapes;
  // Loop headers left only after at least one trip round the loop (a constant,
  // non-zero backedge-taken count).
  std::map<const BasicBlock*,const Loop*> turned;
  const Loop *turns(const BasicBlock *header) {
    auto it=turned.find(header);
    if(it!=turned.end()) return it->second;
    auto *f=header->getParent();
    auto &shape=shapes[f];
    if(!shape) shape=std::make_unique<Shape>(*const_cast<Function*>(f),objects.tli);
    const Loop *loop=shape->li.getLoopFor(header);
    if(loop && loop->getHeader()!=header) loop=nullptr;
    if(loop) {
      auto *n=dyn_cast<SCEVConstant>(shape->se.getBackedgeTakenCount(loop));
      if(!n || n->getAPInt().isNullValue()) loop=nullptr;
    }
    return turned[header]=loop;
  }
  std::map<const BasicBlock*,bool> cycles;
  bool cyclic(const BasicBlock *b) {
    auto it=cycles.find(b);
    if(it!=cycles.end()) return it->second;
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo(succ_begin(b),succ_end(b));
    bool found=false;
    while(!todo.empty() && !found) {
      auto *x=todo.back(); todo.pop_back();
      if(x==b) { found=true; break; }
      if(seen.insert(x).second) for(auto *s:successors(x)) todo.push_back(s);
    }
    return cycles[b]=found;
  }
  St edge(Flow &F,const Ctx &ctx,const BasicBlock *p,const BasicBlock *b,unsigned depth) {
    if(!F.entered.count(p)) return St{};
    auto *term=p->getTerminator();
    size_t size=cur->size;
    if(auto *inv=dyn_cast<InvokeInst>(term)) { if(inv->getUnwindDest()==b) return lost(size); }
    else if(!isa<BranchInst>(term) && !isa<SwitchInst>(term)) return lost(size);
    if(!feasible(p,b,ctx)) return St{};
    if(const Loop *loop=turns(p)) if(!loop->contains(b)) {
      // The exit is first taken after a backedge: only the loop feeds it.
      St in;
      for(auto *q:predecessors(p)) if(loop->contains(q)) join(in,edge(F,ctx,q,p,depth));
      return through(p,ctx,std::move(in),depth,nullptr);
    }
    auto it=F.out.find(p);
    return it==F.out.end()?St{}:it->second;
  }
  St input(Flow &F,const Function *f,const Ctx &ctx,const St &entry,const BasicBlock *b,unsigned depth) {
    if(F.failed) return lost(entry.b.size());
    St in;
    if(b==&f->getEntryBlock()) in=entry;
    for(auto *p:predecessors(b)) join(in,edge(F,ctx,p,b,depth));
    return in;
  }
  // Forward fixed point over one function entered with `entry`. Null: the
  // same flow is still being computed further up (a nested query).
  Flow *flow(const Function *f,const Ctx &ctx,const St &entry,unsigned depth) {
    auto key=std::make_tuple((const Value*)cur->obj,f,id(ctx.chain),entry.esc,entry.b);
    auto found=flows.find(key);
    if(found!=flows.end()) {
      if(!found->second->done) { ++reentered; return nullptr; }
      return found->second.get();
    }
    Flow &F=*(flows[key]=std::make_unique<Flow>());
    held+=f->size()*(entry.b.size()*2+64);
    ReversePostOrderTraversal<const Function*> order(f);
    bool changed=true;
    for(unsigned round=0;changed;++round) {
      if(round>40 || spent()) { F.failed=true; break; }
      changed=false;
      for(auto *b:order) {
        St in=input(F,f,ctx,entry,b,depth);
        if(in.reached && F.entered.insert(b).second) changed=true;
        St out=through(b,ctx,std::move(in),depth,nullptr);
        auto &slot=F.out[b];
        if(!(out==slot)) { slot=std::move(out); changed=true; }
      }
    }
    if(F.failed) F.ret=lost(entry.b.size());
    else for(auto &b:*f) if(isa<ReturnInst>(b.getTerminator())) { auto it=F.out.find(&b); if(it!=F.out.end()) join(F.ret,it->second); }
    F.done=true;
    return &F;
  }
  // The state just before `target` in a function entered with `entry`.
  St before(const Function *f,const Ctx &ctx,const St &entry,const Instruction *target) {
    Flow *F=flow(f,ctx,entry,0);
    if(!F) return St{};
    return through(target->getParent(),ctx,input(*F,f,ctx,entry,target->getParent(),0),0,target);
  }

  // --- Lengths --------------------------------------------------------------
  struct Fact {
    bool ok=false;
    int64_t min=0; bool exact=false;      // must
    int64_t amin=0; bool aexact=false;    // if_initialized
    unsigned frame=0;                     // the chain frame that created (or first named) the object
    bool differs() const { return amin!=min || aexact!=exact; }
  };
  Fact scan(const std::vector<int16_t> &b,int64_t from,unsigned w) {
    Fact f;
    if(from<0 || uint64_t(from)>b.size()) return f;
    f.ok=true;
    bool counting=true;
    for(uint64_t at=uint64_t(from);at+w<=b.size();at+=w) {
      bool sure=false, maybe=false, zero=true, plain=true;
      for(unsigned j=0;j<w;++j) {
        int16_t x=b[at+j];
        if(x<0) { zero=false; continue; }
        if(x&256) plain=false;
        if(x&255) { zero=false; if(x&256) maybe=true; else sure=true; }
      }
      if(counting) {
        if(sure) ++f.min;
        else { counting=false; f.exact=zero && plain; }
      }
      if(sure || maybe) { ++f.amin; continue; }
      f.aexact=zero;
      break;
    }
    return f;
  }
  std::map<std::tuple<const Value*,unsigned,const Instruction*,unsigned>,Fact> known;
  std::set<std::tuple<const Value*,unsigned,const Instruction*,unsigned>> pending;
  // The string of `w`-byte elements at p when `at` is about to run in `chain`.
  Fact length(const Value *p,unsigned w,const Instruction *at,const Chain &chain) {
    Charge charge(*this);
    auto key=std::make_tuple(p,w,at,id(chain));
    auto hit=known.find(key);
    if(hit!=known.end()) return hit->second;
    if(spent()) return {};
    if(nesting>3 || !pending.insert(key).second) { ++reentered; return {}; }
    if(!nesting && held>(uint64_t(96)<<20)) { flows.clear(); held=0; }
    Scope *saved=cur; ++nesting;
    unsigned before=reentered;
    Fact f=compute(p,w,at,chain);
    --nesting; cur=saved; pending.erase(key);
    // An answer weakened by a query that was already under way is not kept.
    if(reentered==before) known[key]=f;
    return f;
  }
  Fact compute(const Value *p,unsigned w,const Instruction *at,const Chain &chain) {
    Root r; Ctx named;
    if(!locate(p,Ctx{chain,0,0},r,&named) || !r.exact || r.fresh || r.off<0) return {};
    if(auto *g=dyn_cast<GlobalVariable>(r.obj)) {
      auto &bytes=image(g);
      if(bytes.empty()) return {};
      Fact f=scan(bytes,r.off,w);
      f.frame=named.chain==chain?std::min<unsigned>(named.depth,unsigned(chain.size())):unsigned(chain.size());
      return f;
    }
    auto *obj=dyn_cast<Instruction>(r.obj);
    if(!obj) return {};
    auto frame=[&](unsigned j) { return j?chain[j-1]->getFunction():at->getFunction(); };
    unsigned j=0, found=0;
    for(unsigned k=0;k<=chain.size();++k) if(frame(k)==obj->getFunction()) { j=k; ++found; }
    if(found!=1) return {};
    // One object per activation of that frame.
    auto *slot=dyn_cast<AllocaInst>(obj);
    if(!(slot && slot->isStaticAlloca()) && cyclic(obj->getParent())) return {};
    uint64_t size;
    ObjectSizeOpts opts; opts.NullIsUnknownSize=true;
    if(!getObjectSize(obj,size,dl,&objects.tli,opts) || !size || size>CAP || uint64_t(r.off)>size) return {};
    Scope &s=scope(obj);
    if(!s.ok || !(s.content || s.leaves)) return {};
    cur=&s; s.size=size;
    St st; st.reached=true; st.b.assign(size,int16_t(slot && slot->isStaticAlloca()?-2:-1));
    for(unsigned k=j;k>0;--k) {
      st=before(frame(k),Ctx{above(chain,k),0,0},st,chain[k-1]);
      cur=&s;
      if(!st.reached) return {};
    }
    st=before(frame(0),Ctx{chain,0,0},st,at);
    cur=&s;
    if(!st.reached) return {};
    Fact f=scan(st.b,r.off,w);
    f.frame=j;
    return f;
  }

  // --- Exact integers -------------------------------------------------------
  // A value fixed in this context by constants, the calling chain and exact
  // string lengths (modular arithmetic as the IR computes it). `fact`: a
  // length took part; `frame`: the outermost frame such a length depends on.
  struct Num { bool ok=false; APInt v; bool fact=false; unsigned frame=0; };
  Num eval(const Value *v,const Chain &chain,unsigned depth,bool assumed,unsigned budget=16) {
    Num r;
    if(auto *k=dyn_cast<ConstantInt>(v)) { r.ok=true; r.v=k->getValue(); return r; }
    if(!budget || !v->getType()->isIntegerTy() || v->getType()->getIntegerBitWidth()>64) return r;
    unsigned bits=v->getType()->getIntegerBitWidth();
    if(auto *a=dyn_cast<Argument>(v)) {
      if(depth>=chain.size() || a->getParent()!=objects.target(chain[depth]) || a->hasByValAttr() || a->hasInAllocaAttr()) return r;
      return eval(chain[depth]->getArgOperand(a->getArgNo()),chain,depth+1,assumed,budget-1);
    }
    auto both=[&](const Instruction *i,Num &x,Num &y) {
      x=eval(i->getOperand(0),chain,depth,assumed,budget-1);
      if(!x.ok) return false;
      y=eval(i->getOperand(1),chain,depth,assumed,budget-1);
      if(!y.ok || x.v.getBitWidth()!=y.v.getBitWidth()) return false;
      r.fact=x.fact || y.fact; r.frame=std::max(x.frame,y.frame);
      return true;
    };
    if(auto *b=dyn_cast<BinaryOperator>(v)) {
      Num x,y;
      if(!both(b,x,y)) return r;
      switch(b->getOpcode()) {
        case Instruction::Add: r.v=x.v+y.v; break;
        case Instruction::Sub: r.v=x.v-y.v; break;
        case Instruction::Mul: r.v=x.v*y.v; break;
        case Instruction::Shl: if(y.v.uge(bits)) return r; r.v=x.v.shl(y.v); break;
        default: return r;
      }
      r.ok=true; return r;
    }
    if(auto *cmp=dyn_cast<ICmpInst>(v)) {
      Num x,y;
      if(!cmp->getOperand(0)->getType()->isIntegerTy() || !both(cmp,x,y)) return r;
      auto *k=dyn_cast<ConstantInt>(ConstantExpr::getICmp(cmp->getPredicate(),ConstantInt::get(m.getContext(),x.v),ConstantInt::get(m.getContext(),y.v)));
      if(!k) return r;
      r.v=k->getValue(); r.ok=true; return r;
    }
    if(auto *c=dyn_cast<CastInst>(v)) {
      if(!(isa<ZExtInst>(c) || isa<SExtInst>(c) || isa<TruncInst>(c))) return r;
      Num x=eval(c->getOperand(0),chain,depth,assumed,budget-1);
      if(!x.ok) return r;
      r=x;
      r.v=isa<ZExtInst>(c)?x.v.zext(bits):isa<SExtInst>(c)?x.v.sext(bits):x.v.trunc(bits);
      return r;
    }
    if(auto *c=dyn_cast<CallInst>(v)) if(unsigned w=length_call(*c,dl)) {
      Fact f=length(c->getArgOperand(0),w,c,above(chain,depth));
      if(!f.ok || !(assumed?f.aexact:f.exact)) return r;
      r.ok=true; r.v=APInt(bits,uint64_t(assumed?f.amin:f.min)); r.fact=true; r.frame=depth+f.frame;
      return r;
    }
    Charge charge(*this);
    if(auto *k=dyn_cast_or_null<ConstantInt>(objects.fold(v,Ctx{chain,depth,0},1000))) { r.ok=true; r.v=k->getValue(); }
    return r;
  }

  // --- Does the site run ----------------------------------------------------
  // A value that cannot depend on what memory holds: constants, parameters
  // (through the chain where it binds them), allocation results, a cell with
  // one reaching store of such a value, and comparisons, arithmetic, casts
  // and selects of those. A PHI is decided by earlier branches, any other
  // load or call by memory: they do not pass.
  bool plain(const Value *v,const Chain &chain,unsigned depth,unsigned &budget) {
    if(isa<Constant>(v)) return true;
    if(!budget) return false;
    --budget;
    if(auto *a=dyn_cast<Argument>(v)) {
      if(depth<chain.size() && a->getParent()==objects.target(chain[depth]))
        return plain(chain[depth]->getArgOperand(a->getArgNo()),chain,depth+1,budget);
      return true;
    }
    if(isa<AllocaInst>(v) || objects.heap(v)) return true;
    // A cell that holds one value whenever it is read stands for that value.
    if(auto *l=dyn_cast<LoadInst>(v)) {
      std::vector<Def> defs;
      objects.steps=2000;
      if(!objects.load_defs(l,Ctx{chain,depth,0},defs,1) || defs.size()!=1) return false;
      return plain(defs[0].value,defs[0].ctx.chain,defs[0].ctx.depth,budget);
    }
    if(!(isa<CmpInst>(v) || isa<BinaryOperator>(v) || isa<CastInst>(v) || isa<GetElementPtrInst>(v) || isa<SelectInst>(v))) return false;
    for(auto &op:cast<Instruction>(v)->operands()) if(!plain(op.get(),chain,depth,budget)) return false;
    return true;
  }
  // A call of code that is not walked and may not return, with nothing but
  // constants (no address of a mutable global) for arguments: an "outsider".
  // What it does can depend only on memory it reaches by itself. It passes
  // the gate when nothing read from memory can have been handed to such
  // memory before it runs (hands_on()).
  bool independent(const CallBase &cb) {
    if(!cb.getCalledFunction() || cb.isInlineAsm()) return false;
    for(auto &arg:cb.args()) {
      auto *c=dyn_cast<Constant>(arg.get());
      if(!c) return false;
      if(c->getType()->isPointerTy()) {
        auto *base=GetUnderlyingObject(c,dl);
        auto *g=dyn_cast<GlobalVariable>(base);
        if(!isa<ConstantPointerNull>(base) && !isa<Function>(base) && !(g && g->isConstant())) return false;
      }
    }
    return true;
  }
  // A stack object whose address no code outside the walked functions can
  // have (it is never stored, converted or passed to such code).
  bool unseen(const Value *p) {
    auto *slot=dyn_cast<AllocaInst>(GetUnderlyingObject(p,dl));
    if(!slot) return false;
    Scope &s=scope(slot);
    return s.ok && !s.open;
  }
  bool fixed(const Value *p) {
    auto *g=dyn_cast<GlobalVariable>(GetUnderlyingObject(p,dl));
    return g && g->isConstant();
  }
  // The instruction may put something that is not a constant where other
  // code can find it: a store, fill or copy of non-constant data into memory
  // that is not an unseen stack object, or a call that receives a value that
  // is not a constant (other than the length readers and the library string
  // writers, which only write their destination).
  bool hands_on(const Instruction &i) {
    if(auto *st=dyn_cast<StoreInst>(&i)) return !isa<Constant>(st->getValueOperand()) && !unseen(st->getPointerOperand());
    if(auto *mem=dyn_cast<MemIntrinsic>(&i)) {
      if(auto *fill=dyn_cast<MemSetInst>(mem)) return !isa<Constant>(fill->getValue()) && !unseen(mem->getRawDest());
      return !fixed(cast<MemTransferInst>(mem)->getRawSource()) && !unseen(mem->getRawDest());
    }
    auto *cb=dyn_cast<CallBase>(&i);
    if(!cb || isa<DbgInfoIntrinsic>(cb)) return false;
    if(length_call(*cb,dl)) return false;
    if(wide_fill(*cb,dl)) return !isa<Constant>(cb->getArgOperand(1)) && !unseen(cb->getArgOperand(0));
    if(string_api(*cb,dl)) return !fixed(cb->getArgOperand(1)) && !unseen(cb->getArgOperand(0));
    for(auto &arg:cb->args()) if(!isa<Constant>(arg.get())) return true;
    return false;
  }
  // The instruction may write memory that is not an unseen stack object,
  // whatever value it writes (a constant too): a store, fill or copy, an
  // atomic update, or a call that may write memory (a library string writer
  // or fill only through its destination). Markers that no code can observe
  // (debug info, lifetime, assume, invariant) write nothing.
  bool writes_out(const Instruction &i) {
    if(auto *st=dyn_cast<StoreInst>(&i)) return !unseen(st->getPointerOperand());
    if(auto *rmw=dyn_cast<AtomicRMWInst>(&i)) return !unseen(rmw->getPointerOperand());
    if(auto *x=dyn_cast<AtomicCmpXchgInst>(&i)) return !unseen(x->getPointerOperand());
    if(auto *mem=dyn_cast<MemIntrinsic>(&i)) return !unseen(mem->getRawDest());
    auto *cb=dyn_cast<CallBase>(&i);
    if(!cb || isa<DbgInfoIntrinsic>(cb)) return false;
    if(auto *ii=dyn_cast<IntrinsicInst>(cb)) switch(ii->getIntrinsicID()) {
      case Intrinsic::lifetime_start: case Intrinsic::lifetime_end: case Intrinsic::assume:
      case Intrinsic::invariant_start: case Intrinsic::invariant_end: case Intrinsic::expect:
        return false;
      default: break;
    }
    if(length_call(*cb,dl)) return false;
    if(wide_fill(*cb,dl) || string_api(*cb,dl)) return !unseen(cb->getArgOperand(0));
    return !cb->onlyReadsMemory();
  }
  // Some instruction that hands a value on can execute before `at` in its
  // function (in the context `chain` of that function). A value is handed on
  // by hands_on(), and also by a write of any value, a constant too, to
  // memory other code can find (writes_out()) whose execution hangs on a
  // branch that may depend on memory (its condition is not plain()):
  // `if(b[60]!=0) g_flag=1; ext0();` tells ext0() a byte of b through the
  // fact that the store ran. The test is structural (no folding): the write
  // can follow the branch and some way from the branch to `at` avoids it,
  // or the write precedes the branch in its block and the block lies on a
  // cycle. Calls of walked callees count as writes as a whole.
  std::map<std::pair<const Instruction*,unsigned>,bool> handed;
  bool handed_before(const Instruction *at,const Chain &chain) {
    auto key=std::make_pair(at,id(chain));
    auto it=handed.find(key);
    if(it!=handed.end()) return it->second;
    const BasicBlock *home=at->getParent();
    std::set<const BasicBlock*> before; std::vector<const BasicBlock*> todo(pred_begin(home),pred_end(home));
    while(!todo.empty()) {
      auto *b=todo.back(); todo.pop_back();
      if(before.insert(b).second) for(auto *q:predecessors(b)) todo.push_back(q);
    }
    bool cyclic=before.count(home)!=0;
    bool found=false;
    for(auto *b:before) for(auto &i:*b) if(hands_on(i)) { found=true;break; }
    // In a cycle the rest of the block precedes the next pass as well.
    if(!found && !cyclic) for(auto &i:*home) {
      if(&i==at) break;
      if(hands_on(i)) { found=true;break; }
    }
    if(!found) found=written_after_branch(at,chain,before,cyclic);
    return handed[key]=found;
  }
  bool written_after_branch(const Instruction *at,const Chain &chain,const std::set<const BasicBlock*> &before,bool cyclic) {
    const BasicBlock *home=at->getParent();
    // Blocks holding a write that can run before `at`.
    std::set<const BasicBlock*> writers;
    for(auto *b:before) for(auto &i:*b) if(writes_out(i)) { writers.insert(b); break; }
    if(writers.empty()) return false;
    // Branches before `at` whose condition is not plain().
    std::vector<const BasicBlock*> branches;
    for(auto *b:before) {
      auto *term=b->getTerminator();
      const Value *cond=nullptr;
      if(auto *br=dyn_cast<BranchInst>(term)) cond=br->isConditional()?br->getCondition():nullptr;
      else if(auto *sw=dyn_cast<SwitchInst>(term)) cond=sw->getCondition();
      else if(isa<IndirectBrInst>(term) || isa<CatchSwitchInst>(term)) return true;   // not modelled
      // An invoke is a call (counted among the writes); its unwind edge
      // leaves the way to `at` that unavoidable() follows.
      if(!cond) continue;
      unsigned budget=64;
      if(!plain(cond,chain,0,budget)) branches.push_back(b);
    }
    if(branches.empty()) return false;
    // Blocks of the region reachable from `from`'s successors without entering `avoid`.
    auto ahead=[&](const BasicBlock *from,const BasicBlock *avoid) {
      std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo(succ_begin(from),succ_end(from));
      while(!todo.empty()) {
        auto *b=todo.back(); todo.pop_back();
        if(b==avoid || !(before.count(b) || b==home) || !seen.insert(b).second) continue;
        if(b!=home || cyclic) for(auto *s:successors(b)) todo.push_back(s);
      }
      return seen;
    };
    unsigned checks=0;
    for(auto *b:branches) {
      auto reach=ahead(b,nullptr);
      for(auto *w:writers) {
        if(w==b) { if(reach.count(b)) return true; continue; }   // the write runs again after the choice
        if(!reach.count(w)) continue;
        if(++checks>256) return true;
        if(ahead(b,w).count(home)) return true;
      }
    }
    return false;
  }
  // A body that runs to its return whatever memory holds: every block ends in
  // ret/br/switch, every call returns (Returning::returns, or a callee that
  // settles), every loop is bounded. Returning::total with the bodies
  // Objects::walkable accepts, also behind an alias.
  std::map<const Function*,bool> settled;
  bool settles(const Function *f,unsigned depth=0) {
    if(rets.total.count(f)) return true;
    auto it=settled.find(f);
    if(it!=settled.end()) return it->second;
    settled[f]=false;
    if(depth>4 || !objects.walkable(f) || f->size()>256) return false;
    for(auto &b:*f) {
      auto *term=b.getTerminator();
      if(!isa<ReturnInst>(term) && !isa<BranchInst>(term) && !isa<SwitchInst>(term)) return false;
      for(auto &i:b) if(auto *cb=dyn_cast<CallBase>(&i)) {
        auto *ci=dyn_cast<CallInst>(cb);
        if(!ci || rets.stops(*ci)) return false;
        if(rets.returns(*ci)) continue;
        const Function *callee=objects.target(cb);
        if(!callee || callee->isDeclaration() || cb->hasOperandBundles() || !settles(callee,depth+1)) return false;
      }
    }
    if(!rets.bounded(*f)) return false;
    return settled[f]=true;
  }
  // 1: every instruction before `stop` (the whole block when null) hands
  // control on; 2: the block ends in a call that never returns; 0: a call may
  // leave for a reason the contents of memory could decide. A call hands
  // control on when it certainly returns (Returning::returns, settles()),
  // when its callee's own returns are reached in the sense of reaches() (it
  // exits only on plain conditions: an allocation-failure check inside a
  // helper), or when it is an outsider (independent(); listed in `outsiders`
  // for the caller to check, refused where no list is taken).
  std::map<std::pair<const CallBase*,unsigned>,bool> returning;
  int runs(const BasicBlock *b,const Instruction *stop,const Ctx &ctx,unsigned depth,std::vector<const CallBase*> *outsiders) {
    for(auto &i:*b) {
      if(&i==stop) break;
      auto *cb=dyn_cast<CallBase>(&i);
      if(!cb) continue;
      if(auto *ci=dyn_cast<CallInst>(cb)) {
        if(rets.stops(*ci)) return 2;
        if(rets.returns(*ci)) continue;
        if(objects.cannot_return(ci,ctx)) return 2;
      }
      const Function *callee=objects.target(cb);
      if(callee && !callee->isDeclaration() && !cb->hasOperandBundles()) {
        if(settles(callee)) continue;
        if(depth<3 && objects.walkable(callee) && ctx.chain.size()<=12 && !objects.on_stack(callee,ctx,cb->getFunction())) {
          auto key=std::make_pair(cb,id(ctx.chain));
          auto it=returning.find(key);
          if(it==returning.end()) {
            Chain in{cb};
            in.insert(in.end(),ctx.chain.begin()+std::min<size_t>(ctx.depth,ctx.chain.size()),ctx.chain.end());
            std::vector<const Instruction*> ends;
            for(auto &block:*callee) if(isa<ReturnInst>(block.getTerminator())) ends.push_back(block.getTerminator());
            unsigned before=reentered;
            bool plainly=!ends.empty() && reaches(ends,callee,in,depth+1,nullptr);
            if(reentered!=before) { if(plainly) continue; return 0; }
            it=returning.emplace(key,plainly).first;
          }
          if(it->second) continue;
        }
      }
      if(!outsiders || !independent(*cb)) return 0;
      outsiders->push_back(cb);
    }
    return 1;
  }
  struct Gate { bool ok=false; std::vector<const CallBase*> outsiders; };
  std::map<std::pair<const Instruction*,unsigned>,Gate> gates;
  // In this context `at` can run, and whether an execution of its function
  // gets there is decided only by things that cannot depend on memory
  // contents: every branch with one arm that leads to `at` and one that does
  // not has a plain() condition, and every call on the way hands control on
  // (runs()). `outsiders`: the calls on the way that passed as outsiders.
  Gate unavoidable(const Instruction *at,const Chain &chain) {
    auto key=std::make_pair(at,id(chain));
    auto it=gates.find(key);
    if(it!=gates.end()) return it->second;
    unsigned before=reentered;
    Gate gate;
    gate.ok=reaches({at},at->getFunction(),chain,0,&gate.outsiders);
    if(reentered==before) gates[key]=gate;
    return gate;
  }
  // The same for a set of goals in `f` (one site, or every return of a callee).
  bool reaches(const std::vector<const Instruction*> &goals,const Function *f,const Chain &chain,unsigned depth,
               std::vector<const CallBase*> *outsiders) {
    Charge charge(*this);
    Ctx ctx{chain,0,0};
    std::map<const BasicBlock*,const Instruction*> goal;
    for(auto *g:goals) goal.emplace(g->getParent(),g);
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{&f->getEntryBlock()};
    std::map<const BasicBlock*,std::vector<const BasicBlock*>> next;
    std::set<const BasicBlock*> doubtful, leads;
    std::map<const BasicBlock*,std::vector<const CallBase*>> met;
    while(!todo.empty()) {
      auto *b=todo.back(); todo.pop_back();
      if(!seen.insert(b).second) continue;
      if(seen.size()>4096 || spent()) return false;
      auto at=goal.find(b);
      int run=runs(b,at==goal.end()?nullptr:at->second,ctx,depth,outsiders?&met[b]:nullptr);
      if(at!=goal.end() && run!=2) {
        if(!run) return false;
        leads.insert(b);
        continue;
      }
      if(!run) doubtful.insert(b);
      auto &out=next[b];
      if(run==2) continue;
      auto *term=b->getTerminator();
      if(auto *only=taken(b,ctx)) out.push_back(only);
      else if(auto *inv=dyn_cast<InvokeInst>(term)) out.push_back(inv->getNormalDest());
      else if(isa<BranchInst>(term) || isa<SwitchInst>(term)) for(auto *s:successors(b)) out.push_back(s);
      for(auto *s:out) todo.push_back(s);
    }
    if(leads.empty()) return false;
    for(bool changed=true;changed;) {
      changed=false;
      for(auto &e:next) if(!leads.count(e.first))
        for(auto *s:e.second) if(leads.count(s)) { leads.insert(e.first); changed=true; break; }
    }
    // Blocks holding an outsider (met[b] non-empty; a goal block when one
    // runs before the goal in it).
    std::set<const BasicBlock*> outs;
    for(auto &e:met) if(!e.second.empty() && leads.count(e.first)) outs.insert(e.first);
    // A goal can be reached from `from` along leading blocks without entering `avoid`.
    auto around=[&](const BasicBlock *from,const BasicBlock *avoid) {
      std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{from};
      while(!todo.empty()) {
        auto *b=todo.back(); todo.pop_back();
        if(b==avoid || !leads.count(b) || !seen.insert(b).second) continue;
        if(goal.count(b)) return true;
        auto it=next.find(b);
        if(it!=next.end()) for(auto *s:it->second) todo.push_back(s);
      }
      return false;
    };
    unsigned checks=0;
    // A branch decided by a string length that leads on to an outsider: the
    // site runs only if the outsider returns, and the outsider was reached
    // because of the length (`if(strlen(s)>=n) error(1,0,"...");`).
    if(!outs.empty()) for(auto &e:next) {
      if(!leads.count(e.first) || !length_decided(e.first,ctx)) continue;
      std::set<const BasicBlock*> ahead; std::vector<const BasicBlock*> todo(e.second.begin(),e.second.end());
      while(!todo.empty()) {
        auto *b=todo.back(); todo.pop_back();
        if(!leads.count(b) || !ahead.insert(b).second) continue;
        if(outs.count(b)) return false;
        auto it=next.find(b);
        if(it!=next.end()) for(auto *s:it->second) todo.push_back(s);
      }
    }
    for(auto &e:next) {
      if(!leads.count(e.first)) continue;
      if(doubtful.count(e.first)) return false;
      bool all=true;
      for(auto *s:e.second) if(!leads.count(s)) { all=false;break; }
      // Every arm leads to a goal, if every outsider returns. Whether an
      // outsider returns cannot hang on memory, but whether it is reached
      // can: with `if(strlen(s)>=n) error(1,0,"...");` in front of the site
      // and an error() that exits, the site runs only for short strings. So
      // the arms must also meet the same outsiders: each outsider reachable
      // from the branch lies on every way from it to a goal.
      if(all && e.second.size()>1 && !outs.empty()) {
        std::set<const BasicBlock*> ahead; std::vector<const BasicBlock*> todo(e.second.begin(),e.second.end());
        while(!todo.empty()) {
          auto *b=todo.back(); todo.pop_back();
          if(!leads.count(b) || !ahead.insert(b).second) continue;
          auto it=next.find(b);
          if(it!=next.end()) for(auto *s:it->second) todo.push_back(s);
        }
        for(auto *o:outs) {
          if(o==e.first || !ahead.count(o)) continue;
          if(++checks>256 || around(e.first,o)) { all=false;break; }
        }
      }
      if(all) continue;
      // One arm never reaches a goal: the choice must not hang on memory.
      auto *term=e.first->getTerminator();
      const Value *cond=nullptr;
      if(auto *br=dyn_cast<BranchInst>(term)) cond=br->isConditional()?br->getCondition():nullptr;
      else if(auto *sw=dyn_cast<SwitchInst>(term)) cond=sw->getCondition();
      unsigned budget=64;
      if(!cond || !plain(cond,chain,0,budget)) return false;
    }
    if(outsiders) for(auto &e:met) if(leads.count(e.first)) outsiders->insert(outsiders->end(),e.second.begin(),e.second.end());
    return true;
  }
  // With no caller assumed, conditions that exact string lengths fix leave no
  // path from the function entry to `at`: the site never runs (a length check
  // that always fails in front of it). Only functions that take a string
  // length are looked at; everything else is already folded for Live.
  std::map<const Function*,bool> measuring;
  bool dead(const Instruction *at) {
    const Function *f=at->getFunction();
    auto it=measuring.find(f);
    if(it==measuring.end()) {
      bool any=false;
      for(auto &b:*f) for(auto &i:b) if(auto *cb=dyn_cast<CallBase>(&i)) if(length_call(*cb,dl)) any=true;
      it=measuring.emplace(f,any).first;
    }
    if(!it->second || spent()) return false;
    Charge charge(*this);
    Ctx ctx;
    std::set<const BasicBlock*> seen; std::vector<const BasicBlock*> todo{&f->getEntryBlock()};
    while(!todo.empty()) {
      auto *b=todo.back(); todo.pop_back();
      if(!seen.insert(b).second) continue;
      if(seen.size()>4096 || spent()) return false;
      bool cut=false;
      for(auto &i:*b) {
        if(&i==at) return false;
        if(auto *ci=dyn_cast<CallInst>(&i)) if(rets.stops(*ci)) { cut=true;break; }
      }
      if(cut) continue;
      if(auto *only=taken(b,ctx)) todo.push_back(only);
      else for(auto *s:successors(b)) todo.push_back(s);
    }
    return true;
  }
  // The gate for a claim built on string facts whose objects live in frames
  // 0..frames of the chain: the site, and each call down to it, is reached.
  // Frames further out ran before the objects existed.
  bool executes(const Instruction *at,const Chain &chain,unsigned frames) {
    frames=std::min<unsigned>(frames,unsigned(chain.size()));
    for(unsigned k=0;k<=frames;++k) {
      Gate gate=unavoidable(k?static_cast<const Instruction*>(chain[k-1]):at,above(chain,k));
      if(!gate.ok) return false;
      if(gate.outsiders.empty()) continue;
      // Nothing read from memory was handed on before an outsider ran: not in
      // its own function, and not in the frames above before they called down.
      for(auto *call:gate.outsiders) if(handed_before(call,above(chain,k))) return false;
      for(unsigned up=k+1;up<=frames;++up) if(handed_before(chain[up-1],above(chain,up))) return false;
    }
    return true;
  }
};
