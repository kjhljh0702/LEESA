// Byte extents in a single, correlated direct-call context in LLVM 10 IR.
#include "llvm/Analysis/MemoryBuiltins.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
#include <map>
#include <set>
using namespace llvm;
using Chain=std::vector<const CallInst*>;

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
  json::Object pointer(const Value *p,const Chain &chain) {
    uint64_t off=0;
    for(unsigned depth=0;;++depth) {
      unsigned bits=dl.getIndexTypeSizeInBits(p->getType());
      if(!bits || bits>64) return {};
      APInt step(bits,0);
      p=p->stripAndAccumulateConstantOffsets(dl,step,false);
      if(step.isNegative() || step.getZExtValue()>INT64_MAX-off) return {};
      off+=step.getZExtValue();
      if(auto *a=dyn_cast<Argument>(p)) {
        if(depth>=chain.size() || a->getParent()!=chain[depth]->getCalledFunction() ||
           a->hasByValAttr() || a->hasInAllocaAttr()) return {};
        p=chain[depth]->getArgOperand(a->getArgNo()); continue;
      }
      auto *g=dyn_cast<GlobalVariable>(p);
      auto *c=dyn_cast<CallInst>(p);
      if(!isa<AllocaInst>(p) && !(g && g->hasDefinitiveInitializer()) &&
         !(c && c->getCalledFunction() && c->getCalledFunction()->isDeclaration() &&
           !c->isNoBuiltin() && !c->getFunction()->hasFnAttribute("no-builtins") &&
           isAllocationFn(c,&tli))) return {};
      uint64_t size;
      ObjectSizeOpts opts; opts.NullIsUnknownSize=true;
      if(!getObjectSize(p,size,dl,&tli,opts) || size>INT64_MAX || off>size) return {};
      json::Object result{{"allocation_remaining",int64_t(size-off)}};
      StringRef bytes;
      if(g && g->isConstant() && getConstantStringInfo(g,bytes,0,false) && off<bytes.size()) {
        auto nul=bytes.drop_front(off).find('\0');
        if(nul!=StringRef::npos) result["literal_bytes"]=int64_t(nul);
      }
      return result;
    }
  }
  Optional<uint64_t> count(const Value *v,const Chain &chain) {
    for(auto *call:chain) {
      auto *a=dyn_cast<Argument>(v);
      if(!a || a->getParent()!=call->getCalledFunction()) break;
      v=call->getArgOperand(a->getArgNo());
    }
    auto *n=dyn_cast<ConstantInt>(v);
    if(!n || n->getValue().getActiveBits()>63) return None;
    return n->getZExtValue();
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
  return {};
}
static json::Object measure(const CallInst &c,const Chain &chain,Objects &objects,StringRef name) {
  json::Object row, pointers;
  for(unsigned i=0;i<c.arg_size();++i) if(c.getArgOperand(i)->getType()->isPointerTy()) {
    auto fact=objects.pointer(c.getArgOperand(i),chain);
    if(!fact.empty()) pointers[std::to_string(i)]=std::move(fact);
  }
  if(name!="sprintf") if(auto n=objects.count(c.getArgOperand(2),chain)) row["count"]=int64_t(*n);
  json::Array calls; for(auto *q:chain) calls.push_back(pos(*q));
  row["pointers"]=std::move(pointers); row["callers"]=std::move(calls); return row;
}

// Least fixed point: every branch must lead to the site before an exit or
// an unproved cycle. This is conditional on intervening instructions returning.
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
int main(int argc,char **argv) {
  if(argc!=2) return 2;
  LLVMContext ctx; SMDiagnostic err; auto m=parseIRFile(argv[1],err,ctx);
  if(!m) {err.print(argv[0],errs());return 2;}
  TargetLibraryInfoImpl tli(Triple(m->getTargetTriple()));
  Objects objects{m->getDataLayout(),TargetLibraryInfo(tli)};
  std::map<const Function*,Chain> callers;
  std::set<const BasicBlock*> straight,reachable;
  for(auto &f:*m) if(!f.isDeclaration()) {
    const BasicBlock *b=&f.getEntryBlock();
    for(;b && straight.insert(b).second;) {
      auto *br=dyn_cast<BranchInst>(b->getTerminator());
      b=br && br->isUnconditional()?br->getSuccessor(0):nullptr;
    }
    std::vector<const BasicBlock*> todo{&f.getEntryBlock()};
    while(!todo.empty()) {
      auto *block=todo.back();todo.pop_back();
      if(!reachable.insert(block).second) continue;
      for(auto *s:successors(block)) todo.push_back(s);
      for(auto &i:*block) if(auto *q=dyn_cast<CallInst>(&i)) {
        auto *dest=q->getCalledFunction();
        if(dest && !dest->isDeclaration() && dest->hasExactDefinition() &&
           (dest->hasLocalLinkage() || dest->isDSOLocal()) && dest!=&f &&
           dest->getFunctionType()==q->getFunctionType() && !dest->isVarArg() &&
           dest->getCallingConv()==q->getCallingConv() && !q->hasOperandBundles() && !pos(i).empty())
          callers[dest].push_back(q);
      }
    }
  }
  json::Array sites;
  std::map<const BasicBlock*,bool> cache;
  auto eligible=[&](const BasicBlock *b) {
    if(straight.count(b)) return true;
    auto it=cache.find(b);
    if(it==cache.end()) it=cache.emplace(b,reconverges(*b)).first;
    return it->second;
  };
  for(auto &f:*m) for(auto &b:f) if(reachable.count(&b)) for(auto &i:b) {
    auto *c=dyn_cast<CallInst>(&i); StringRef name=c?api(*c):StringRef();
    if(name.empty() || pos(i).empty()) continue;
    json::Array facts;
    bool capped=false;
    facts.push_back(measure(*c,{},objects,name));
    if(eligible(&b)) for(auto *q:callers[&f]) {
      if(facts.size()>=65) {capped=true;break;}
      facts.push_back(measure(*c,{q},objects,name));
      if(eligible(q->getParent())) for(auto *z:callers[q->getFunction()]) {
        if(z->getFunction()==&f) continue;
        if(facts.size()>=65) {capped=true;break;}
        facts.push_back(measure(*c,{q,z},objects,name));
      }
    }
    sites.push_back(json::Object{{"where",pos(i)},{"api",name},{"contexts",std::move(facts)},{"capped",capped},
      {"direct_callers",int64_t(callers[&f].size())},{"unavoidable_block",eligible(&b)}});
  }
  outs()<<json::Value(std::move(sites))<<"\n";
}
