#include "llvm/Analysis/PostDominators.h"
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/BasicAliasAnalysis.h"
#include "llvm/Analysis/LazyValueInfo.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/ADT/Triple.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/ConstantRange.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/ModuleSlotTracker.h"
#include "llvm/IR/Operator.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/raw_ostream.h"
#include <map>
#include "lifetime_origins.h"
using namespace llvm;
using namespace llvm::json;

static bool charPtr(Type *type, unsigned bits) {
  auto *p=dyn_cast<PointerType>(type);
  return p && !p->getAddressSpace() && p->getElementType()->isIntegerTy(bits);
}

// Only literal text, %% and bare narrow %s conversions. Reject the whole
// format on an unsupported directive rather than guessing variadic positions.
static Array writeStrings(CallBase &c, Function &f, const DataLayout &dl) {
  Array slots;
  bool bounded=f.getName()=="snprintf";
  unsigned fmt=bounded ? 2 : 1;
  if ((!bounded && f.getName()!="sprintf") || !f.isDeclaration() || !f.isVarArg() ||
      c.getCalledFunction()!=&f || c.getFunctionType()!=f.getFunctionType() ||
      f.getCallingConv()!=CallingConv::C || c.getCallingConv()!=CallingConv::C ||
      c.hasOperandBundles() || f.arg_size()!=fmt+1 || !f.getReturnType()->isIntegerTy(32) ||
      !charPtr(f.getArg(0)->getType(),8) || !charPtr(f.getArg(fmt)->getType(),8) ||
      (bounded && !f.getArg(1)->getType()->isIntegerTy(dl.getPointerSizeInBits()))) return {};
  auto *v=c.getArgOperand(fmt);
  APInt off(dl.getIndexTypeSizeInBits(v->getType()),0);
  auto *g=dyn_cast<GlobalVariable>(v->stripAndAccumulateConstantOffsets(dl,off,false));
  if (!g || !g->hasLocalLinkage() || !g->isConstant() || !g->hasDefinitiveInitializer() ||
      g->isExternallyInitialized() || off.isNegative() || off.getActiveBits()>32) return {};
  auto *data=dyn_cast<ConstantDataArray>(g->getInitializer());
  if (!data || !data->isString() || off.getZExtValue()>=data->getNumElements()) return {};
  StringRef text=data->getAsString().drop_front(off.getZExtValue());
  auto end=text.find('\0');
  if (end==StringRef::npos || end>4096) return {};
  unsigned arg=fmt+1;
  for (size_t i=0;i<end;++i) {
    if (text[i]!='%') continue;
    if (++i==end) return {};
    if (text[i]=='%') continue;
    if (text[i]!='s' || arg>=c.arg_size() || !charPtr(c.getArgOperand(arg)->getType(),8)) return {};
    slots.push_back(int64_t(arg++));
  }
  return slots;
}

// Internal integer objects with no use except direct, ordinary, same-type reads.
// Reject mutable objects in modules with assembly: symbol references may be textual.
static std::map<const llvm::Value*,std::string> readonlyIntegers(Module &m) {
  std::map<const llvm::Value*,std::string> result;
  bool assembly=!m.getModuleInlineAsm().empty();
  if (!assembly) for (auto &f:m) {
    for (auto &b:f) for (auto &i:b)
      if (auto *c=dyn_cast<CallBase>(&i)) if (c->isInlineAsm()) assembly=true;
    if (assembly) break;
  }
  for (auto &g:m.globals()) {
    if (!g.hasLocalLinkage() || !g.hasDefinitiveInitializer() || g.isExternallyInitialized() ||
        g.isThreadLocal() || g.getAddressSpace() || g.use_empty() || (assembly && !g.isConstant())) continue;
    auto *n=dyn_cast<ConstantInt>(g.getInitializer());
    if (!n || n->getBitWidth()>128) continue;
    bool safe=true;
    for (auto *use:g.users()) {
      auto *l=dyn_cast<LoadInst>(use);
      if (!l || !l->isSimple() || l->getPointerOperand()!=&g || l->getType()!=n->getType()) {
        safe=false; break;
      }
    }
    if (safe) result.emplace(&g,n->getValue().toString(10,n->getBitWidth()!=1));
  }
  return result;
}

// Windows x86/x64 va_list is a character pointer. Do not recognize host
// implicit declarations, user definitions, casts, or a transformed argument.
static bool crtLeaf(Function &f, const Triple &tr, const DataLayout &dl) {
  StringRef n=f.getName();
  if (!tr.isOSWindows() || !(tr.getArch()==Triple::x86 || tr.getArch()==Triple::x86_64) ||
      !f.isDeclaration() || f.isVarArg() || f.arg_size()!=4 ||
      f.getCallingConv()!=CallingConv::C || !f.getReturnType()->isIntegerTy(32)) return false;
  bool wide=n=="_vsnwprintf";
  if (!wide && n!="_vsnprintf" && n!="__mingw_vsnprintf") return false;
  auto *t=f.getFunctionType();
  return charPtr(t->getParamType(0),wide?16:8) && t->getParamType(2)==t->getParamType(0) &&
         t->getParamType(1)->isIntegerTy(dl.getPointerSizeInBits()) && charPtr(t->getParamType(3),8);
}

static bool crtEntry(Function &f,const Triple &tr,const DataLayout &dl) {
  if (crtLeaf(f,tr,dl)) return true;
  if (!tr.isOSWindows() || f.getName()!="vsnprintf" || f.size()!=1 ||
      f.getCallingConv()!=CallingConv::C || f.isVarArg() || f.arg_size()!=4) return false;
  CallInst *delegate=nullptr;
  for(auto &i:f.front()) {
    if(isa<DbgInfoIntrinsic>(i)) continue;
    if(auto *ret=dyn_cast<ReturnInst>(&i)) return delegate && ret->getReturnValue()==delegate;
    auto *call=dyn_cast<CallInst>(&i);
    if(!call || delegate || !call->getCalledFunction() ||
       !crtLeaf(*call->getCalledFunction(),tr,dl) || call->getFunctionType()!=f.getFunctionType() ||
       call->getCallingConv()!=CallingConv::C || call->hasOperandBundles() || call->arg_size()!=4) return false;
    for(unsigned j=0;j<4;j++) if(call->getArgOperand(j)!=f.getArg(j)) return false;
    delegate=call;
  }
  return false;
}

// Linux x86-64 GNU dirent layout. Use the module's actual DataLayout for the
// offset, and reject opaque, packed and other struct variants.
static int dirNameOffset(Function &f,const Triple &tr,const DataLayout &dl) {
  if (!tr.isOSLinux() || tr.getEnvironment()!=Triple::GNU || tr.getArch()!=Triple::x86_64 ||
      dl.getPointerSizeInBits()!=64 || !f.isDeclaration() || f.isVarArg() || f.arg_size()!=1 ||
      f.getCallingConv()!=CallingConv::C || (f.getName()!="readdir" && f.getName()!="readdir64")) return -1;
  auto named=[](Type *t)->StructType* {
    auto *p=dyn_cast<PointerType>(t);
    return p && !p->getAddressSpace()?dyn_cast<StructType>(p->getElementType()):nullptr;
  };
  auto *entry=named(f.getReturnType()), *stream=named(f.getArg(0)->getType());
  if (!stream || !stream->hasName() || stream->getName()!="struct.__dirstream" ||
      !entry || !entry->hasName() || (entry->getName()!="struct.dirent" && entry->getName()!="struct.dirent64") ||
      entry->isOpaque() || entry->isPacked() || entry->getNumElements()!=5) return -1;
  unsigned widths[]={64,64,16,8};
  for(unsigned i=0;i<4;i++) if(!entry->getElementType(i)->isIntegerTy(widths[i])) return -1;
  auto *buf=dyn_cast<ArrayType>(entry->getElementType(4));
  return buf && buf->getNumElements()==256 && buf->getElementType()->isIntegerTy(8)
         ? int(dl.getStructLayout(entry)->getElementOffset(4)) : -1;
}

// A pointer into immutable character storage, not a load or a pointer table.
static bool literalHead(const llvm::Value *v, const DataLayout &dl, bool wide, uint64_t &head) {
  if (!v->getType()->isPointerTy()) return false;
  APInt off(dl.getIndexTypeSizeInBits(v->getType()), 0);
  auto *g = dyn_cast<GlobalVariable>(v->stripAndAccumulateConstantOffsets(dl, off, false));
  if (!g || !g->hasLocalLinkage() || !g->isConstant() || !g->hasInitializer() ||
      off.isNegative() || off.getActiveBits() > 32) return false;
  auto *a = dyn_cast<ArrayType>(g->getValueType());
  if (!a) return false;
  auto *t = dyn_cast<IntegerType>(a->getElementType());
  if (!t || (wide ? (t->getBitWidth()!=16 && t->getBitWidth()!=32) : t->getBitWidth()!=8)) return false;
  unsigned width=t->getBitWidth()/8;
  unsigned byte=off.getZExtValue();
  if (byte%width || byte/width>=a->getNumElements()) return false;
  auto *elem=dyn_cast_or_null<ConstantInt>(g->getInitializer()->getAggregateElement(byte/width));
  if (!elem) return false;
  head=elem->getZExtValue();
  return true;
}

// A local reaching zero write, not a conclusion from the pointer's value.
// Stop at joins or an intervening write that LLVM cannot rule out.
static bool wideEmpty(CallBase &c, Function &target, const DataLayout &dl,
                      AAResults &aa) {
  StringRef name=target.getName();
  bool len=name=="wcslen", bounded=name=="wcsncat";
  if (!target.isDeclaration() || target.isVarArg() ||
      !(len || bounded || name=="wcscat") || c.getFunctionType()!=target.getFunctionType() ||
      c.arg_size()!=(len?1u:bounded?3u:2u)) return false;
  auto *ptr=c.getArgOperand(0);
  auto *pt=dyn_cast<PointerType>(ptr->getType());
  if (!pt || pt->getAddressSpace()!=0) return false;
  auto *unit=dyn_cast<IntegerType>(pt->getElementType());
  if (!unit || (unit->getBitWidth()!=16 && unit->getBitWidth()!=32)) return false;
  if (len ? !c.getType()->isIntegerTy(dl.getPointerSizeInBits()) :
      (c.getType()!=pt || c.getArgOperand(1)->getType()!=pt ||
       (bounded && !c.getArgOperand(2)->getType()->isIntegerTy(dl.getPointerSizeInBits())))) return false;
  unsigned bytes=unit->getBitWidth()/8;
  APInt offset(dl.getIndexTypeSizeInBits(pt),0);
  auto *base=ptr->stripAndAccumulateConstantOffsets(dl,offset,false);
  if (!isa<AllocaInst>(base)) return false;
  MemoryLocation head(ptr,LocationSize::precise(bytes));
  Instruction *pos=&c;
  SmallPtrSet<const BasicBlock*,8> visited;
  visited.insert(pos->getParent());
  for(unsigned limit=0;limit<96;++limit) {
    if (auto *prev=pos->getPrevNode()) pos=prev;
    else {
      auto *pred=pos->getParent()->getSinglePredecessor();
      if (!pred || !visited.insert(pred).second) return false;
      pos=pred->getTerminator();
    }
    if (pos==base) return false;
    if (auto *s=dyn_cast<StoreInst>(pos)) {
      if (auto *v=dyn_cast<ConstantInt>(s->getValueOperand()))
        if (s->isSimple() && v->isZero() && v->getType()==unit &&
            aa.alias(head,MemoryLocation::get(s))==MustAlias) return true;
    } else if(auto *s=dyn_cast<MemSetInst>(pos)) {
      auto *val=dyn_cast<ConstantInt>(s->getValue()), *n=dyn_cast<ConstantInt>(s->getLength());
      if(!s->isVolatile() && val && val->isZero() && n && n->getLimitedValue()>=bytes &&
         aa.alias(head,MemoryLocation(s->getDest(),LocationSize::precise(bytes)))==MustAlias) return true;
    }
    if(auto *intr=dyn_cast<IntrinsicInst>(pos))
      if(intr->getIntrinsicID()==Intrinsic::lifetime_start || intr->getIntrinsicID()==Intrinsic::lifetime_end)
        return false;
    if(pos->mayWriteToMemory() && isModSet(aa.getModRefInfo(pos,head))) return false;
  }
  return false;
}

int main(int argc, char **argv) {
  bool fields=argc==3 && StringRef(argv[2])=="--write-string-sites";
  if (argc!=2 && !fields) return 2;
  LLVMContext ctx;
  SMDiagnostic err;
  auto m = parseIRFile(argv[1], err, ctx);
  if (!m) { err.print(argv[0], errs()); return 2; }
  if (fields) {
    Array sites;
    for (auto &f:*m) for (auto &b:f) for (auto &i:b) {
      auto *c=dyn_cast<CallBase>(&i);
      if (!c || !c->getCalledFunction() || !c->getDebugLoc()) continue;
      auto args=writeStrings(*c,*c->getCalledFunction(),m->getDataLayout());
      if (args.empty()) continue;
      auto at=c->getDebugLoc();
      sites.push_back(Object{{"file",at->getFilename()},{"directory",at->getDirectory()},
                             {"line",int64_t(at.getLine())},{"slots",std::move(args)}});
    }
    outs()<<llvm::json::Value(std::move(sites))<<"\n";
    return 0;
  }
  Object functions;
  auto readonly=readonlyIntegers(*m);
  Triple triple(m->getTargetTriple());
  SmallPtrSet<const Function*,8> crt, dir;
  for(auto &f:*m) {
    if(crtEntry(f,triple,m->getDataLayout())) crt.insert(&f);
    if(dirNameOffset(f,triple,m->getDataLayout())>=0) dir.insert(&f);
  }
  TargetLibraryInfoImpl tliImpl(Triple(m->getTargetTriple()));
  ModuleSlotTracker slots(m.get());
  auto ref = [&](const llvm::Value *v) {
    std::string s;
    raw_string_ostream os(s);
    v->printAsOperand(os, false, slots);
    return std::string(os.str());
  };
  for (auto &f : *m) {
    TargetLibraryInfo tli(tliImpl,&f);
    AssumptionCache ac(f);
    LazyValueInfo ranges(&ac,&m->getDataLayout(),&tli,nullptr);
    BasicAAResult basic(m->getDataLayout(),f,tli,ac);
    AAResults aa(tli); aa.addAAResult(basic);
    slots.incorporateFunction(f);
    Array args, blocks;
    for (auto &a : f.args()) args.push_back(ref(&a));
    std::map<BasicBlock*, Array> controllers;
    if (!f.isDeclaration()) {
      PostDominatorTree pd(f);
      for (auto &b : f) {
        auto *orig = pd.getNode(&b);
        if (!orig || b.getTerminator()->getNumSuccessors() < 2) continue;
        for (auto *s : successors(&b))
          for (auto *n = pd.getNode(s); n && n != orig->getIDom(); n = n->getIDom())
            if (n->getBlock()) controllers[n->getBlock()].push_back(ref(&b));
      }
    }
    for (auto &b : f) {
      Array ins, succ, pred;
      for (auto *s : successors(&b)) succ.push_back(ref(s));
      for (auto *p : predecessors(&b)) pred.push_back(ref(p));
      for (auto &i : b) {
        Array operands;
        Object o;
        o["op"] = i.getOpcodeName();
        o["pointer"] = i.getType()->isPointerTy();
        if (i.getType()->isDoubleTy() && i.getNumOperands() && i.getOperand(0)->getType()->isDoubleTy())
          o["double_to_double"] = true;
        if (auto *t=dyn_cast<IntegerType>(i.getType())) o["result_bits"]=int64_t(t->getBitWidth());
        if (i.getNumOperands())
          if (auto *t=dyn_cast<IntegerType>(i.getOperand(0)->getType())) o["operand_bits"]=int64_t(t->getBitWidth());
        if (auto *bin=dyn_cast<OverflowingBinaryOperator>(&i)) {
          if (bin->hasNoSignedWrap()) o["nsw"]=true;
          if (bin->hasNoUnsignedWrap()) o["nuw"]=true;
        }
        if (!i.getType()->isVoidTy()) o["result"] = ref(&i);
        const llvm::Value *access=nullptr;
        if (auto l=dyn_cast<LoadInst>(&i)) {
          access=l->getPointerOperand();
          auto it=readonly.find(access);
          if (it!=readonly.end()) o["local_integer_initializer"]=it->second;
        }
        if (auto s=dyn_cast<StoreInst>(&i)) access=s->getPointerOperand();
        if(access) {
          int arg=leesa::formalOrigin(access);
          if(arg>=0) o["access_formal"]=int64_t(arg);
        }
        if (auto l = i.getDebugLoc()) {
          o["file"] = l->getFilename(); o["directory"] = l->getDirectory();
          o["line"] = l.getLine(); o["column"] = l.getCol();
        }
        if (auto *c = dyn_cast<CallBase>(&i)) {
          auto *target = c->getCalledOperand()->stripPointerCasts();
          o["callee_operand"] = ref(target);
          if (auto *direct = dyn_cast<Function>(target)) {
            StringRef name=direct->getName();
            o["callee"] = name;
            if (name=="sprintf" || name=="snprintf") {
              auto fields=writeStrings(*c,*direct,m->getDataLayout());
              if (!fields.empty()) o["write_string_slots"]=std::move(fields);
            }
            if (!direct->isDeclaration() && direct->isDSOLocal() && !direct->isInterposable() &&
                !direct->isVarArg() && leesa::plainCall(*c,*direct)) o["local_body_call"]=true;
            if (leesa::stringOutput(*c,*direct,triple)) {
              o["string_contract_arg"]=int64_t(1);
              int arg=leesa::formalOrigin(c->getArgOperand(1));
              if(arg>=0) o["access_formal"]=int64_t(arg);
            }
            if (c->getCalledFunction()==direct && c->getFunctionType()==direct->getFunctionType() &&
                c->getCallingConv()==CallingConv::C) {
              if(crt.count(direct)) o["crt_format_call"]=true;
              if(dir.count(direct)) o["dirent_call"]=true;
            }
            int pos=(name=="strlen" || name=="wcslen") ? 0 :
                    (name=="strcpy" || name=="wcscpy" || name=="strcat" || name=="wcscat" ||
                     name=="strncat" || name=="wcsncat") ? 1 : -1;
            uint64_t first;
            if (direct->isDeclaration() && pos>=0 && unsigned(pos)<c->arg_size() &&
                literalHead(c->getArgOperand(pos),m->getDataLayout(),name.startswith("wcs"),first))
              o["literal_head"]=int64_t(first);
            if ((name=="wcslen" || name=="wcscat" || name=="wcsncat") &&
                wideEmpty(*c,*direct,m->getDataLayout(),aa)) o["local_wide_zero"]=true;
          }
          Array ptrs;
          Array readonly;
          unsigned ai=0;
          for (auto &a : c->args()) {
            ptrs.push_back(a->getType()->isPointerTy());
            uint64_t head;
            if (literalHead(a.get(),m->getDataLayout(),false,head) ||
                literalHead(a.get(),m->getDataLayout(),true,head)) readonly.push_back(int64_t(ai));
            ++ai;
          }
          if(!readonly.empty()) o["immutable_char_heads"]=std::move(readonly);
          o["pointer_args"] = std::move(ptrs);
          for (auto &a : c->args()) operands.push_back(ref(a.get()));
        } else {
          for (auto &a : i.operands())
            if (!isa<BasicBlock>(a.get())) operands.push_back(ref(a.get()));
        }
        if (auto *p = dyn_cast<PHINode>(&i)) {
          Array incoming;
          for (unsigned j=0;j<p->getNumIncomingValues();++j)
            incoming.push_back(ref(p->getIncomingBlock(j)));
          o["from"] = std::move(incoming);
        }
        if (auto *sw=dyn_cast<SwitchInst>(&i)) {
          auto *v=sw->getCondition();
          if (v->getType()->getIntegerBitWidth()<=128 && sw->getNumCases()<=4096) {
            auto range=ranges.getConstantRange(v,&b,sw);
            Array allowed;
            for (auto c:sw->cases()) if (range.contains(c.getCaseValue()->getValue()))
              allowed.push_back(int64_t(c.getSuccessorIndex()));
            // Case values are distinct even when several lead to the same block.
            if (range.isSizeLargerThan(allowed.size())) allowed.push_back(0);
            if (!allowed.empty() && allowed.size()<sw->getNumSuccessors())
              o["switch_possible"]=std::move(allowed);
          }
        }
        if (auto *c = dyn_cast<ICmpInst>(&i)) {
          o["predicate"] = c->getPredicateName(c->getPredicate());
          if (auto *t=dyn_cast<IntegerType>(c->getOperand(0)->getType()))
            o["icmp_bits"]=int64_t(t->getBitWidth());
        }
        if (auto *g = dyn_cast<GetElementPtrInst>(&i)) {
          APInt off(m->getDataLayout().getIndexTypeSizeInBits(g->getType()),0);
          if (g->accumulateConstantOffset(m->getDataLayout(),off) && off.getBitWidth()<=64)
            o["offset"] = off.getSExtValue();
        }
        std::string ir; raw_string_ostream out(ir); i.print(out,slots); o["ir"]=out.str();
        o["operands"] = std::move(operands);
        ins.push_back(std::move(o));
      }
      blocks.push_back(Object{{"id",ref(&b)},{"successors",std::move(succ)},{"predecessors",std::move(pred)},
                              {"controllers",std::move(controllers[&b])},{"instructions",std::move(ins)}});
    }
    Object fn{{"args",std::move(args)},{"variadic",f.isVarArg()},{"blocks",std::move(blocks)}};
    if(crt.count(&f)) fn["crt_format_index"]=2;
    if(dir.count(&f)) fn["dirent_name_offset"]=dirNameOffset(f,triple,m->getDataLayout());
    functions[f.getName()]=std::move(fn);
  }
  outs() << json::Value(std::move(functions)) << "\n";
}
