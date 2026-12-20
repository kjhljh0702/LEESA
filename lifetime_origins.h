// A local SSA address origin and a deliberately narrow standard-library contract.
#pragma once
#include "llvm/ADT/Triple.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"

namespace leesa {
inline int formalOrigin(const llvm::Value *v) {
  // No loads, phi merges, arbitrary arithmetic, or address-space changes.
  for(unsigned depth=0;depth<32;++depth) {
    if(auto *a=llvm::dyn_cast<llvm::Argument>(v))
      return a->getType()->isPointerTy()?int(a->getArgNo()):-1;
    if(auto *g=llvm::dyn_cast<llvm::GEPOperator>(v)) {
      if(!g->isInBounds() || !g->hasAllConstantIndices()) return -1;
      v=g->getPointerOperand();
    } else if(auto *c=llvm::dyn_cast<llvm::BitCastInst>(v)) v=c->getOperand(0);
    else return -1;
  }
  return -1;
}

inline bool plainCall(const llvm::CallBase &c,const llvm::Function &f) {
  return c.getCalledFunction()==&f && c.getFunctionType()==f.getFunctionType() &&
    c.getCallingConv()==f.getCallingConv() && !c.hasOperandBundles();
}

inline bool stringOutput(const llvm::CallBase &c,const llvm::Function &f,const llvm::Triple &tr) {
  using namespace llvm;
  bool wide=f.getName()=="wprintf";
  if(!wide && f.getName()!="printf") return false;
  if(!tr.isOSLinux() || tr.getArch()!=Triple::x86_64 || tr.getEnvironment()!=Triple::GNU ||
     !plainCall(c,f) || !f.isDeclaration() || !f.hasExternalLinkage() ||
     c.isNoBuiltin() || c.getFunction()->hasFnAttribute("no-builtins") ||
     c.getCallingConv()!=CallingConv::C || !f.isVarArg() || f.arg_size()!=1 ||
     c.arg_size()!=2 || !f.getReturnType()->isIntegerTy(32)) return false;
  auto p=dyn_cast<PointerType>(f.getFunctionType()->getParamType(0));
  if(!p || p->getAddressSpace() || !p->getElementType()->isIntegerTy(wide?32:8) ||
     c.getArgOperand(1)->getType()!=p) return false;
  auto &dl=f.getParent()->getDataLayout();
  APInt off(dl.getIndexTypeSizeInBits(p),0);
  auto g=dyn_cast<GlobalVariable>(c.getArgOperand(0)->stripAndAccumulateConstantOffsets(dl,off,false));
  if(!g || !g->hasLocalLinkage() || !g->isConstant() || !g->hasInitializer() || !off.isNullValue()) return false;
  auto a=dyn_cast<ArrayType>(g->getValueType());
  if(!a || a->getElementType()!=p->getElementType()) return false;
  StringRef fmt=wide?"%ls":"%s";
  if(a->getNumElements()!=fmt.size()+1 && a->getNumElements()!=fmt.size()+2) return false;
  for(unsigned i=0;i<a->getNumElements();++i) {
    auto x=dyn_cast_or_null<ConstantInt>(g->getInitializer()->getAggregateElement(i));
    unsigned expected=i<fmt.size()?fmt[i]:i+1==a->getNumElements()?0:'\n';
    if(!x || x->getZExtValue()!=expected) return false;
  }
  return true;
}
} // namespace leesa
