// Compile-only review of integer arithmetic widened on its way to a libc allocation.
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/LazyValueInfo.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/IR/ConstantRange.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
using namespace llvm;

static json::Array location(const Instruction &i) {
  auto d=i.getDebugLoc();
  if (!d || !d.getLine() || d->getFilename().empty()) return {};
  SmallString<256> p;
  if (!sys::path::is_absolute(d->getFilename())) p=d->getDirectory();
  sys::path::append(p,d->getFilename()); sys::path::remove_dots(p,true);
  return json::Array{p.str().str(),int64_t(d.getLine()),int64_t(d.getCol())};
}

static bool mayExceed(unsigned op, bool sign, ConstantRange a, ConstantRange b) {
  if (a.isEmptySet() || b.isEmptySet()) return false;
  using R=ConstantRange::OverflowResult;
  if (op==Instruction::Add)
    return (sign ? a.signedAddMayOverflow(b) : a.unsignedAddMayOverflow(b))!=R::NeverOverflows;
  if (op==Instruction::Sub)
    return (sign ? a.signedSubMayOverflow(b) : a.unsignedSubMayOverflow(b))!=R::NeverOverflows;
  if (op!=Instruction::Mul) return false;
  if (!sign) return a.unsignedMulMayOverflow(b)!=R::NeverOverflows;
  // On an interval, the extreme products occur at its four corners.
  unsigned w=a.getBitWidth();
  for (auto x : {a.getSignedMin(),a.getSignedMax()})
    for (auto y : {b.getSignedMin(),b.getSignedMax()})
      if (!(x.sext(2*w)*y.sext(2*w)).isSignedIntN(w)) return true;
  return false;
}

static void inspectSize(CallBase &c, unsigned index, LazyValueInfo &ranges, json::Array &out) {
  Value *v=c.getArgOperand(index);
  // Follow only size_t additions/scales by a positive constant. An intervening
  // mask, clamp, division, PHI or unknown result does not qualify.
  for (unsigned depth=0;depth<4;++depth) {
    auto *b=dyn_cast<BinaryOperator>(v);
    if (!b || (b->getOpcode()!=Instruction::Add && b->getOpcode()!=Instruction::Mul)) break;
    unsigned slot=isa<ConstantInt>(b->getOperand(1)) ? 1 : 0;
    auto *k=dyn_cast<ConstantInt>(b->getOperand(slot));
    if (!k || !k->getValue().isStrictlyPositive()) break;
    v=b->getOperand(1-slot);
  }
  auto *ext=dyn_cast<CastInst>(v);
  if (!ext || (!isa<SExtInst>(ext) && !isa<ZExtInst>(ext))) return;
  auto *op=dyn_cast<BinaryOperator>(ext->getOperand(0));
  if (!op || !op->getType()->isIntegerTy() ||
      (op->getOpcode()!=Instruction::Add && op->getOpcode()!=Instruction::Mul &&
       op->getOpcode()!=Instruction::Sub)) return;
  if (op->getOpcode()==Instruction::Sub && op->getOperand(0)==op->getOperand(1)) return;
  bool sign=isa<SExtInst>(ext);
  // Interpreting according to the extension is deliberately not source-level
  // type recovery. Abstain if the emitter marks the opposite arithmetic only.
  if ((sign && op->hasNoUnsignedWrap() && !op->hasNoSignedWrap()) ||
      (!sign && op->hasNoSignedWrap() && !op->hasNoUnsignedWrap())) return;
  auto sink=location(c), arith=location(*op);
  if (sink.empty() || arith.empty()) return;
  bool risk=mayExceed(op->getOpcode(),sign,
      ranges.getConstantRange(op->getOperand(0),c.getParent(),&c),
      ranges.getConstantRange(op->getOperand(1),c.getParent(),&c));
  out.push_back(json::Object{{"sink",std::move(sink)},{"arithmetic",std::move(arith)},
    {"allocator",c.getCalledFunction()->getName().str()},{"argument",int64_t(index)},
    {"operator",op->getOpcodeName()},{"signed_extension",sign},
    {"width",int64_t(op->getType()->getIntegerBitWidth())},
    {"size_width",int64_t(ext->getType()->getIntegerBitWidth())},
    {"range_may_exceed",risk}});
}

int main(int argc,char **argv) {
  if (argc!=2) return 2;
  LLVMContext ctx; SMDiagnostic err; auto m=parseIRFile(argv[1],err,ctx);
  if (!m) { err.print(argv[0],errs()); return 2; }
  auto &dl=m->getDataLayout();
  TargetLibraryInfoImpl impl(Triple(m->getTargetTriple())); TargetLibraryInfo tli(impl);
  json::Array out;
  for (auto &f:*m) if (!f.isDeclaration() && !f.hasFnAttribute("no-builtins")) {
    DominatorTree dt(f); AssumptionCache ac(f); LazyValueInfo ranges(&ac,&dl,&tli,&dt);
    for (auto &bb:f) if (dt.isReachableFromEntry(&bb)) for (auto &i:bb) {
      auto *c=dyn_cast<CallBase>(&i); auto *callee=c ? c->getCalledFunction() : nullptr;
      LibFunc kind;
      if (!callee || !callee->isDeclaration() || !callee->hasExternalLinkage() ||
          c->getFunctionType()!=callee->getFunctionType() || c->getCallingConv()!=CallingConv::C ||
          c->hasOperandBundles() || callee->getCallingConv()!=CallingConv::C ||
          c->isNoBuiltin() || f.hasFnAttribute(("no-builtin-"+callee->getName()).str()) ||
          !tli.getLibFunc(*callee,kind) || !tli.has(kind) ||
          (kind!=LibFunc_malloc && kind!=LibFunc_calloc && kind!=LibFunc_realloc)) continue;
      for (unsigned n=(kind==LibFunc_realloc);n<c->arg_size();++n)
        if (c->getArgOperand(n)->getType()==dl.getIntPtrType(ctx))
          inspectSize(*c,n,ranges,out);
    }
  }
  outs()<<json::Value(std::move(out))<<"\n";
}
