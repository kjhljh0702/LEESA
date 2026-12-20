// Inspect Clang 10's conversion checks in bitcode. Never link a sanitizer runtime.
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/SourceMgr.h"
#include <set>
using namespace llvm;

static const ConstantStruct *descriptor(Value *v) {
  auto *g = dyn_cast<GlobalVariable>(v->stripPointerCasts());
  return g && g->hasLocalLinkage() && g->hasInitializer()
      ? dyn_cast<ConstantStruct>(g->getInitializer()) : nullptr;
}
static const ConstantInt *field(const ConstantStruct &s, unsigned index, unsigned width) {
  if (index >= s.getNumOperands()) return nullptr;
  auto *i = dyn_cast<ConstantInt>(s.getOperand(index));
  return i && i->getBitWidth() == width ? i : nullptr;
}
struct IntType { unsigned width; bool sign; };
static bool typeOf(Value *v, IntType &type) {
  auto *s = descriptor(v);
  if (!s || s->getNumOperands() != 3) return false;
  auto *kind = field(*s,0,16), *info = field(*s,1,16);
  if (!kind || !kind->isZero() || !info) return false;
  unsigned bits = info->getZExtValue();
  if ((bits >> 1) > 6) return false; // Wider types are passed by address.
  type = {1u << (bits >> 1), bool(bits & 1)};
  return true;
}
static void inspect(const CallInst &c, json::Array &out) {
  auto *f = c.getCalledFunction();
  if (!f || f->getName() != "__ubsan_handle_implicit_conversion" ||
      !f->isDeclaration() || !c.getMetadata("nosanitize") || c.arg_size() != 3) return;
  auto *data = descriptor(c.getArgOperand(0));
  if (!data || data->getNumOperands() != 4) return;
  auto *kind = field(*data,3,8);
  if (!kind || (kind->getZExtValue()!=1 && kind->getZExtValue()!=2)) return;
  auto *loc = dyn_cast<ConstantStruct>(data->getOperand(0));
  if (!loc || loc->getNumOperands()!=3) return;
  StringRef path;
  auto *line = field(*loc,1,32), *column = field(*loc,2,32);
  if (!getConstantStringInfo(loc->getOperand(0),path) || path.empty() || !line ||
      !column || line->isZero() || column->isZero()) return;
  IntType from, to;
  if (!typeOf(data->getOperand(1),from) || !typeOf(data->getOperand(2),to) ||
      to.width >= from.width) return;
  auto *a = dyn_cast<ConstantInt>(c.getArgOperand(1)), *b = dyn_cast<ConstantInt>(c.getArgOperand(2));
  if (!a || !b || a->getBitWidth() < from.width || b->getBitWidth() < to.width) return;
  APInt x = a->getValue().zextOrTrunc(from.width), y = b->getValue().zextOrTrunc(to.width);
  if (x.trunc(to.width) != y) return;
  APInt math = from.sign ? x.sext(65) : x.zext(65);
  APInt hi = (to.sign ? APInt::getSignedMaxValue(to.width) : APInt::getMaxValue(to.width)).zext(65);
  APInt lo = to.sign ? APInt::getSignedMinValue(to.width).sext(65) : APInt(65,0);
  if (!math.slt(lo) && !math.sgt(hi)) return;
  out.push_back(json::Object{{"file",path.str()},{"line",int64_t(line->getZExtValue())},
    {"column",int64_t(column->getZExtValue())},{"function",c.getFunction()->getName().str()},
    {"from_bits",from.width},{"from_signed",from.sign},{"to_bits",to.width},{"to_signed",to.sign},
    {"before",x.toString(10,from.sign)},{"after",y.toString(10,to.sign)},
    {"direction",math.slt(lo) ? "below_min" : "above_max"}});
}

static void unsignedWrap(const CallInst &c, json::Array &out) {
  auto *f=c.getCalledFunction();
  if (!f || !f->isDeclaration() || !c.getMetadata("nosanitize") || c.arg_size()!=3) return;
  StringRef name=f->getName();
  if (name!="__ubsan_handle_add_overflow" && name!="__ubsan_handle_sub_overflow" &&
      name!="__ubsan_handle_mul_overflow") return;
  auto *data=descriptor(c.getArgOperand(0));
  if (!data || data->getNumOperands()!=2) return;
  IntType type;
  if (!typeOf(data->getOperand(1),type) || type.sign) return;
  auto *loc=dyn_cast<ConstantStruct>(data->getOperand(0));
  if (!loc || loc->getNumOperands()!=3) return;
  StringRef path;
  auto *line=field(*loc,1,32), *column=field(*loc,2,32);
  if (!getConstantStringInfo(loc->getOperand(0),path) || path.empty() || !line || !column ||
      line->isZero() || column->isZero()) return;
  auto *a=dyn_cast<ConstantInt>(c.getArgOperand(1)), *b=dyn_cast<ConstantInt>(c.getArgOperand(2));
  if (!a || !b || a->getBitWidth()<type.width || b->getBitWidth()<type.width) return;
  APInt x=a->getValue().zextOrTrunc(type.width), y=b->getValue().zextOrTrunc(type.width);
  bool wraps=false;
  bool sub=name=="__ubsan_handle_sub_overflow", mul=name=="__ubsan_handle_mul_overflow";
  APInt wrapped=sub ? x.usub_ov(y,wraps) : mul ? x.umul_ov(y,wraps) : x.uadd_ov(y,wraps);
  if (!wraps) return;
  out.push_back(json::Object{{"file",path.str()},{"line",int64_t(line->getZExtValue())},
    {"column",int64_t(column->getZExtValue())},{"function",c.getFunction()->getName().str()},
    {"width",int64_t(type.width)},{"op",sub?"sub":mul?"mul":"add"},
    {"direction",sub?"below_min":"above_max"},{"wrapped",wrapped.toString(10,false)}});
}
int main(int argc,char **argv) {
  bool wrap=argc==3 && StringRef(argv[1])=="--unsigned-wrap";
  if (!wrap && argc!=2) return 2;
  LLVMContext context; SMDiagnostic error;
  auto module=parseIRFile(argv[argc-1],error,context);
  if (!module) { error.print(argv[0],errs()); return 2; }
  json::Array sites;
  for (auto &fn:*module) if (!fn.isDeclaration()) {
    std::set<const BasicBlock*> seen;
    const BasicBlock *b=&fn.getEntryBlock();
    while (b && seen.insert(b).second) {
      for (auto &i:*b) if (auto *call=dyn_cast<CallInst>(&i)) {
        if (wrap) unsignedWrap(*call,sites); else inspect(*call,sites);
      }
      auto *branch=dyn_cast<BranchInst>(b->getTerminator());
      b=branch && branch->isUnconditional() ? branch->getSuccessor(0) : nullptr;
    }
  }
  outs()<<json::Value(std::move(sites))<<"\n";
}
