// A second, flow-preserving view of a program for the typed checkers: every defined function is made
// inlinable (clang marks all of them noinline/optnone at -O0), then the inliner, SROA and mem2reg run.
// Values handed through a reference, a void*, an array slot, a struct field or a pointer to a local
// become SSA values; inlined instructions keep their original source lines (DILocation), so findings
// are still reported where the code is written. No other optimisation runs (no instcombine / GVN /
// DCE of undefined behaviour), so flaws are not folded away.
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 leesa_inline.cpp -o build/leesa-inline \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support ipo scalaropts transformutils bitwriter --system-libs)
// Usage: leesa-inline in.bc out.bc [--keep-virtual-calls]
//   --keep-virtual-calls: a devirtualised call calls its target through a cast of the target, so it is not
//   inlined (the target is analysed with the call site as its context). Inlining it instead lets constant
//   arguments fold into the callee, which can hide a signed origin (sext of a constant becomes a constant).
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/Demangle/Demangle.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Operator.h"
#include <functional>
#include <map>
#include <set>
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Verifier.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Transforms/IPO.h"
#include "llvm/Transforms/IPO/AlwaysInliner.h"
#include "llvm/Transforms/Scalar.h"
#include "llvm/Transforms/Utils.h"
using namespace llvm;

// The C++ standard library's own code (std::, __gnu_cxx::): in the --keep-virtual-calls view it is not inlined,
// so that its container operations stay calls that the container model below can read.
static bool library(const Function &f) {
  StringRef n = f.getName();
  return n.startswith("_ZNSt") || n.startswith("_ZNKSt") || n.startswith("_ZSt") || n.startswith("_ZN9__gnu_cxx") ||
         n.startswith("_ZNK9__gnu_cxx") || n.startswith("_ZN10__cxxabiv1");
}
static std::string demangled(const Function *f) {
  int st = 0;
  char *d = itaniumDemangle(f->getName().str().c_str(), nullptr, nullptr, &st);
  std::string s = (st == 0 && d) ? d : "";
  std::free(d);
  return s;
}
// A method of std::vector / std::list / std::map, by its demangled name.
struct CMethod { enum K { None, Ctor, Copy, Dtor, Append, Read, MapIndex, Const, Other } k = None; int cont = 0; unsigned params = 0; };
static CMethod classify(const Function *f) {
  CMethod r;
  if (!f) return r;
  std::string d = demangled(f);
  int c = d.rfind("std::vector<", 0) == 0 ? 1 : (d.rfind("std::__cxx11::list<", 0) == 0 || d.rfind("std::list<", 0) == 0) ? 2 :
          d.rfind("std::map<", 0) == 0 ? 3 : 0;
  if (!c) return r;
  size_t i = d.find('<'), j = i; int depth = 0;
  for (; j < d.size(); ++j) { if (d[j] == '<') ++depth; else if (d[j] == '>' && --depth == 0) break; }
  if (j + 3 >= d.size() || d.compare(j + 1, 2, "::") != 0) { r.cont = c; r.k = CMethod::Other; return r; }
  std::string rest = d.substr(j + 3);
  size_t p = rest.find('('), q = rest.rfind(')');
  if (p == std::string::npos || q == std::string::npos || q < p) { r.cont = c; r.k = CMethod::Other; return r; }
  std::string name = rest.substr(0, p), args = rest.substr(p + 1, q - p - 1);
  bool is_const = rest.size() > q + 1 && rest.find("const", q) != std::string::npos;
  unsigned params = 0; { int dd = 0; for (char ch : args) { if (ch == '<' || ch == '(') ++dd; else if (ch == '>' || ch == ')') --dd; else if (ch == ',' && dd == 0) ++params; } if (!args.empty()) ++params; }
  std::string base = c == 1 ? "vector" : c == 2 ? "list" : "map";
  r.cont = c; r.params = params;
  if (name == base) r.k = params == 0 ? CMethod::Ctor : (params == 1 && args.find(base + "<") != std::string::npos && args.find(" const&") != std::string::npos) ? CMethod::Copy : CMethod::Other;
  else if (name == "~" + base) r.k = CMethod::Dtor;
  else if ((c == 1 || c == 2) && name == "push_back" && params == 1 && args.find("&&") == std::string::npos) r.k = CMethod::Append;
  else if (c == 1 && name == "insert" && (params == 2 || params == 3) && args.find("const&") != std::string::npos && args.find("initializer_list") == std::string::npos) r.k = CMethod::Append;
  else if ((c == 1 && (name == "operator[]" || name == "at" || name == "front" || name == "back")) || (c == 2 && (name == "front" || name == "back"))) r.k = CMethod::Read;
  else if (c == 3 && name == "operator[]") r.k = CMethod::MapIndex;
  else if (is_const || name == "begin" || name == "end" || name == "size" || name == "empty" || name == "cbegin" || name == "cend") r.k = CMethod::Const;
  else r.k = CMethod::Other;
  return r;
}

int main(int argc, char **argv) {
  bool keepCalls = argc == 4 && std::string(argv[3]) == "--keep-virtual-calls";
  if (argc != 3 && !keepCalls) { errs() << "usage: leesa-inline in.bc out.bc [--keep-virtual-calls]\n"; return 2; }
  // Keep every inlined local its own object: the legacy inliner would otherwise merge same-typed array
  // allocas of different inlined callees, so that writes to one copy look like writes to the other.
  { const char *opts[] = {"leesa-inline", "-disable-inlined-alloca-merging"}; cl::ParseCommandLineOptions(2, opts); }
  LLVMContext ctx; SMDiagnostic err;
  auto m = parseIRFile(argv[1], err, ctx);
  if (!m) { err.print(argv[0], errs()); return 1; }
  for (auto &f : *m) {
    if (f.isDeclaration()) continue;
    f.removeFnAttr(Attribute::NoInline);
    f.removeFnAttr(Attribute::OptimizeNone);
    // Inline every call of a defined, non-recursive function with a direct callee.
    if (keepCalls && library(f)) { f.addFnAttr(Attribute::NoInline); continue; }
    if (!f.hasFnAttribute(Attribute::NoInline) && !f.isVarArg()) f.addFnAttr(Attribute::AlwaysInline);
  }
  // Calls that name a defined function only indirectly: through an alias (C1/D1 constructor and destructor
  // aliases of the C2/D2 bodies) or through a cast of the function (a call of an unprototyped C declaration,
  // `void f();`). When the arguments and the result have the function's own types (pointer arguments may be
  // cast), call the function directly, so that it can be inlined like any direct call.
  auto direct = [&]() {
    for (auto &f : *m) for (auto &b : f) for (auto &i : b) {
      auto *c = dyn_cast<CallBase>(&i);
      if (!c || c->getCalledFunction() || c->isInlineAsm()) continue;
      Value *op = c->getCalledOperand()->stripPointerCasts();
      Function *target = nullptr;
      if (auto *ga = dyn_cast<GlobalAlias>(op)) { if (!ga->isInterposable()) target = dyn_cast<Function>(ga->getAliasee()->stripPointerCasts()); }
      else target = dyn_cast<Function>(op);
      if (!target || target->isDeclaration() || target->isVarArg() || target->isInterposable()) continue;
      FunctionType *ft = target->getFunctionType();
      if (ft->getNumParams() != c->arg_size() || ft->getReturnType() != c->getType()) continue;
      bool ok = true;
      for (unsigned k = 0; k < c->arg_size(); ++k) {
        Type *want = ft->getParamType(k), *have = c->getArgOperand(k)->getType();
        if (want != have && !(want->isPointerTy() && have->isPointerTy())) ok = false;
      }
      if (!ok) continue;
      for (unsigned k = 0; k < c->arg_size(); ++k)
        if (c->getArgOperand(k)->getType() != ft->getParamType(k))
          c->setArgOperand(k, new BitCastInst(c->getArgOperand(k), ft->getParamType(k), "direct.arg", c));
      c->setCalledFunction(target);
    }
  };
  direct();
  auto run = [&]() {
    legacy::PassManager pm;
    pm.add(createAlwaysInlinerLegacyPass(/*InsertLifetime=*/false));
    pm.add(createSROAPass());
    pm.add(createPromoteMemoryToRegisterPass());
    pm.run(*m);
  };
  run();
  const DataLayout &dl = m->getDataLayout();
  // The container model (--keep-virtual-calls view, where the library is not inlined). A read of an element of
  // a std::vector / std::list / std::map object -- operator[] / at / front / back of a vector, front / back of a
  // list, operator[] of a map -- loads a value that was put into it. Walking back from the read on a chain of
  // unique predecessors to the container's default constructor, following copy constructors to their source,
  // the elements put in are: the value last stored to the `const T&` cell of each push_back / insert, and each
  // value stored through a map's operator[] result (with its constant key). When every element is the same value
  // V, the index is below the element count (the key was assigned, the list is not empty), no other method is
  // called on the container (only const ones), and its address reaches only calls, the load is V.
  if (keepCalls) {
    std::map<const Function *, std::unique_ptr<DominatorTree>> cdoms;
    auto cdom = [&](Function *f) -> DominatorTree & { auto &t = cdoms[f]; if (!t) t.reset(new DominatorTree(*f)); return *t; };
    auto obj = [&](const Value *v) -> const Value * {
      APInt o(64, 0); const Value *b = v->stripAndAccumulateConstantOffsets(dl, o, true); return o.isNullValue() ? b : nullptr; };
    auto prev = [&](Instruction *x) -> Instruction * {
      if (auto *p = x->getPrevNode()) return p;
      BasicBlock *pb = x->getParent()->getUniquePredecessor();
      return pb && pb != x->getParent() ? pb->getTerminator() : nullptr;
    };
    auto stored_before = [&](Instruction *at, const Value *p) -> Value * {
      unsigned n = 0;
      for (Instruction *x = prev(at); x && n < 4000; x = prev(x), ++n) {
        if (x == p) return nullptr;
        if (auto *st = dyn_cast<StoreInst>(x)) {
          if (obj(st->getPointerOperand()) == p) return st->getPointerOperand()->stripPointerCasts() == p && !st->isVolatile() ? st->getValueOperand() : nullptr;
          continue;
        }
        if (auto *cb = dyn_cast<CallBase>(x)) {
          if (isa<DbgInfoIntrinsic>(cb)) continue;
          bool given = false; for (auto &a : cb->args()) if (obj(a.get()) == p) given = true;
          if (!given) continue;
          auto k = classify(cb->getCalledFunction()).k;
          if (k == CMethod::Append || k == CMethod::MapIndex || k == CMethod::Const || k == CMethod::Read) continue;   // reads the cell
          return nullptr;
        }
      }
      return nullptr;
    };
    auto escapes = [&](const Value *x) {
      std::vector<const Value *> w{x}; std::set<const Value *> seen;
      while (!w.empty()) {
        auto *v = w.back(); w.pop_back();
        if (!seen.insert(v).second) continue;
        for (auto *u : v->users()) {
          if (isa<BitCastInst>(u) || isa<GetElementPtrInst>(u)) { w.push_back(u); continue; }
          if (isa<CallBase>(u) || isa<LoadInst>(u)) continue;
          if (auto *st = dyn_cast<StoreInst>(u)) { if (st->getValueOperand() == v) return true; continue; }
          return true;
        }
      }
      return false;
    };
    for (auto &f : *m) for (auto &b : f) for (auto it = b.begin(); it != b.end();) {
      auto *l = dyn_cast<LoadInst>(&*it++);
      if (!l || l->isVolatile()) continue;
      auto *r = dyn_cast<CallBase>(l->getPointerOperand()->stripPointerCasts());
      if (!r || !r->getCalledFunction() || r->arg_size() == 0) continue;
      CMethod rm = classify(r->getCalledFunction());
      if (rm.k != CMethod::Read && rm.k != CMethod::MapIndex) continue;
      bool written = false;
      for (auto *u : r->users()) if (auto *st = dyn_cast<StoreInst>(u)) if (st->getPointerOperand() == r) written = true;
      if (written) continue;
      const Value *X = obj(r->getArgOperand(0));
      if (!X || !isa<AllocaInst>(X) || escapes(X)) continue;
      std::string rname = demangled(r->getCalledFunction());
      bool front_back = rname.find("::front(") != std::string::npos || rname.find("::back(") != std::string::npos;
      Optional<int64_t> index, key;
      if (rm.k == CMethod::Read && !front_back) {
        if (r->arg_size() < 2) continue;
        auto *ci = dyn_cast<ConstantInt>(r->getArgOperand(1)); if (!ci) continue; index = ci->getSExtValue();
      }
      if (rm.k == CMethod::MapIndex) {
        if (r->arg_size() < 2) continue;
        const Value *kc = obj(r->getArgOperand(1));
        auto *kv = kc ? dyn_cast_or_null<ConstantInt>(stored_before(r, kc)) : nullptr;
        if (!kv) continue; key = kv->getSExtValue();
      }
      Value *V = nullptr; bool ok = true, start = false; uint64_t count = 0; std::set<int64_t> keys; unsigned n = 0;
      // the cell fallback: every append reads the same cell P, and P is not written between the first append and the
      // read; then the element read is the value P holds at the read (a fresh load of P there)
      const Value *P = nullptr; bool by_store = false, by_cell = false; unsigned last_append = 0;
      auto writes_p = [&](Instruction *x) -> bool {
        if (!P) return false;
        if (auto *st = dyn_cast<StoreInst>(x)) return obj(st->getPointerOperand()) == P;
        if (auto *cb = dyn_cast<CallBase>(x)) {
          if (isa<DbgInfoIntrinsic>(cb)) return false;
          bool given = false; for (auto &a : cb->args()) if (obj(a.get()) == P) given = true;
          if (!given) return false;
          auto k = classify(cb->getCalledFunction()).k;
          return !(k == CMethod::Append || k == CMethod::MapIndex || k == CMethod::Const || k == CMethod::Read);
        }
        return false;
      };
      for (Instruction *x = prev(r); x && ok && !start && n < 8000; x = prev(x), ++n) {
        if (x == X) { ok = false; break; }                               // its allocation, without a constructor
        if (auto *st = dyn_cast<StoreInst>(x)) {
          if (obj(st->getPointerOperand()) == X) { ok = false; break; }
          if (auto *mr = dyn_cast<CallBase>(st->getPointerOperand()->stripPointerCasts()))
            if (mr->getCalledFunction() && mr->arg_size() >= 2 && classify(mr->getCalledFunction()).k == CMethod::MapIndex && obj(mr->getArgOperand(0)) == X) {
              const Value *kc = obj(mr->getArgOperand(1));
              auto *kv = kc ? dyn_cast_or_null<ConstantInt>(stored_before(mr, kc)) : nullptr;
              if (!kv || (V && V != st->getValueOperand())) { ok = false; break; }
              V = st->getValueOperand(); keys.insert(kv->getSExtValue());
            }
          continue;
        }
        auto *cb = dyn_cast<CallBase>(x);
        if (!cb || isa<DbgInfoIntrinsic>(cb)) continue;
        int argpos = -1;
        for (unsigned k = 0; k < cb->arg_size(); ++k) if (obj(cb->getArgOperand(k)) == X) { argpos = int(k); break; }
        if (argpos < 0) continue;                                        // not given X (and X does not escape)
        CMethod cm = classify(cb->getCalledFunction());
        if (cm.cont != rm.cont) { ok = false; break; }
        if (argpos != 0) { if (!(cm.k == CMethod::Copy && argpos == 1)) ok = false; continue; }   // a copy's source is only read
        switch (cm.k) {
        case CMethod::Ctor: start = true; break;
        case CMethod::Copy: X = obj(cb->getArgOperand(1)); if (!X || !isa<AllocaInst>(X) || escapes(X)) ok = false; break;
        case CMethod::Append: {
          uint64_t k = 1;
          if (cm.params == 3) { auto *ci = dyn_cast<ConstantInt>(cb->getArgOperand(cb->arg_size() - 2)); if (!ci) { ok = false; break; } k = ci->getZExtValue(); }
          const Value *pc = obj(cb->getArgOperand(cb->arg_size() - 1));
          Value *v = pc ? stored_before(cb, pc) : nullptr;
          if (!pc) { ok = false; break; }
          if (v && !by_cell && (!V || V == v)) { V = v; by_store = true; }
          else if (!by_store && isa<AllocaInst>(pc) && (!P || P == pc)) { P = pc; by_cell = true; }
          else { ok = false; break; }
          last_append = n; count += k; break;
        }
        case CMethod::MapIndex: break;
        case CMethod::Read: for (auto *u : cb->users()) if (auto *s2 = dyn_cast<StoreInst>(u)) if (s2->getPointerOperand() == cb) ok = false; break;
        case CMethod::Const: break;
        default: ok = false;
        }
      }
      if (!ok || !start) continue;
      if (rm.cont == 3) { if (!key || !keys.count(*key)) continue; }
      else if (index) { if (*index < 0 || uint64_t(*index) >= count) continue; }
      else if (count == 0) continue;
      if (by_cell) {
        // P not written between the first append (walk index last_append) and the read
        if (V || cast<AllocaInst>(P)->getAllocatedType() != l->getType() || escapes(P)) continue;
        // with P known: nothing writes it from the earliest append to the read
        bool clean = true; unsigned k2 = 0;
        for (Instruction *x = prev(r); x && k2 <= last_append; x = prev(x), ++k2) if (writes_p(x)) { clean = false; break; }
        if (!clean) continue;
        auto *nl = new LoadInst(l->getType(), const_cast<Value *>(P), "container.elt", l);
        nl->setDebugLoc(l->getDebugLoc());
        l->replaceAllUsesWith(nl); l->eraseFromParent();
        continue;
      }
      if (!V || V->getType() != l->getType()) continue;
      if (auto *vi = dyn_cast<Instruction>(V)) if (vi->getFunction() != &f || !cdom(&f).dominates(vi, l)) continue;
      l->replaceAllUsesWith(V); l->eraseFromParent();
    }
  }
  // Devirtualise a call through an object's vtable when the object's vtable pointer was stored with a
  // constant vtable earlier in the same block (or up a chain of unique predecessors), with no call that is
  // given the object and no store through an unknown pointer in between (Itanium C++ ABI layout).
  std::vector<CallBase *> dead;
  auto devirtualise = [&]() {
    bool any = false;
    for (auto &f : *m) for (auto &b : f) for (auto &i : b) {
      auto *c = dyn_cast<CallBase>(&i);
      if (!c || c->getCalledFunction() || c->isInlineAsm()) continue;
      auto *fp = dyn_cast<LoadInst>(c->getCalledOperand()->stripPointerCasts());
      if (!fp) continue;
      APInt off(64, 0);
      const Value *slot = fp->getPointerOperand()->stripAndAccumulateConstantOffsets(dl, off, true);
      auto *vt = const_cast<LoadInst *>(dyn_cast<LoadInst>(slot));   // the vtable pointer, loaded from the object
      if (!vt || c->arg_size() == 0) continue;
      const Value *obj = vt->getPointerOperand()->stripPointerCasts();
      if (c->getArgOperand(0)->stripPointerCasts() != obj) continue;   // 'this' is that object
      // the last store to the object's vtable pointer before the load
      const Constant *table = nullptr; bool stop = false;
      Instruction *from = vt; BasicBlock *bb = vt->getParent();
      for (unsigned hops = 0; hops < 16 && !table && !stop; ++hops) {
        for (auto *x = from->getPrevNode(); x && !table && !stop; x = x->getPrevNode()) {
          if (auto *st = dyn_cast<StoreInst>(x)) {
            const Value *p = st->getPointerOperand()->stripPointerCasts();
            if (p == obj) { table = dyn_cast<Constant>(st->getValueOperand()->stripPointerCasts()); if (!table) stop = true; }
            else if (!isa<AllocaInst>(p) && !isa<GlobalVariable>(p) && !isa<GetElementPtrInst>(p)) stop = true;
            else if (auto *g = dyn_cast<GetElementPtrInst>(p)) { if (g->getPointerOperand()->stripPointerCasts() == obj && !g->hasAllZeroIndices()) {} else if (g->getPointerOperand()->stripPointerCasts() != obj && !isa<AllocaInst>(g->getPointerOperand()->stripPointerCasts())) stop = true; }
          } else if (auto *cc = dyn_cast<CallBase>(x)) {
            if (isa<DbgInfoIntrinsic>(cc)) continue;
            for (auto &a : cc->args()) if (a.get()->stripPointerCasts() == obj) stop = true;
          } else if (x->mayWriteToMemory()) stop = true;
        }
        if (table || stop) break;
        BasicBlock *p = bb->getUniquePredecessor();
        if (!p || p == bb) break;
        bb = p; from = bb->getTerminator();
        if (isa<CallBase>(from)) break;     // an invoke may be given the object
      }
      if (!table) continue;
      // table = getelementptr (vtable global, 0, 0, k): the address point; the slot is k + off/8
      auto *ce = dyn_cast<ConstantExpr>(const_cast<Constant *>(table));
      if (!ce || ce->getOpcode() != Instruction::GetElementPtr) continue;
      auto *gv = dyn_cast<GlobalVariable>(ce->getOperand(0)->stripPointerCasts());
      if (!gv || !gv->isConstant() || !gv->hasDefinitiveInitializer()) continue;
      APInt aoff(64, 0);
      if (!cast<GEPOperator>(ce)->accumulateConstantOffset(dl, aoff)) continue;
      int64_t byte = aoff.getSExtValue() + off.getSExtValue();
      // find the function pointer stored at that byte offset of the vtable initializer
      std::function<Constant *(Constant *, int64_t)> at = [&](Constant *init, int64_t o) -> Constant * {
        if (auto *cs = dyn_cast<ConstantStruct>(init)) {
          auto *sl = dl.getStructLayout(cs->getType());
          unsigned e = sl->getElementContainingOffset(o);
          return at(cs->getOperand(e), o - sl->getElementOffset(e));
        }
        if (auto *ca = dyn_cast<ConstantArray>(init)) {
          uint64_t es = dl.getTypeAllocSize(ca->getType()->getElementType());
          if (o < 0 || uint64_t(o) / es >= ca->getNumOperands()) return nullptr;
          return at(ca->getOperand(o / es), o % es);
        }
        return o == 0 ? init : nullptr;
      };
      Constant *slotv = at(gv->getInitializer(), byte);
      auto *target = slotv ? dyn_cast<Function>(slotv->stripPointerCasts()) : nullptr;
      if (!target || target->isDeclaration() || target->getFunctionType()->getNumParams() != c->arg_size() ||
          target->getReturnType() != c->getType()) continue;
      // Call the target directly (so that it can be inlined): cast pointer arguments to its parameter types.
      FunctionType *ft = target->getFunctionType();
      bool ok = true;
      for (unsigned k = 0; k < c->arg_size(); ++k) {
        Type *want = ft->getParamType(k), *have = c->getArgOperand(k)->getType();
        if (want != have && !(want->isPointerTy() && have->isPointerTy())) ok = false;
      }
      if (!ok || keepCalls) { c->setCalledOperand(ConstantExpr::getBitCast(target, c->getCalledOperand()->getType())); any = true; continue; }
      std::vector<Value *> args;
      for (unsigned k = 0; k < c->arg_size(); ++k) {
        Value *v = c->getArgOperand(k);
        if (v->getType() != ft->getParamType(k)) v = new BitCastInst(v, ft->getParamType(k), "devirt.arg", c);
        args.push_back(v);
      }
      CallBase *nc = nullptr;
      if (auto *ci = dyn_cast<CallInst>(c)) nc = CallInst::Create(ft, target, args, "", ci);
      else if (auto *ii = dyn_cast<InvokeInst>(c)) nc = InvokeInst::Create(ft, target, ii->getNormalDest(), ii->getUnwindDest(), args, "", ii);
      if (!nc) continue;
      nc->setDebugLoc(c->getDebugLoc());
      nc->setCallingConv(c->getCallingConv());
      c->replaceAllUsesWith(nc);
      dead.push_back(c);
      any = true;
    }
    for (auto *c : dead) c->eraseFromParent();
    dead.clear();
    return any;
  };
  for (unsigned round = 0; round < 3 && devirtualise(); ++round) {
    for (auto &f : *m) if (!f.isDeclaration() && !f.isVarArg() && !(keepCalls && library(f))) { f.removeFnAttr(Attribute::NoInline); f.addFnAttr(Attribute::AlwaysInline); }
    run();
  }
  // A load of a global that a store just before it determines (same block, or up a chain of unique
  // predecessors, with no call and no store that may write the global in between): the stored value.
  // This is what the checkers do for a flag stored just before a call; after inlining the call is gone,
  // and a value handed to an inlined callee through a global becomes an SSA value.
  // A global is private when it has internal linkage, its address is only loaded from, stored to or handed to
  // free() (which keeps no copy), and no function that stores to it is address-taken or called (directly,
  // transitively) from an address-taken function. Then only the program's own stores, in code reached by direct
  // calls, write it: a call of an external routine cannot (it has no way to name it and no callback that writes it).
  std::map<const GlobalVariable *, bool> privacy;
  auto is_private = [&](GlobalVariable *g) -> bool {
    auto it = privacy.find(g);
    if (it != privacy.end()) return it->second;
    bool ok = g->hasLocalLinkage();
    std::set<const Function *> writers;
    for (auto *u : g->users()) {
      if (!ok) break;
      if (auto *st = dyn_cast<StoreInst>(u)) { if (st->getPointerOperand() != g) ok = false; else writers.insert(st->getFunction()); continue; }
      if (isa<LoadInst>(u)) continue;
      if (auto *ce = dyn_cast<ConstantExpr>(u)) if (ce->isCast()) {
        for (auto *cu : ce->users()) { auto *c = dyn_cast<CallBase>(cu); auto *cf = c ? c->getCalledFunction() : nullptr;
          if (!cf || cf->getName() != "free" || c->getCalledOperand() == ce) ok = false; }
        continue;
      }
      ok = false;
    }
    if (ok) {
      // functions reachable by direct calls from address-taken functions
      std::set<const Function *> async; std::vector<const Function *> w;
      for (auto &f : *m) if (!f.isDeclaration() && f.hasAddressTaken()) w.push_back(&f);
      while (!w.empty()) {
        auto *f = w.back(); w.pop_back();
        if (!async.insert(f).second) continue;
        for (auto &b : *f) for (auto &i : b) if (auto *c = dyn_cast<CallBase>(&i)) if (auto *t = c->getCalledFunction()) if (!t->isDeclaration()) w.push_back(t);
      }
      for (auto *f : writers) if (async.count(f)) ok = false;
    }
    privacy[g] = ok;
    return ok;
  };
  // Thread jumps over a block whose branch a phi of constants decides (a helper's status, returned through a phi
  // and tested by the caller): each path then goes straight to its successor, so a value stored on one of them
  // reaches the later loads on a chain of unique predecessors.
  { legacy::PassManager pm; pm.add(createJumpThreadingPass()); pm.add(createPromoteMemoryToRegisterPass()); pm.run(*m); }
  bool changed = true;
  while (changed) {
    changed = false;
    for (auto &f : *m) for (auto &b : f) for (auto it = b.begin(); it != b.end();) {
      auto *l = dyn_cast<LoadInst>(&*it++);
      if (!l || l->isVolatile() || !(l->getType()->isIntegerTy() || l->getType()->isPointerTy() || l->getType()->isFloatingPointTy())) continue;
      auto *g = dyn_cast<GlobalVariable>(l->getPointerOperand());
      if (!g) continue;
      Value *val = nullptr; bool stop = false;
      bool priv = is_private(g);
      BasicBlock *bb = l->getParent(); Instruction *from = l;
      for (unsigned hops = 0; hops < 16 && !val && !stop; ++hops) {
        for (auto *x = from->getPrevNode(); x && !val && !stop; x = x->getPrevNode()) {
          if (auto *st = dyn_cast<StoreInst>(x)) {
            if (st->getPointerOperand() == g) {
              // the stored value (a constant, or any value: the store dominates the load, so its operand does too)
              if (!st->isVolatile() && st->getValueOperand()->getType() == l->getType())
                val = st->getValueOperand();
              else stop = true;
            } else if (!priv && !isa<AllocaInst>(st->getPointerOperand()->stripPointerCasts())) stop = true;   // may alias the global
          } else if (auto *cb = dyn_cast<CallBase>(x)) {
            if (isa<DbgInfoIntrinsic>(cb)) continue;
            auto *cf = cb->getCalledFunction();
            if (!(priv && cf && cf->isDeclaration())) stop = true;    // only an external routine passes a private global
          } else if (x->mayWriteToMemory() && !isa<StoreInst>(x) && !priv) stop = true;
        }
        if (val || stop) break;
        BasicBlock *p = bb->getUniquePredecessor();
        if (!p || p == bb) break;
        bb = p; from = &*bb->rbegin(); stop = false;
        // continue scanning from the predecessor's terminator (inclusive of everything before it)
        if (auto *t = bb->getTerminator()) from = t;
        if (auto *ic = dyn_cast<CallBase>(from)) { auto *cf = ic->getCalledFunction(); if (!(priv && cf && cf->isDeclaration())) break; }   // an invoke may write the global
      }
      if (val) { l->replaceAllUsesWith(val); l->eraseFromParent(); changed = true; }
    }
    // The same for a field of an identified local object: an alloca, or the result of malloc / calloc / operator
    // new. Another pointer can name the object only through a use of it: a call given a pointer into the object,
    // or an escape (the address stored, merged in a phi / select, converted to an integer, returned) on a path to
    // the load. Without such a use, neither a call nor a store through an unknown pointer can write the field.
    for (auto &f : *m) for (auto &b : f) for (auto it = b.begin(); it != b.end();) {
      auto *l = dyn_cast<LoadInst>(&*it++);
      if (!l || l->isVolatile() || !(l->getType()->isIntegerTy() || l->getType()->isPointerTy() || l->getType()->isFloatingPointTy())) continue;
      APInt off(64, 0);
      const Value *base = l->getPointerOperand()->stripAndAccumulateConstantOffsets(dl, off, true);
      bool object = isa<AllocaInst>(base);
      if (auto *ac = dyn_cast<CallBase>(base)) if (auto *af = ac->getCalledFunction())
        object = af->isDeclaration() && (af->getName() == "malloc" || af->getName() == "calloc" || af->getName() == "_Znwm" || af->getName() == "_Znam");
      if (!object || isa<GlobalVariable>(base)) continue;
      uint64_t size = dl.getTypeStoreSize(l->getType());
      // uses of the object's address (through casts and constant GEPs) that let other code name it
      std::vector<const Instruction *> escapes, named;    // named: call arguments
      bool unknown_offset = false;
      std::function<void(const Value *, unsigned)> uses = [&](const Value *v, unsigned d) {
        for (auto *u : v->users()) {
          auto *ui = dyn_cast<Instruction>(u);
          if (!ui) { unknown_offset = true; continue; }
          if (auto *gp = dyn_cast<GetElementPtrInst>(ui)) { if (!gp->hasAllConstantIndices()) unknown_offset = true; if (d < 8) uses(ui, d + 1); continue; }
          if (isa<BitCastInst>(ui)) { if (d < 8) uses(ui, d + 1); continue; }
          if (isa<LoadInst>(ui) || isa<ICmpInst>(ui) || isa<DbgInfoIntrinsic>(ui)) continue;
          if (auto *st = dyn_cast<StoreInst>(ui)) { if (st->getValueOperand() == v) escapes.push_back(ui); continue; }
          if (isa<CallBase>(ui)) { named.push_back(ui); continue; }
          escapes.push_back(ui);                        // phi, select, ptrtoint, return, ...
        }
      };
      uses(base, 0);
      if (unknown_offset) continue;
      // can u reach the load? (same block before it, or a block from which the load's block is reachable)
      auto reaches = [&](const Instruction *u) {
        const BasicBlock *ub = u->getParent(), *lb = l->getParent();
        if (ub == lb) { for (auto *x = u->getNextNode(); x; x = x->getNextNode()) if (x == l) return true; }
        std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> w(succ_begin(ub), succ_end(ub));
        while (!w.empty()) { auto *x = w.back(); w.pop_back(); if (x == lb) return true; if (seen.insert(x).second) for (auto *y : successors(x)) w.push_back(y); }
        return false;
      };
      bool escaped = false;
      for (auto *e : escapes) if (reaches(e)) escaped = true;
      std::set<const Instruction *> namers(named.begin(), named.end());
      Value *val = nullptr; bool stop = false;
      BasicBlock *bb = l->getParent(); Instruction *from = l;
      auto same_object = [&](const Value *p, APInt &o) { o = APInt(64, 0); return p->stripAndAccumulateConstantOffsets(dl, o, true) == base; };
      for (unsigned hops = 0; hops < 16 && !val && !stop; ++hops) {
        for (auto *x = from->getPrevNode(); x && !val && !stop; x = x->getPrevNode()) {
          if (auto *st = dyn_cast<StoreInst>(x)) {
            APInt o(64, 0);
            if (same_object(st->getPointerOperand(), o)) {
              uint64_t ss = dl.getTypeStoreSize(st->getValueOperand()->getType());
              if (o == off && ss == size && st->getValueOperand()->getType() == l->getType() && !st->isVolatile()) val = st->getValueOperand();
              else if (o.getSExtValue() < off.getSExtValue() + int64_t(size) && off.getSExtValue() < o.getSExtValue() + int64_t(ss)) stop = true;   // overlaps
              continue;
            }
            const Value *sb = st->getPointerOperand()->stripPointerCasts();
            APInt so(64, 0); sb = sb->stripAndAccumulateConstantOffsets(dl, so, true);
            bool distinct = isa<AllocaInst>(sb) || isa<GlobalVariable>(sb) ||
                            (isa<CallBase>(sb) && cast<CallBase>(sb)->returnDoesNotAlias());
            if (!distinct && escaped) stop = true;        // an unknown pointer that may name the escaped object
          } else if (auto *cb = dyn_cast<CallBase>(x)) {
            if (isa<DbgInfoIntrinsic>(cb)) continue;
            if (cb == base) { stop = true; continue; }    // the allocation itself: the field is not written yet
            if (namers.count(cb) || escaped) stop = true;
          } else if (x->mayWriteToMemory()) stop = true;
          if (x == base) stop = true;
        }
        if (val || stop) break;
        BasicBlock *p = bb->getUniquePredecessor();
        if (!p || p == bb) break;
        bb = p; from = bb->getTerminator();
        if (auto *ic = dyn_cast<CallBase>(from)) if (namers.count(ic) || escaped) break;
        // the walk restarts before the terminator; the terminator itself is checked above for invokes
        from = bb->getTerminator();
      }
      if (val) { l->replaceAllUsesWith(val); l->eraseFromParent(); changed = true; }
    }
  }
  if (verifyModule(*m, &errs())) { errs() << "leesa-inline: invalid module\n"; return 1; }
  std::error_code ec;
  raw_fd_ostream os(argv[2], ec, sys::fs::OF_None);
  if (ec) { errs() << ec.message() << "\n"; return 1; }
  WriteBitcodeToFile(*m, os);
  return 0;
}
