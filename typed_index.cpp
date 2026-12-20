// Clone of typed_intconv.cpp (unchanged) for build/typed-index: the same range engine, plus
// input-controlled array indices (the "---- input-controlled index" section; typed_index.py
// reports only those kinds).
// Integer value ranges from input contracts and constants, narrowed by value guards,
// at divisions, size arguments and truncations (LLVM 10 IR after mem2reg).
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_index.cpp -o build/typed-index \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// The range of a value is the union, over its definitions, of: constants; the
// contract range of an input routine's result (atoi, strtol, rand, ...); the
// full range of a cell written by a scanf-family conversion; and the results of
// casts and arithmetic on such values. Arguments are bound through up to five
// direct callers; loads are resolved through cells whose every writer is visible.
// At each frame the range is intersected with every comparison against a
// constant that controls (dominates by one edge) the point where the value is
// used. If the value, or a cast of it, is also compared with something that is
// not a constant, or anything is unresolved, no claim is made.
//
// Records: division_by_zero_reachable, negative_size_argument, truncation_changes_value,
//          float_division_by_zero_reachable. Each names the witness value.
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ScalarEvolutionExpressions.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/ConstantRange.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
#include <algorithm>
#include <functional>
#include <tuple>
#include <cstdlib>
#include <map>
#include <memory>
#include <set>
using namespace llvm;

// fabs in C (fabs, fabsf, fabsl), the intrinsic, and C++ std::fabs / std::abs overloads for floating types.
static bool is_fabs(StringRef n) {
  return n == "fabs" || n == "fabsf" || n == "fabsl" || n.startswith("llvm.fabs.") || n == "_ZSt4fabsf" || n == "_ZSt4fabsd" ||
         n == "_ZSt4fabse" || n == "_ZSt3absf" || n == "_ZSt3absd" || n == "_ZSt3abse";
}
using Chain = std::vector<const CallBase *>;

static json::Array pos(const Instruction &i) {
  auto d = i.getDebugLoc();
  if (!d || !d.getLine() || d->getFilename().empty()) return {};
  SmallString<256> path;
  if (!sys::path::is_absolute(d->getFilename())) path = d->getDirectory();
  sys::path::append(path, d->getFilename());
  sys::path::remove_dots(path, true);
  return json::Array{path.str().str(), int64_t(d.getLine()), int64_t(d.getCol())};
}
static const Function *callee(const CallBase *c) {
  if (auto *f = c->getCalledFunction()) return f;
  return dyn_cast<Function>(c->getCalledOperand()->stripPointerCasts());
}

// Branches decided by constants: constant globals, never-written internal globals,
// defined functions whose every return is the same constant, and literals.
struct Folder {
  std::map<const Function *, Optional<APInt>> rets;
  bool closed = false;          // the module is the whole program
  Optional<APInt> value(const Value *v, unsigned depth = 0) {
    if (depth > 6) return None;
    if (auto *c = dyn_cast<ConstantInt>(v)) return c->getValue();
    if (auto *l = dyn_cast<LoadInst>(v)) {
      auto *g = dyn_cast<GlobalVariable>(l->getPointerOperand()->stripPointerCasts());
      if (!g || l->isVolatile() || !g->hasDefinitiveInitializer() || !l->getType()->isIntegerTy()) return None;
      if (!g->isConstant()) {
        if (!g->hasLocalLinkage() && !closed) return None;     // other units may write an external global
        for (auto *u : g->users()) {
          if (isa<LoadInst>(u)) continue;
          return None;                                  // stored or address-taken
        }
      }
      auto *ci = dyn_cast<ConstantInt>(g->getInitializer());
      if (!ci || ci->getType() != l->getType()) return None;
      return ci->getValue();
    }
    if (auto *c = dyn_cast<CallBase>(v)) {
      auto *f = callee(c);
      if (!f || f->isDeclaration() || !f->hasExactDefinition() || !c->getType()->isIntegerTy()) return None;
      auto it = rets.find(f);
      if (it != rets.end()) return it->second;
      rets[f] = None;
      Optional<APInt> got;
      for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
        auto *rc = r->getReturnValue() ? dyn_cast<ConstantInt>(r->getReturnValue()) : nullptr;
        if (!rc || (got && *got != rc->getValue())) return None;
        got = rc->getValue();
      }
      return rets[f] = got;
    }
    if (auto *cast = dyn_cast<CastInst>(v)) {
      auto x = value(cast->getOperand(0), depth + 1);
      if (!x || !cast->getType()->isIntegerTy()) return None;
      unsigned w = cast->getType()->getIntegerBitWidth();
      if (isa<TruncInst>(cast)) return x->trunc(w);
      if (isa<ZExtInst>(cast)) return x->zext(w);
      if (isa<SExtInst>(cast)) return x->sext(w);
      return None;
    }
    if (auto *fc = dyn_cast<FCmpInst>(v)) {
      auto a = fpvalue(fc->getOperand(0)), b = fpvalue(fc->getOperand(1));
      if (!a || !b) return None;
      APFloat::cmpResult r = a->compare(*b);
      bool t;
      switch (fc->getPredicate()) {
      case FCmpInst::FCMP_OGT: t = r == APFloat::cmpGreaterThan; break;
      case FCmpInst::FCMP_OGE: t = r == APFloat::cmpGreaterThan || r == APFloat::cmpEqual; break;
      case FCmpInst::FCMP_OLT: t = r == APFloat::cmpLessThan; break;
      case FCmpInst::FCMP_OLE: t = r == APFloat::cmpLessThan || r == APFloat::cmpEqual; break;
      case FCmpInst::FCMP_OEQ: t = r == APFloat::cmpEqual; break;
      case FCmpInst::FCMP_ONE: t = r == APFloat::cmpGreaterThan || r == APFloat::cmpLessThan; break;
      default: return None;
      }
      return APInt(1, t);
    }
    if (auto *cmp = dyn_cast<ICmpInst>(v)) {
      auto a = value(cmp->getOperand(0), depth + 1), b = value(cmp->getOperand(1), depth + 1);
      if (!a || !b || a->getBitWidth() != b->getBitWidth()) return None;
      bool t;
      switch (cmp->getPredicate()) {
      case ICmpInst::ICMP_EQ: t = *a == *b; break; case ICmpInst::ICMP_NE: t = *a != *b; break;
      case ICmpInst::ICMP_UGT: t = a->ugt(*b); break; case ICmpInst::ICMP_UGE: t = a->uge(*b); break;
      case ICmpInst::ICMP_ULT: t = a->ult(*b); break; case ICmpInst::ICMP_ULE: t = a->ule(*b); break;
      case ICmpInst::ICMP_SGT: t = a->sgt(*b); break; case ICmpInst::ICMP_SGE: t = a->sge(*b); break;
      case ICmpInst::ICMP_SLT: t = a->slt(*b); break; case ICmpInst::ICMP_SLE: t = a->sle(*b); break;
      default: return None;
      }
      return APInt(1, t);
    }
    return None;
  }
  // A floating value fixed at compile time (literals, conversions, fabs of those), as double.
  Optional<APFloat> fpvalue(const Value *v, unsigned depth = 0) {
    if (depth > 4) return None;
    if (auto *c = dyn_cast<ConstantFP>(v)) { APFloat f = c->getValueAPF(); bool lost; f.convert(APFloat::IEEEdouble(), APFloat::rmNearestTiesToEven, &lost); return f; }
    if (auto *c = dyn_cast<FPExtInst>(v)) return fpvalue(c->getOperand(0), depth + 1);
    if (auto *c = dyn_cast<FPTruncInst>(v)) return fpvalue(c->getOperand(0), depth + 1);
    if (auto *cb = dyn_cast<CallBase>(v)) if (auto *g = cb->getCalledFunction())
      if (is_fabs(g->getName()) && cb->arg_size() == 1)
        if (auto x = fpvalue(cb->getArgOperand(0), depth + 1)) { APFloat y = *x; y.clearSign(); return y; }
    return None;
  }
  // Successors that can be taken.
  void successors_of(const BasicBlock *bb, std::vector<const BasicBlock *> &out) {
    auto *t = bb->getTerminator();
    if (auto *br = dyn_cast<BranchInst>(t)) if (br->isConditional()) if (auto v = value(br->getCondition())) {
      out.push_back(br->getSuccessor(v->isNullValue() ? 1 : 0)); return;
    }
    if (auto *sw = dyn_cast<SwitchInst>(t)) if (auto v = value(sw->getCondition())) {
      auto *ci = ConstantInt::get(sw->getCondition()->getType()->getContext(), *v);
      out.push_back(sw->findCaseValue(ci)->getCaseSuccessor()); return;
    }
    for (auto *s : successors(bb)) out.push_back(s);
  }
};


// True when the module defines main: then it is taken to be the whole program, and the
// writers of an external global are all visible. Otherwise only internal globals are.
static bool closed_program = false;
// A value fixed at compile time: an integer literal, or strlen/wcslen of a constant string.
static Optional<APInt> constant_of(const Value *v) {
  if (auto *k = dyn_cast<ConstantInt>(v)) return k->getValue();
  if (auto *c = dyn_cast<CallBase>(v)) {
    auto *f = c->getCalledFunction();
    if (!f || !f->isDeclaration() || c->arg_size() != 1 || !c->getType()->isIntegerTy()) return None;
    if (f->getName() != "strlen" && f->getName() != "wcslen") return None;
    // The length in the routine's own units (strlen: bytes; wcslen: its parameter's element), counted on the
    // bytes of the constant from the argument's offset -- a wide literal measured by strlen is 1 or 0, not its
    // element count.
    const DataLayout &dl = c->getModule()->getDataLayout();
    APInt off(64, 0);
    auto *g = dyn_cast<GlobalVariable>(c->getArgOperand(0)->stripAndAccumulateConstantOffsets(dl, off, true)->stripPointerCasts());
    if (!g || !g->isConstant() || !g->hasDefinitiveInitializer() || off.isNegative()) return None;
    auto *cda = dyn_cast<ConstantDataSequential>(g->getInitializer());
    if (!cda) return None;
    uint64_t unit = 1;
    if (f->getName() == "wcslen") {
      auto *pt = dyn_cast<PointerType>(f->getFunctionType()->getParamType(0));
      if (!pt || !pt->getElementType()->isIntegerTy()) return None;
      unit = dl.getTypeAllocSize(pt->getElementType());
    }
    StringRef raw = cda->getRawDataValues();
    for (uint64_t k = off.getZExtValue(); k + unit <= raw.size(); k += unit) {
      bool zero = true; for (uint64_t b = 0; b < unit; ++b) zero = zero && raw[k + b] == 0;
      if (zero) return APInt(c->getType()->getIntegerBitWidth(), (k - off.getZExtValue()) / unit);
    }
    return None;
  }
  return None;
}

struct Range {
  bool ok = false;            // resolved
  bool input = false;         // some part comes from an input contract (or, in sink-condition queries, a free value)
  bool contract = false;      // some part comes from an actual input routine's contract (never a free value)
  bool bits = false;          // passed through bit manipulation (and/or/xor/shift)
  bool exact = false;         // every value of r can actually occur
  bool monotone = false;      // at least the extremes of r can actually occur
  ConstantRange r{1, true};
  // Bits an input can set freely (independently of everything else), and the input calls involved.
  APInt free{1, 0};
  std::set<const Value *> srcs;
};
static APInt set_size(const ConstantRange &c) {
  unsigned w = c.getBitWidth();
  if (c.isFullSet()) return APInt::getOneBitSet(w + 1, w);
  if (c.isEmptySet()) return APInt(w + 1, 0);
  return (c.getUpper() - c.getLower()).zext(w + 1);
}
static void free_bits_exact(Range &r) {
  if (r.free.getBitWidth() == r.r.getBitWidth() && r.free.isAllOnesValue()) { r.exact = r.monotone = true; r.r = ConstantRange(r.r.getBitWidth(), true); }
}
// Arithmetic that keeps the attainability of a range: x + c, x - c (no wrap) keep every value;
// x * c with c > 0 (no wrap) keeps the extremes.
static void attain(Range &out, const Range &a, const Range &b, Instruction::BinaryOps op, const ConstantRange &res) {
  out.exact = out.monotone = false;
  // c - x is a bijection: every value stays attainable; the extremes swap.
  if (op == Instruction::Sub && a.r.isSingleElement() && !b.r.isSingleElement()) {
    if (b.exact && b.r.isFullSet()) { out.exact = out.monotone = true; return; }
    bool ov = false; APInt c = *a.r.getSingleElement();
    c.ssub_ov(b.r.getSignedMin(), ov); if (!ov) c.ssub_ov(b.r.getSignedMax(), ov);
    if (!ov) { out.exact = b.exact; out.monotone = b.monotone; }
    return;
  }
  const Range *x = nullptr; bool other_const = false;
  if (b.r.isSingleElement()) { x = &a; other_const = true; } else if (a.r.isSingleElement() && op != Instruction::Sub) { x = &b; other_const = true; }
  if (!x || !other_const || !x->monotone) return;
  // x + c and x - c on a fully attainable full range are bijections of it.
  if ((op == Instruction::Add || op == Instruction::Sub) && x->exact && x->r.isFullSet()) { out.exact = out.monotone = true; return; }
  const APInt &c = (x == &a ? b.r : a.r).getSingleElement() ? *(x == &a ? b.r : a.r).getSingleElement() : APInt();
  bool ov = false;
  APInt lo = x->r.getSignedMin(), hi = x->r.getSignedMax();
  if (op == Instruction::Add) { lo.sadd_ov(c, ov); if (!ov) hi.sadd_ov(c, ov); if (!ov) { out.exact = x->exact; out.monotone = true; } }
  else if (op == Instruction::Sub) { lo.ssub_ov(c, ov); if (!ov) hi.ssub_ov(c, ov); if (!ov) { out.exact = x->exact; out.monotone = true; } }
  else if (op == Instruction::Mul && c.isStrictlyPositive()) {
    APInt l2 = lo.smul_ov(c, ov); bool ov2 = false; APInt h2 = hi.smul_ov(c, ov2);
    if (!ov && !ov2) { out.monotone = true; out.exact = x->exact && c.isOneValue(); }
    else if (!ov && x->monotone && !lo.isNegative()) {
      // Only the part that does not wrap: [lo*c, floor(MAX/c)*c] is attained at its ends.
      APInt top = APInt::getSignedMaxValue(c.getBitWidth()).sdiv(c);
      if (top.sgt(hi)) top = hi;
      out.r = ConstantRange::getNonEmpty(l2, top * c + 1);
      out.monotone = true; out.exact = false;
    }
  }
  (void)res;
}

struct Analysis {
  Module &m;
  const DataLayout &dl;
  Folder fold;
  std::map<const Function *, std::set<const BasicBlock *>> lives;
  const std::set<const BasicBlock *> &live(const Function *f) {
    auto it = lives.find(f);
    if (it != lives.end()) return it->second;
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> w{&f->getEntryBlock()};
    while (!w.empty()) { auto *bb = w.back(); w.pop_back(); if (!seen.insert(bb).second) continue;
      std::vector<const BasicBlock *> next; fold.successors_of(bb, next); for (auto *x : next) w.push_back(x); }
    return lives[f] = std::move(seen);
  }
  // Value of an internal global just before call q: a store of a constant to it earlier in q's
  // block with no call in between, the global not being address-taken.
  Optional<APInt> known_at(const CallBase *q, const GlobalVariable *g) {
    if (!q || (!g->hasLocalLinkage() && !closed_program)) return None;
    for (auto *u : g->users()) { if (isa<LoadInst>(u)) continue; if (auto *st = dyn_cast<StoreInst>(u)) if (st->getPointerOperand() == g) continue; return None; }
    for (auto *it = q->getPrevNode(); it; it = it->getPrevNode()) {
      if (auto *st = dyn_cast<StoreInst>(it)) {
        if (st->getPointerOperand()->stripPointerCasts() == g) { if (auto *ci = dyn_cast<ConstantInt>(st->getValueOperand())) return ci->getValue(); return None; }
        continue;
      }
      if (isa<CallBase>(it) && !isa<DbgInfoIntrinsic>(it)) return None;
    }
    return None;
  }
  // The entry branch of a function entered through call q, decided by such a flag: the taken successor.
  const BasicBlock *entry_decided(const BasicBlock *bb, const CallBase *q) {
    auto *br = dyn_cast<BranchInst>(bb->getTerminator());
    if (!q || !br || !br->isConditional() || bb != &bb->getParent()->getEntryBlock()) return nullptr;
    auto *cmp = dyn_cast<ICmpInst>(br->getCondition());
    const Value *x = cmp ? cmp->getOperand(0) : br->getCondition();
    const CastInst *cast = dyn_cast<CastInst>(x);
    if (cast) x = cast->getOperand(0);
    auto *load = dyn_cast<LoadInst>(x);
    if (!load || load->getParent() != bb) return nullptr;
    for (auto *it = load->getPrevNode(); it; it = it->getPrevNode())
      if ((isa<CallBase>(it) && !isa<DbgInfoIntrinsic>(it)) || isa<StoreInst>(it)) return nullptr;
    auto *g = dyn_cast<GlobalVariable>(load->getPointerOperand()->stripPointerCasts());
    if (!g) return nullptr;
    auto v = known_at(q, g);
    if (!v || v->getBitWidth() != load->getType()->getIntegerBitWidth()) return nullptr;
    APInt val = *v;
    if (cast) { unsigned w = cast->getType()->getIntegerBitWidth();
      if (isa<TruncInst>(cast)) val = val.trunc(w); else if (isa<ZExtInst>(cast)) val = val.zext(w); else if (isa<SExtInst>(cast)) val = val.sext(w); else return nullptr; }
    bool t;
    if (!cmp) t = !val.isNullValue();
    else {
      auto *k = dyn_cast<ConstantInt>(cmp->getOperand(1));
      if (!k || k->getValue().getBitWidth() != val.getBitWidth()) return nullptr;
      const APInt &r2 = k->getValue();
      switch (cmp->getPredicate()) {
      case ICmpInst::ICMP_EQ: t = val == r2; break; case ICmpInst::ICMP_NE: t = val != r2; break;
      case ICmpInst::ICMP_SGT: t = val.sgt(r2); break; case ICmpInst::ICMP_SLT: t = val.slt(r2); break;
      case ICmpInst::ICMP_UGT: t = val.ugt(r2); break; case ICmpInst::ICMP_ULT: t = val.ult(r2); break;
      default: return nullptr;
      }
    }
    return br->getSuccessor(t ? 0 : 1);
  }
  // Is instruction i reachable from its function's entry, given the call it was entered through?
  bool reachable_in(const Instruction *i, const CallBase *entering) {
    const Function *f = i->getFunction();
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> w{&f->getEntryBlock()};
    while (!w.empty()) {
      auto *bb = w.back(); w.pop_back();
      if (bb == i->getParent()) return true;
      if (!seen.insert(bb).second) continue;
      std::vector<const BasicBlock *> next; fold.successors_of(bb, next);
      for (auto *x : next) if (edge(bb, x, entering)) w.push_back(x);
    }
    return false;
  }
  // Is the edge pred -> succ taken in the decided CFG (and, for the entry, given the entering call)?
  std::map<std::pair<const Function *, const CallBase *>, std::set<const BasicBlock *>> ctx_live;
  // Blocks reachable from the entry given the call the function was entered through.
  const std::set<const BasicBlock *> &live_in(const Function *f, const CallBase *entering) {
    auto key = std::make_pair(f, entering);
    auto it = ctx_live.find(key);
    if (it != ctx_live.end()) return it->second;
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> w{&f->getEntryBlock()};
    while (!w.empty()) {
      auto *bb = w.back(); w.pop_back();
      if (!seen.insert(bb).second) continue;
      const BasicBlock *taken = entry_decided(bb, entering);
      std::vector<const BasicBlock *> next; fold.successors_of(bb, next);
      for (auto *x : next) if (!taken || x == taken) w.push_back(x);
    }
    return ctx_live[key] = std::move(seen);
  }
  bool edge(const BasicBlock *pred, const BasicBlock *succ, const CallBase *entering = nullptr) {
    if (auto *taken = entry_decided(pred, entering)) if (taken != succ) return false;
    if (!live_in(pred->getParent(), entering).count(pred)) return false;
    std::vector<const BasicBlock *> next; fold.successors_of(pred, next);
    for (auto *x : next) if (x == succ) return true;
    return false;
  }
  std::map<const Function *, std::vector<const CallBase *>> callers;
  std::map<const Function *, std::unique_ptr<DominatorTree>> doms;
  unsigned budget = 0;
  // Sink-condition queries only: values the analysis cannot resolve (a parameter outside the calling
  // context, the result of an unknown routine, memory it cannot follow) are free -- any value of their
  // type, narrowed by the guards that control the use. Never set for the standard findings.
  bool free_leaves = false;
  // Comparisons that narrowed a value during the last range query (the sanitizers of a suppressed check).
  std::vector<const Instruction *> guards_used;
  // Index queries only: a PHI incoming value that is a PHI already being resolved, with only PHIs in
  // between on the resolution stack, is a pure copy cycle -- it brings no value that the PHIs' other
  // incoming values do not -- and is skipped instead of failing the query. Values that only return
  // around such a cycle can be lost, so a query that skipped one (cut_cycle) is not used for a sanitizer.
  bool copy_cycles = false, cut_cycle = false;
  std::vector<const Value *> stack;
  Range leaf(const Value *v) {
    Range o; unsigned w = v->getType()->getIntegerBitWidth();
    o.ok = o.input = o.exact = o.monotone = true; o.r = ConstantRange(w, true); o.free = APInt::getAllOnesValue(w); o.srcs = {v};
    return o;
  }
  const Instruction *sink_cmp = nullptr;      // the comparison being judged is not a guard of itself
  struct FA { std::unique_ptr<DominatorTree> dt; std::unique_ptr<LoopInfo> li; std::unique_ptr<AssumptionCache> ac;
              std::unique_ptr<TargetLibraryInfoImpl> tlii; std::unique_ptr<TargetLibraryInfo> tli; std::unique_ptr<ScalarEvolution> se; };
  std::map<const Function *, FA> fas;
  FA &fa(const Function *cf) {
    auto &x = fas[cf];
    if (!x.se) {
      Function &f = *const_cast<Function *>(cf);
      x.dt.reset(new DominatorTree(f)); x.li.reset(new LoopInfo(*x.dt)); x.ac.reset(new AssumptionCache(f));
      x.tlii.reset(new TargetLibraryInfoImpl(Triple(m.getTargetTriple()))); x.tli.reset(new TargetLibraryInfo(*x.tlii));
      x.se.reset(new ScalarEvolution(f, *x.tli, *x.ac, *x.dt, *x.li));
    }
    return x;
  }
  // Does every path of the decided CFG from the entry to b pass a?  (b must be reachable)
  bool fdom(const Instruction *a, const Instruction *b) {
    if (a->getFunction() != b->getFunction()) return false;
    if (a->getParent() == b->getParent()) { for (auto *x = a->getNextNode(); x; x = x->getNextNode()) if (x == b) return true; return false; }
    if (!live(b->getFunction()).count(b->getParent())) return false;
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> w{&a->getFunction()->getEntryBlock()};
    while (!w.empty()) {
      auto *bb = w.back(); w.pop_back();
      if (bb == b->getParent()) return false;
      if (bb == a->getParent() || !seen.insert(bb).second) continue;
      std::vector<const BasicBlock *> next; fold.successors_of(bb, next); for (auto *x : next) w.push_back(x);
    }
    return true;
  }
  // No writer of the cell can run after 'from' (none is reachable from it).
  bool no_writer_after(const Value *cell, const Instruction *from) {
    std::set<const BasicBlock *> reach; std::vector<const BasicBlock *> w;
    for (auto *x : successors(from->getParent())) w.push_back(x);
    while (!w.empty()) { auto *bb = w.back(); w.pop_back(); if (!reach.insert(bb).second) continue; for (auto *x : successors(bb)) w.push_back(x); }
    for (auto *u : cell->users()) {
      auto *ui = dyn_cast<Instruction>(u);
      if (!ui) return false;
      bool writes = (isa<StoreInst>(ui) && cast<StoreInst>(ui)->getPointerOperand() == cell) || isa<CallBase>(ui);
      if (!writes) continue;
      if (ui->getFunction() != from->getFunction()) return false;
      if (reach.count(ui->getParent())) return false;
      if (ui->getParent() == from->getParent()) for (auto *x = from->getNextNode(); x; x = x->getNextNode()) if (x == ui) return false;
    }
    return true;
  }
  // Writers of a cell: stores into it and calls given its address.
  bool writers_before(const Value *cell, const Instruction *ld) {
    for (auto *u : cell->users()) {
      auto *ui = dyn_cast<Instruction>(u);
      if (!ui) return false;
      bool writes = (isa<StoreInst>(ui) && cast<StoreInst>(ui)->getPointerOperand() == cell) || isa<CallBase>(ui);
      if (!writes) continue;
      if (!live(ui->getFunction()).count(ui->getParent())) continue;      // a writer that cannot run
      if (ui->getFunction() != ld->getFunction() || !fdom(ui, ld)) return false;
    }
    return true;
  }
  DominatorTree &dom(const Function *f) {
    auto &t = doms[f];
    if (!t) t.reset(new DominatorTree(*const_cast<Function *>(f)));
    return *t;
  }

  // Is there positive evidence that the string at p can hold input? Its object is written by an
  // input routine, or by a copy from such a string; or p is the result of getenv. Anything else,
  // including strings loaded from memory or produced by unknown code, is not evidence.
  bool from_input_string(const Value *p, unsigned depth = 0) {
    if (depth > 4) return false;
    p = p->stripPointerCasts();
    while (auto *g = dyn_cast<GEPOperator>(p)) p = g->getPointerOperand()->stripPointerCasts();
    if (auto *gv = dyn_cast<GlobalVariable>(p)) return !gv->isConstant() && writes_input(gv, depth);
    if (auto *a = dyn_cast<Argument>(p)) {
      for (auto *q : callers[a->getParent()])
        if (a->getArgNo() < q->arg_size() && from_input_string(q->getArgOperand(a->getArgNo()), depth + 1)) return true;
      return false;
    }
    if (auto *c = dyn_cast<CallBase>(p)) {
      auto *f = callee(c);
      return f && f->isDeclaration() && (f->getName() == "getenv" || f->getName() == "_wgetenv" || f->getName() == "secure_getenv");
    }
    if (isa<AllocaInst>(p)) return writes_input(p, depth);
    return false;
  }
  // Does an input routine (or a copy from input) write into the object at p?
  bool writes_input(const Value *p, unsigned depth) {
    if (depth > 4) return false;
    static const std::set<std::string> copies = {"strcpy", "strncpy", "strcat", "strncat", "wcscpy", "wcsncpy", "wcscat", "wcsncat", "memcpy", "memmove"};
    static const std::set<std::string> inputs = {"fgets", "fgetws", "gets", "recv", "recvfrom", "read", "fread", "_read", "ReadFile"};
    std::vector<const Value *> work{p}; std::set<const Value *> seen;
    while (!work.empty()) {
      auto *x = work.back(); work.pop_back();
      if (!seen.insert(x).second) continue;
      for (auto *u : x->users()) {
        if (isa<BitCastInst>(u) || isa<GetElementPtrInst>(u)) { work.push_back(u); continue; }
        auto *c = dyn_cast<CallBase>(u);
        if (!c) continue;
        auto *f = callee(c);
        if (!f) continue;
        StringRef n = f->getName();
        if (inputs.count(n.str())) return true;
        if (auto *mt = dyn_cast<MemTransferInst>(c)) {
          if (mt->getRawDest() == x && from_input_string(mt->getRawSource(), depth + 1)) return true;
          continue;
        }
        if (copies.count(n.str()) && c->arg_size() >= 2) {
          if (c->getArgOperand(0) == x && from_input_string(c->getArgOperand(1), depth + 1)) return true;
          continue;
        }
        if (!f->isDeclaration() && !f->isVarArg())
          for (unsigned k = 0; k < c->arg_size() && k < f->arg_size(); ++k)
            if (c->getArgOperand(k) == x && writes_input(f->getArg(k), depth + 1)) return true;
      }
    }
    return false;
  }

  // Contract range of an input routine's integer result.
  Optional<ConstantRange> input_range(const CallBase *c) {
    auto *f = callee(c);
    if (!f || !f->isDeclaration() || !c->getType()->isIntegerTy()) return None;
    unsigned w = c->getType()->getIntegerBitWidth();
    StringRef n = f->getName();
    static const std::set<std::string> full = {"atoi", "atol", "atoll", "strtol", "strtoll", "strtoul", "strtoull", "_wtoi", "wcstol", "wcstoul"};
    if (full.count(n.str())) {
      if (c->arg_size() >= 1 && !from_input_string(c->getArgOperand(0))) return None;    // a fixed string: not input
      return ConstantRange(w, true);
    }
    if (n == "rand") {
      // glibc RAND_MAX; on Windows targets 32767.
      bool win = Triple(m.getTargetTriple()).isOSWindows();
      return ConstantRange(APInt(w, 0), APInt(w, win ? 32768 : 2147483648ULL));
    }
    return None;
  }
  // A cell written by a scanf-family %d-style conversion (any integer conversion: full range).
  bool scanned(const Value *cell) {
    for (auto *u : cell->users())
      if (auto *c = dyn_cast<CallBase>(u)) {
        auto *f = callee(c);
        if (!f) continue;
        StringRef n = f->getName();
        if (n.startswith("__isoc99_")) n = n.drop_front(9);     // glibc's C99 names of the scanf family
        bool from_string = n == "sscanf" || n == "swscanf";
        // only the conversion targets, after the stream / string and the format
        unsigned first = (n == "scanf" || n == "wscanf") ? 1 : 2;
        if (n == "fscanf" || n == "scanf" || n == "fwscanf" || n == "wscanf" || from_string)
          for (unsigned k = first; k < c->arg_size(); ++k) if (c->getArgOperand(k) == cell) {
            if (from_string && !from_input_string(c->getArgOperand(0))) return false;
            return true;
          }
      }
    return false;
  }

  // Comparisons controlling 'at' with x (or a cast of x) against a constant: intersect.
  // Returns false if x (or a cast) is compared with a non-constant anywhere in the function.
  bool guard(const Value *x, const Instruction *at, ConstantRange &r) {
    const Function *f = at->getFunction();
    DominatorTree &dt = dom(f);
    // x and its casts / narrowings in this function.
    std::vector<const Value *> names{x};
    for (size_t k = 0; k < names.size() && k < 16; ++k)
      for (auto *u : names[k]->users()) if (auto *c = dyn_cast<CastInst>(u)) if (c->getFunction() == f && c->getType()->isIntegerTy()) names.push_back(c);
    if (auto *c = dyn_cast<CastInst>(x)) names.push_back(c->getOperand(0));
    // Another load of the same cell sees the same value when every writer of the cell precedes both.
    if (auto *ld = dyn_cast<LoadInst>(x)) {
      const Value *cell = ld->getPointerOperand();
      DominatorTree &dt0 = dom(f);
      if (isa<AllocaInst>(cell) || isa<GlobalVariable>(cell))
        for (auto *u : cell->users()) if (auto *l2 = dyn_cast<LoadInst>(u)) {
          if (l2 == ld) continue;
          bool same = l2->getType() == ld->getType() && l2->getFunction() == f &&
                      ((writers_before(cell, ld) && writers_before(cell, l2)) ||
                       (dt0.dominates(l2, ld) && no_writer_after(cell, l2)));
          if (same) {
            names.push_back(l2);
            for (auto *cu : l2->users()) if (auto *c = dyn_cast<CastInst>(cu)) if (c->getType()->isIntegerTy()) names.push_back(c);
            continue;
          }
          // Another read of the cell that is tested, but not provably the same value: a guard may be hidden.
          std::vector<const Value *> tested{l2};
          for (auto *cu : l2->users()) if (isa<CastInst>(cu)) tested.push_back(cu);
          for (auto *t : tested) for (auto *tu : t->users()) if (isa<ICmpInst>(tu) || isa<SwitchInst>(tu)) {
            if (cast<Instruction>(tu)->getFunction() == f && !test_reaches(cast<Instruction>(tu), at)) continue;   // decides nothing before at
            return false;
          }
        }
      // The same cell read through another address computation (a field or element of a local or global object,
      // a GEP of its own): a test of such a read may be a guard of this one too.
      APInt off(64, 0);
      const Value *base = cell->stripAndAccumulateConstantOffsets(dl, off, true);
      if (base != cell && (isa<AllocaInst>(base) || isa<GlobalVariable>(base)))
        for (auto &bb : *f) for (auto &ins : bb) if (auto *l2 = dyn_cast<LoadInst>(&ins)) {
          if (l2 == ld || l2->getPointerOperand() == cell) continue;
          APInt o2(64, 0);
          if (l2->getPointerOperand()->stripAndAccumulateConstantOffsets(dl, o2, true) != base || o2 != off) continue;
          std::vector<const Value *> tested{l2};
          for (auto *cu : l2->users()) if (isa<CastInst>(cu)) tested.push_back(cu);
          // only a test that can guard 'at': a branch edge of it dominates 'at', or it is used other than by a branch
          for (auto *t : tested) for (auto *tu : t->users()) {
            if (isa<SwitchInst>(tu)) return false;
            auto *tc = dyn_cast<ICmpInst>(tu);
            if (!tc) continue;
            for (auto *bu : tc->users()) {
              auto *br = dyn_cast<BranchInst>(bu);
              if (!br || !br->isConditional()) return false;
              for (unsigned s = 0; s < 2; ++s)
                if (dt.dominates(BasicBlockEdge(br->getParent(), br->getSuccessor(s)), at->getParent())) return false;
            }
          }
        }
    }
    for (auto *v : names) {
      unsigned vw = v->getType()->getIntegerBitWidth();
      for (auto *u : v->users()) {
        if (isa<SwitchInst>(u)) return false;
        auto *cmp = dyn_cast<ICmpInst>(u);
        if (!cmp || cmp->getFunction() != f || cmp == sink_cmp) continue;
        bool left = cmp->getOperand(0) == v;
        auto kv = constant_of(cmp->getOperand(left ? 1 : 0));
        if (!kv || kv->getBitWidth() != vw) {
          // An unmodelled relation on the value: it may guard 'at' unless every use of the comparison is a branch
          // none of whose edges dominates 'at' (a test after the use, e.g. a loop over the allocated elements).
          bool controls = false;
          for (auto *cu : cmp->users()) {
            auto *br = dyn_cast<BranchInst>(cu);
            if (!br || !br->isConditional()) { controls = true; break; }
            for (unsigned s = 0; s < 2 && !controls; ++s)
              if (dt.dominates(BasicBlockEdge(br->getParent(), br->getSuccessor(s)), at->getParent())) controls = true;
            // a branch in the block of 'at' itself, or one that 'at' does not follow, is not a guard of it
          }
          if (controls) return false;
          continue;
        }
        auto pred = left ? cmp->getPredicate() : cmp->getSwappedPredicate();
        for (auto *cu : cmp->users()) {
          auto *br = dyn_cast<BranchInst>(cu);
          if (!br) {
            // A comparison combined with others (&&, &, select) is not modelled.
            if (isa<BinaryOperator>(cu) || isa<SelectInst>(cu) || isa<PHINode>(cu) || isa<ZExtInst>(cu)) return false;
            continue;
          }
          if (!br->isConditional() || br->getSuccessor(0) == br->getSuccessor(1)) continue;
          if (!live(f).count(br->getParent())) continue;
          for (unsigned s = 0; s < 2; ++s) {
            BasicBlockEdge e(br->getParent(), br->getSuccessor(s));
            if (!dt.dominates(e, at->getParent())) continue;
            auto region = ConstantRange::makeExactICmpRegion(s == 0 ? pred : CmpInst::getInversePredicate(pred), *kv);
            guards_used.push_back(cmp);
            // Region is over v's width; map it to x's width.
            unsigned xw = x->getType()->getIntegerBitWidth();
            if (vw == xw) r = r.intersectWith(region);
            else if (vw < xw) {
              // v = trunc(x) or x = ext(v): only the ext case is exact.
              if (auto *c = dyn_cast<CastInst>(x); c && c->getOperand(0) == v)
                r = r.intersectWith(isa<SExtInst>(c) ? region.signExtend(xw) : isa<ZExtInst>(c) ? region.zeroExtend(xw) : ConstantRange(xw, true));
            } else {
              if (auto *c = dyn_cast<CastInst>(v); c && c->getOperand(0) == x && (isa<SExtInst>(c) || isa<ZExtInst>(c))) {
                // x is in S iff ext(x) is in region: intersect with the image of the extension, then narrow.
                ConstantRange image = isa<SExtInst>(c) ? ConstantRange(xw, true).signExtend(vw) : ConstantRange(xw, true).zeroExtend(vw);
                r = r.intersectWith(region.intersectWith(image).truncate(xw));
              }
            }
          }
        }
      }
    }
    return true;
  }

  static bool fp_compared(const Value *v, unsigned depth = 0) {
    if (depth > 4) return false;
    for (auto *u : v->users()) {
      if (isa<FCmpInst>(u)) return true;
      if (isa<CastInst>(u) && fp_compared(u, depth + 1)) return true;
      if (auto *cc = dyn_cast<CallBase>(u)) if (auto *g = callee(cc))
        if (is_fabs(g->getName()) && fp_compared(cc, depth + 1)) return true;
    }
    return false;
  }
  // Can floating value v be 0.0?  ok=false when unresolved or when an fp comparison touches it.
  struct FZ { bool ok = false, zero = false, input = false, anyfp = false; };   // anyfp: any double a string-to-number routine can produce
  FZ fzero(const Value *v, const Instruction *at, const Chain &chain, unsigned depth, std::set<const Value *> &open) {
    FZ out;
    if (auto *c = dyn_cast<ConstantFP>(v)) { out.ok = true; out.zero = c->isZero(); return out; }
    if (!budget || !open.insert(v).second) return out;
    --budget;
    struct Pop { std::set<const Value *> &o; const Value *v; ~Pop() { o.erase(v); } } pop{open, v};
    // Any fp comparison of the value, through conversions and fabs: guards are not modelled.
    if (fp_compared(v)) return out;
    if (auto *a = dyn_cast<Argument>(v)) {
      if (depth >= chain.size() || a->getParent() != callee(chain[depth])) return out;
      return fzero(chain[depth]->getArgOperand(a->getArgNo()), chain[depth], chain, depth + 1, open);
    }
    if (auto *cast = dyn_cast<CastInst>(v)) {
      const Value *src = cast->getOperand(0);
      if (src->getType()->isFloatingPointTy()) return fzero(src, cast, chain, depth, open);
      if (isa<SIToFPInst>(cast) || isa<UIToFPInst>(cast)) {
        Range r = range(src, cast, chain, depth, open);
        if (!r.ok) return out;
        out.ok = true; out.input = r.input; out.zero = r.exact && r.r.contains(APInt(r.r.getBitWidth(), 0)); return out;
      }
      return out;
    }
    if (auto *c = dyn_cast<CallBase>(v)) {
      auto *g = callee(c);
      if (!g || !g->isDeclaration()) return out;
      StringRef n = g->getName();
      if (n == "atof" || n == "strtod" || n == "strtof" || n == "strtold" || n == "wcstod" || n == "_wtof") { out.ok = out.zero = out.input = out.anyfp = true; }
      // sqrt of such a value: NaN for a negative one, any non-negative value otherwise
      if ((n == "sqrt" || n == "sqrtf" || n == "sqrtl") && c->arg_size() == 1) { FZ a = fzero(c->getArgOperand(0), c, chain, depth, open); if (a.ok && a.anyfp) { out.ok = out.input = out.anyfp = true; out.zero = a.zero; } }
      return out;
    }
    if (auto *phi = dyn_cast<PHINode>(v)) {
      bool any = false;
      const Loop *entry_dead = nullptr;
      {
        FA &x = fa(phi->getFunction());
        const Loop *L = x.li->getLoopFor(phi->getParent());
        if (L && L->getHeader() == phi->getParent() && at && !L->contains(at->getParent())) {
          SmallVector<BasicBlock *, 4> exits; L->getExitingBlocks(exits);
          auto *btc = dyn_cast<SCEVConstant>(x.se->getBackedgeTakenCount(L));
          if (exits.size() == 1 && exits[0] == L->getHeader() && btc && !btc->getAPInt().isNullValue()) entry_dead = L;
        }
      }
      for (auto &in : phi->incoming_values()) {
        if (!edge(phi->getIncomingBlock(in), phi->getParent())) continue;
        if (entry_dead && !entry_dead->contains(phi->getIncomingBlock(in))) continue;
        FZ one = fzero(in.get(), phi->getIncomingBlock(in)->getTerminator(), chain, depth, open);
        if (!one.ok) return FZ{};
        out.zero |= one.zero; out.input |= one.input; out.anyfp |= one.anyfp; any = true;
      }
      out.ok = any; return out;
    }
    if (auto *l = dyn_cast<LoadInst>(v)) {
      const Value *cellp = l->getPointerOperand()->stripPointerCasts();
      if (!isa<AllocaInst>(cellp)) return out;
      bool any = false;
      for (auto *u : cellp->users()) {
        if (isa<LoadInst>(u)) { if (fp_compared(u)) return FZ{}; continue; }
        if (auto *st = dyn_cast<StoreInst>(u)) {
          if (st->getPointerOperand() != cellp) return FZ{};
          FZ one = fzero(st->getValueOperand(), st, Chain{}, 0, open);
          if (!one.ok) return FZ{};
          out.zero |= one.zero; out.input |= one.input; out.anyfp |= one.anyfp; any = true; continue;
        }
        if (isa<CallBase>(u) && scanned(cellp)) { out.zero = out.input = out.anyfp = true; any = true; continue; }
        if (auto *ii = dyn_cast<IntrinsicInst>(u)) { auto id = ii->getIntrinsicID(); if (id == Intrinsic::lifetime_start || id == Intrinsic::lifetime_end) continue; }
        if (isa<BitCastInst>(u)) continue;
        return FZ{};
      }
      out.ok = any; return out;
    }
    return out;
  }

  // The condition of edge pred -> succ, when it compares x (or a cast of x) with a constant.
  void edge_guard(const Value *x, const BasicBlock *pred, const BasicBlock *succ, ConstantRange &r) {
    auto *br = dyn_cast<BranchInst>(pred->getTerminator());
    if (!br || !br->isConditional() || br->getSuccessor(0) == br->getSuccessor(1)) return;
    auto *cmp = dyn_cast<ICmpInst>(br->getCondition());
    if (!cmp) return;
    unsigned s = br->getSuccessor(0) == succ ? 0 : 1;
    for (unsigned side = 0; side < 2; ++side) {
      const Value *v = cmp->getOperand(side);
      auto *k = dyn_cast<ConstantInt>(cmp->getOperand(1 - side));
      if (!k) continue;
      auto pred_ = side == 0 ? cmp->getPredicate() : cmp->getSwappedPredicate();
      auto region = ConstantRange::makeExactICmpRegion(s == 0 ? pred_ : CmpInst::getInversePredicate(pred_), k->getValue());
      unsigned xw = x->getType()->getIntegerBitWidth(), vw = v->getType()->getIntegerBitWidth();
      if (v == x && vw == xw) { r = r.intersectWith(region); guards_used.push_back(cmp); }
      else if (auto *c = dyn_cast<CastInst>(v)) if (c->getOperand(0) == x && (isa<SExtInst>(c) || isa<ZExtInst>(c))) {
        guards_used.push_back(cmp);
        ConstantRange image = isa<SExtInst>(c) ? ConstantRange(xw, true).signExtend(vw) : ConstantRange(xw, true).zeroExtend(vw);
        r = r.intersectWith(region.intersectWith(image).truncate(xw));
      }
    }
  }

  Range join(Range a, const Range &b) {
    if (!a.ok) return b;
    if (!b.ok) return a;
    // The union is attainable when one side attains all of it on its own, or when both sides do and
    // their union has no gap (the hull of two disjoint intervals holds values neither produces).
    ConstantRange u = a.r.unionWith(b.r);
    APInt su = set_size(u), sa = set_size(a.r), sb = set_size(b.r), si = set_size(a.r.intersectWith(b.r));
    bool gapless = su.ule(sa + sb - si);
    bool ea = a.exact && a.r.contains(b.r), eb = b.exact && b.r.contains(a.r);
    bool ma = a.monotone && a.r.contains(b.r), mb = b.monotone && b.r.contains(a.r);
    a.exact = (a.exact && b.exact && gapless) || ea || eb;
    a.monotone = (a.monotone && b.monotone) || ma || mb;
    a.r = u; a.input |= b.input; a.contract |= b.contract; a.bits |= b.bits;
    if (a.free.getBitWidth() == b.free.getBitWidth()) a.free &= b.free; else a.free = APInt(a.r.getBitWidth(), 0);
    a.srcs.insert(b.srcs.begin(), b.srcs.end());
    return a;
  }

  // Range of integer value v used at 'at' in calling context 'chain' (frames from depth on).
  Range range(const Value *v, const Instruction *at, const Chain &chain, unsigned depth, std::set<const Value *> &open) {
    Range out;
    bool leafp = leaf_pos; leaf_pos = false;       // v is a definition (incoming, arm, stored, returned, argument) of the value
    if (!v->getType()->isIntegerTy()) return out;
    unsigned w = v->getType()->getIntegerBitWidth();
    if (only && leafp && isa<ConstantInt>(v)) return nothing(w);
    if (auto *c = dyn_cast<ConstantInt>(v)) { out.ok = out.exact = out.monotone = true; out.r = ConstantRange(c->getValue()); return out; }
    if (isa<UndefValue>(v)) return out;
    if (!budget || !open.insert(v).second) return out;
    --budget;
    stack.push_back(v);
    struct Pop { std::set<const Value *> &o; std::vector<const Value *> &s; const Value *v; ~Pop() { o.erase(v); s.pop_back(); } } pop{open, stack, v};
    if (auto *a = dyn_cast<Argument>(v)) {
      if (depth >= chain.size() || a->getParent() != callee(chain[depth])) { if (!free_leaves || depth < chain.size()) return out; out = leaf(a); }
      else { leaf_pos = true; out = range(chain[depth]->getArgOperand(a->getArgNo()), chain[depth], chain, depth + 1, open); }
    } else if (auto *c = dyn_cast<CallBase>(v)) {
      if (auto k = constant_of(c)) {                         // strlen / wcslen of a constant string
        if (only && leafp) return nothing(w);
        out.ok = out.exact = out.monotone = true; out.r = ConstantRange(*k); return out;
      }
      if (auto ir = input_range(c)) {
        if (only && !only_srcs.count(c)) return nothing(w);
        out.ok = true; out.input = true; out.contract = true; out.exact = out.monotone = true; out.r = *ir; out.srcs = {c};
        // Free bits: all of them for a full contract range, the low bits for [0, 2^k).
        APInt up = ir->getUpper();
        out.free = ir->isFullSet() ? APInt::getAllOnesValue(w) : (ir->getLower().isNullValue() && up.isPowerOf2() ? up - 1 : APInt(w, 0));
      }
      else {
        auto *f = callee(c);
        if (!f || f->isDeclaration() || f->isVarArg() || c->arg_size() != f->arg_size()) { if (!free_leaves) return out; out = leaf(c); }
        else {
          Chain inside{c};
          inside.insert(inside.end(), chain.begin() + std::min<size_t>(depth, chain.size()), chain.end());
          bool any = false;
          for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
            if (!r->getReturnValue()) return Range{};
            leaf_pos = true; Range one = range(r->getReturnValue(), r, inside, 0, open);
            if (!one.ok) { if (!free_leaves) return Range{}; one = leaf(c); }
            out = join(out, one); any = true;
          }
          if (!any) { if (!free_leaves) return Range{}; out = leaf(c); }
        }
      }
    } else if (auto *phi = dyn_cast<PHINode>(v)) {
      // Seen after a loop that runs a constant number (>= 1) of times and exits only at its header,
      // a header PHI holds the value of the last iteration, never its entry value.
      const Loop *entry_dead = nullptr;
      {
        FA &x = fa(phi->getFunction());
        const Loop *L = x.li->getLoopFor(phi->getParent());
        if (L && L->getHeader() == phi->getParent() && at && !L->contains(at->getParent())) {
          SmallVector<BasicBlock *, 4> exits; L->getExitingBlocks(exits);
          auto *btc = dyn_cast<SCEVConstant>(x.se->getBackedgeTakenCount(L));
          if (exits.size() == 1 && exits[0] == L->getHeader() && btc && !btc->getAPInt().isNullValue()) entry_dead = L;
        }
      }
      const CallBase *entering = depth < chain.size() && callee(chain[depth]) == phi->getFunction() ? chain[depth] : nullptr;
      bool empty_seen = false;
      for (auto &in : phi->incoming_values()) {
        auto *pred = phi->getIncomingBlock(in);
        if (!edge(pred, phi->getParent(), entering)) continue;  // value from a path that cannot run
        if (entry_dead && !entry_dead->contains(pred)) continue;
        if (copy_cycles) if (auto *ip = dyn_cast<PHINode>(in.get())) if (open.count(ip)) {
          auto top = std::find(stack.rbegin(), stack.rend(), (const Value *)ip);
          bool pure = top != stack.rend();
          for (auto it = stack.rbegin(); pure && it != top; ++it) pure = isa<PHINode>(*it);
          if (pure) { cut_cycle = true; continue; }
        }
        leaf_pos = true; Range one = range(in.get(), pred->getTerminator(), chain, depth, open);
        if (!one.ok) return Range{};
        if (in.get()->getType()->isIntegerTy()) edge_guard(in.get(), pred, phi->getParent(), one.r);
        if (one.r.isEmptySet()) { empty_seen = true; continue; }
        out = join(out, one);
      }
      if (!out.ok && empty_seen && only) out = nothing(w);   // every definition skipped (constants, other routines)
    } else if (auto *s = dyn_cast<SelectInst>(v)) {
      // select(overflow flag of x op y, ..., result): drop the arm the operand ranges make impossible.
      if (auto *ev = dyn_cast<ExtractValueInst>(s->getCondition()))
        if (auto *ii = dyn_cast<IntrinsicInst>(ev->getAggregateOperand()))
          if (ev->getNumIndices() == 1 && ev->getIndices()[0] == 1 && ii->getIntrinsicID() == Intrinsic::umul_with_overflow) {
            Range a = range(ii->getArgOperand(0), ii, chain, depth, open), b = range(ii->getArgOperand(1), ii, chain, depth, open);
            if (a.ok && b.ok && a.r.unsignedMulMayOverflow(b.r) == ConstantRange::OverflowResult::NeverOverflows)
              { leaf_pos = true; return range(s->getFalseValue(), s, chain, depth, open); }
          }
      leaf_pos = true; Range a = range(s->getTrueValue(), s, chain, depth, open);
      leaf_pos = true; Range b = range(s->getFalseValue(), s, chain, depth, open);
      if (!a.ok || !b.ok) return Range{};
      out = join(a, b);
    } else if (auto *cast = dyn_cast<CastInst>(v)) {
      if (!cast->getOperand(0)->getType()->isIntegerTy()) return out;
      Range a = range(cast->getOperand(0), cast, chain, depth, open);
      if (!a.ok) return Range{};
      out = a; out.r = a.r.castOp(cast->getOpcode(), w);
      if (a.free.getBitWidth() == a.r.getBitWidth()) out.free = isa<TruncInst>(cast) ? a.free.trunc(w) : a.free.zextOrTrunc(w);
      else out.free = APInt(w, 0);
      // A narrowing that wraps keeps every value only as a set, not its extremes.
      if (isa<TruncInst>(cast)) {
        ConstantRange back = out.r.sextOrTrunc(a.r.getBitWidth());
        if (!a.r.isFullSet() && !back.contains(a.r)) out.monotone = false;
      }
    } else if (auto *bo = dyn_cast<BinaryOperator>(v)) {
      Range a = range(bo->getOperand(0), bo, chain, depth, open), b = range(bo->getOperand(1), bo, chain, depth, open);
      if (!a.ok || !b.ok) return Range{};
      out.ok = true; out.input = a.input || b.input; out.contract = a.contract || b.contract; out.bits = a.bits || b.bits;
      auto op = bo->getOpcode();
      // A right shift is how a byte is extracted deliberately; other bit operations keep the claim.
      out.bits = op == Instruction::LShr || op == Instruction::AShr ||
                 (op == Instruction::And && (isa<ConstantInt>(bo->getOperand(0)) || isa<ConstantInt>(bo->getOperand(1))));
      out.r = a.r.binaryOp(op, b.r);
      attain(out, a, b, op, out.r);
      out.srcs = a.srcs; out.srcs.insert(b.srcs.begin(), b.srcs.end());
      out.free = APInt(w, 0);
      bool independent = true;
      for (auto *x : a.srcs) if (b.srcs.count(x)) independent = false;
      bool fa = a.free.getBitWidth() == w, fb = b.free.getBitWidth() == w;
      if (op == Instruction::Shl && fa && b.r.isSingleElement() && b.r.getSingleElement()->ult(w))
        out.free = a.free.shl(b.r.getSingleElement()->getZExtValue());
      else if ((op == Instruction::Xor || op == Instruction::Or) && fa && fb && independent)
        out.free = a.free | b.free;
      else if (op == Instruction::And && fa && b.r.isSingleElement()) out.free = a.free & *b.r.getSingleElement();
      free_bits_exact(out);
    } else if (auto *ev = dyn_cast<ExtractValueInst>(v)) {
      // The value of an arithmetic-with-overflow intrinsic (the wrapped result).
      auto *ii = dyn_cast<IntrinsicInst>(ev->getAggregateOperand());
      if (!ii || ev->getNumIndices() != 1 || ev->getIndices()[0] != 0) return out;
      Instruction::BinaryOps op;
      switch (ii->getIntrinsicID()) {
      case Intrinsic::umul_with_overflow: case Intrinsic::smul_with_overflow: op = Instruction::Mul; break;
      case Intrinsic::uadd_with_overflow: case Intrinsic::sadd_with_overflow: op = Instruction::Add; break;
      case Intrinsic::usub_with_overflow: case Intrinsic::ssub_with_overflow: op = Instruction::Sub; break;
      default: return out;
      }
      Range a = range(ii->getArgOperand(0), ii, chain, depth, open), b = range(ii->getArgOperand(1), ii, chain, depth, open);
      if (!a.ok || !b.ok) return Range{};
      out.ok = true; out.input = a.input || b.input; out.contract = a.contract || b.contract; out.r = a.r.binaryOp(op, b.r);
      attain(out, a, b, op, out.r);
    } else if (auto *l = dyn_cast<LoadInst>(v)) {
      out = cell(l, chain, depth, open);
      if (!out.ok && free_leaves) out = leaf(l);
    } else return out;
    if (!out.ok) return out;
    // Value guards in this frame, at the point of use.
    if (at && at->getFunction() == (isa<Instruction>(v) ? cast<Instruction>(v)->getFunction() : isa<Argument>(v) ? cast<Argument>(v)->getParent() : at->getFunction()))
      if (!guard(v, at, out.r)) return Range{};
    return out;
  }

  // Writers of a cell, as positions in the function that owns them: a store into it, a
  // scanf-family call given its address, or a call of a defined function that stores through
  // the parameter it is given. 'value' resolves what the writer puts there.
  struct Writer { const Instruction *at; const StoreInst *store = nullptr; const CallBase *scan = nullptr;
                  const CallBase *call = nullptr; const StoreInst *inner = nullptr; };
  bool writers_of(const Value *base, std::vector<Writer> &out) {
    std::vector<const Value *> work{base}; std::set<const Value *> seen;
    while (!work.empty()) {
      auto *x = work.back(); work.pop_back();
      if (!seen.insert(x).second) continue;
      for (auto *u : x->users()) {
        if (isa<LoadInst>(u) || isa<ICmpInst>(u)) continue;
        if (auto *s = dyn_cast<StoreInst>(u)) { if (s->getValueOperand() == x) return false; out.push_back({s, s}); continue; }
        if (isa<BitCastInst>(u)) { work.push_back(u); continue; }
        if (auto *g = dyn_cast<GEPOperator>(u)) { if (g->hasAllZeroIndices()) { work.push_back(u); continue; } return false; }
        if (auto *ii = dyn_cast<IntrinsicInst>(u)) {
          auto id = ii->getIntrinsicID();
          if (id == Intrinsic::lifetime_start || id == Intrinsic::lifetime_end || id == Intrinsic::dbg_declare) continue;
          return false;
        }
        if (auto *c = dyn_cast<CallBase>(u)) {
          if (scanned(x)) { Writer w; w.at = c; w.scan = c; out.push_back(w); continue; }
          auto *f = callee(c);
          if (!f || f->isDeclaration()) return false;
          for (unsigned k = 0; k < c->arg_size(); ++k) if (c->getArgOperand(k) == x) {
            if (k >= f->arg_size()) return false;                     // passed through '...'
            for (auto *pu : f->getArg(k)->users()) {
              if (isa<LoadInst>(pu)) continue;
              if (auto *st = dyn_cast<StoreInst>(pu); st && st->getPointerOperand() == f->getArg(k) && st->getValueOperand() != f->getArg(k)) {
                Writer w; w.at = c; w.call = c; w.inner = st; out.push_back(w); continue;
              }
              return false;
            }
          }
          continue;
        }
        return false;
      }
    }
    return true;
  }
  // Does writer position w reach point p in their function without passing another writer?
  bool reaches_unkilled(const Instruction *w, const Instruction *p, const std::set<const Instruction *> &kills) {
    const BasicBlock *wb = w->getParent();
    for (auto *x = w->getNextNode(); x; x = x->getNextNode()) {
      if (x == p) return true;
      if (kills.count(x)) return false;
    }
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work;
    for (auto *s2 : successors(wb)) work.push_back(s2);
    while (!work.empty()) {
      auto *bb = work.back(); work.pop_back();
      if (!seen.insert(bb).second) continue;
      if (!live(bb->getParent()).count(bb)) continue;
      bool killed = false;
      for (auto &x : *bb) {
        if (&x == p) return true;
        if (kills.count(&x)) { killed = true; break; }
      }
      if (killed) continue;
      for (auto *s2 : successors(bb)) work.push_back(s2);
    }
    return false;
  }
  // Is p reachable from its function's entry without passing a writer?
  bool entry_reaches(const Instruction *p, const std::set<const Instruction *> &kills) {
    const Function *f = p->getFunction();
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work{&f->getEntryBlock()};
    while (!work.empty()) {
      auto *bb = work.back(); work.pop_back();
      if (!seen.insert(bb).second) continue;
      bool killed = false;
      for (auto &x : *bb) { if (&x == p) return true; if (kills.count(&x)) { killed = true; break; } }
      if (killed) continue;
      for (auto *s2 : successors(bb)) work.push_back(s2);
    }
    return false;
  }

  // The value read by l: only the writers that reach the point of the read (flow-sensitive).
  Range cell(const LoadInst *l, const Chain &chain, unsigned depth, std::set<const Value *> &open) {
    Range out;
    if (l->isVolatile() || !l->getType()->isIntegerTy()) return out;
    const Value *p = l->getPointerOperand()->stripPointerCasts();
    unsigned d = depth;
    while (auto *a = dyn_cast<Argument>(p)) {
      if (d >= chain.size() || a->getParent() != callee(chain[d])) return out;
      p = chain[d]->getArgOperand(a->getArgNo())->stripPointerCasts(); ++d;
    }
    const Value *base = p;
    if (!isa<AllocaInst>(base) && !isa<GlobalVariable>(base)) return out;
    auto *gv = dyn_cast<GlobalVariable>(base);
    if (gv && (!gv->hasDefinitiveInitializer() || gv->isThreadLocal() || (!gv->hasLocalLinkage() && !gv->isConstant() && !closed_program))) return out;
    std::vector<Writer> ws;
    if (!writers_of(base, ws)) return out;
    // The frame owning the writers, and the point in it where the read happens.
    const Function *owner = nullptr;
    for (auto &w : ws) { if (!owner) owner = w.at->getFunction(); else if (owner != w.at->getFunction()) return out; }
    if (isa<AllocaInst>(base)) owner = cast<AllocaInst>(base)->getFunction();
    const Instruction *point = nullptr;
    if (!owner || owner == l->getFunction()) point = l;
    else for (unsigned k = depth; k < chain.size(); ++k) if (chain[k]->getFunction() == owner) { point = chain[k]; break; }
    if (!point) return out;                                   // writers in a frame we cannot order against the read
    std::set<const Instruction *> kills; for (auto &w : ws) kills.insert(w.at);
    unsigned width = l->getType()->getIntegerBitWidth();
    bool any = false;
    for (auto &w : ws) {
      if (!reaches_unkilled(w.at, point, kills)) continue;
      Range one;
      if (w.scan && only && !only_srcs.count(w.scan)) one = nothing(width);
      else if (w.scan) { one.ok = true; one.input = true; one.contract = true; one.exact = one.monotone = true; one.r = ConstantRange(width, true);
                    one.free = APInt::getAllOnesValue(width); one.srcs = {w.scan}; }
      else if (w.store) {
        if (w.store->getValueOperand()->getType() != l->getType()) return Range{};
        leaf_pos = true; one = range(w.store->getValueOperand(), w.store, Chain{}, 0, open);
        if (!one.ok) {
          auto &qs = callers[w.store->getFunction()];
          if (qs.empty()) return Range{};
          for (auto *q : qs) { leaf_pos = true; Range r1 = range(w.store->getValueOperand(), w.store, Chain{q}, 0, open); if (!r1.ok) return Range{}; one = join(one, r1); }
        }
      } else if (w.call) {
        if (w.inner->getValueOperand()->getType() != l->getType()) return Range{};
        leaf_pos = true; one = range(w.inner->getValueOperand(), w.inner, Chain{w.call}, 0, open);
      }
      if (!one.ok) return Range{};
      out = join(out, one); any = true;
    }
    if (entry_reaches(point, kills)) {
      if (!gv) return Range{};                                // an uninitialised local: no claim
      auto *ci = dyn_cast<ConstantInt>(gv->getInitializer());
      if (!ci || ci->getType() != l->getType()) return Range{};
      if (only) { out = join(out, nothing(width)); any = true; }
      else { Range i0; i0.ok = i0.exact = i0.monotone = true; i0.r = ConstantRange(ci->getValue()); out = join(out, i0); any = true; }
    }
    return any ? out : Range{};
  }
#include "typed_range_cr.inc"
};

// --sink-condition FILE LINE module.bc: for the calls on FILE:LINE, can an addition, subtraction,
// multiplication or shift that feeds one of their integer arguments wrap, when every value the
// analysis cannot resolve is free (any value of its type, narrowed by the guards that control it)?
static int sink_condition(const char *file, unsigned line, const char *path) {
  LLVMContext ctx; SMDiagnostic err;
  auto mod = parseIRFile(path, err, ctx);
  if (!mod) { err.print("typed-intconv", errs()); return 2; }
  closed_program = false;
  Analysis A{*mod, mod->getDataLayout(), Folder{}, {}, {}, {}, {}, 0};
  A.fold.closed = false; A.free_leaves = true;
  for (auto &f : *mod) for (auto &b : f) for (auto &i : b)
    if (auto *c = dyn_cast<CallBase>(&i)) if (auto *dest = callee(c))
      if (!dest->isDeclaration() && dest != &f && !pos(i).empty() && c->arg_size() == dest->arg_size()) A.callers[dest].push_back(c);
  // Memory locations by field: a global, or (struct type, constant index path) of a GEP from any base.
  // The values stored to a location are where a load of it may come from (a may-link, for discovery only).
  auto location = [&](const Value *p) -> std::string {
    p = p->stripPointerCasts();
    if (auto *g = dyn_cast<GlobalVariable>(p)) return "g:" + g->getName().str();
    if (auto *gep = dyn_cast<GEPOperator>(p)) {
      if (!gep->hasAllConstantIndices() || !gep->getSourceElementType()->isStructTy()) return "";
      std::string k; raw_string_ostream os(k); gep->getSourceElementType()->print(os); os << "@";
      for (auto ix = gep->idx_begin(); ix != gep->idx_end(); ++ix) os << cast<ConstantInt>(ix->get())->getSExtValue() << ",";
      return os.str();
    }
    return "";
  };
  std::map<std::string, std::vector<const StoreInst *>> stores_at;
  for (auto &f : *mod) for (auto &b : f) for (auto &i : b) if (auto *st = dyn_cast<StoreInst>(&i))
    if (st->getValueOperand()->getType()->isIntegerTy()) { auto k = location(st->getPointerOperand()); if (!k.empty()) stores_at[k].push_back(st); }
  json::Array calls;
  for (auto &f : *mod) {
    if (f.isDeclaration()) continue;
    const std::set<const BasicBlock *> &live = A.live(&f);
    for (auto &b : f) for (auto &i : b) {
      auto *c = dyn_cast<CallBase>(&i);
      if (!c || isa<DbgInfoIntrinsic>(c)) continue;
      auto w = pos(i);
      if (w.empty() || *w[0].getAsString() != file || *w[1].getAsInteger() != int64_t(line)) continue;
      json::Array args;
      // Contexts of the sink's function: none (parameters free) and chains of up to three callers.
      std::vector<Chain> contexts{{}};
      std::function<void(Chain &)> extend = [&](Chain &cur) {
        if (cur.size() >= 3 || contexts.size() > 48) return;
        const Function *top = cur.empty() ? &f : cur.back()->getFunction();
        for (auto *q : A.callers[top]) {
          bool cyc = q->getFunction() == &f; for (auto *x : cur) cyc |= x->getFunction() == q->getFunction();
          if (cyc) continue;
          cur.push_back(q); contexts.push_back(cur); extend(cur); cur.pop_back();
        }
      };
      { Chain cur; extend(cur); }
      for (unsigned k = 0; k < c->arg_size(); ++k) {
        const Value *arg = c->getArgOperand(k);
        if (!arg->getType()->isIntegerTy() || arg->getType()->getIntegerBitWidth() < 16) continue;
        json::Array ops; unsigned admitted = 0, bounded = 0, unresolved = 0;
        std::set<std::pair<const Instruction *, size_t>> seen;
        for (auto &ctx0 : contexts) {
          if (!ctx0.empty() && !A.live_in(&f, ctx0[0]).count(i.getParent())) continue;
          std::function<void(const Value *, Chain, unsigned)> walk = [&](const Value *v, Chain cx, unsigned d) {
            if (d > 24) return;
            if (auto *cs = dyn_cast<CastInst>(v)) { if (cs->getOperand(0)->getType()->isIntegerTy()) walk(cs->getOperand(0), cx, d + 1); return; }
            if (auto *ph = dyn_cast<PHINode>(v)) { if (d < 12) for (auto &in : ph->incoming_values()) walk(in.get(), cx, d + 4); return; }
            if (auto *se = dyn_cast<SelectInst>(v)) {
              // select(overflow flag of x * y, -1, product): the compiler's own check (C++ new T[n]); the product
              // cannot wrap unnoticed, operator new[] throws on the all-ones size.
              if (auto *ev = dyn_cast<ExtractValueInst>(se->getCondition()))
                if (auto *ii = dyn_cast<IntrinsicInst>(ev->getAggregateOperand()))
                  if ((ii->getIntrinsicID() == Intrinsic::umul_with_overflow || ii->getIntrinsicID() == Intrinsic::uadd_with_overflow) &&
                      ev->getNumIndices() == 1 && ev->getIndices()[0] == 1) {
                    ops.push_back(json::Object{{"at", pos(*se)}, {"op", "checked_by_compiler"}, {"status", "bounded"},
                                               {"sanitizer", "the size product is overflow-checked by the compiler (new[] throws on overflow)"},
                                               {"guards", [&] { json::Array g; g.push_back(pos(*ii)); return g; }()}});
                    ++bounded;
                    walk(ii->getArgOperand(0), cx, d + 2); walk(ii->getArgOperand(1), cx, d + 2);
                    return;
                  }
              walk(se->getTrueValue(), cx, d + 2); walk(se->getFalseValue(), cx, d + 2); return;
            }
            if (auto *a = dyn_cast<Argument>(v)) {
              if (cx.empty() || callee(cx[0]) != a->getParent()) return;
              const Value *next = cx[0]->getArgOperand(a->getArgNo());
              walk(next, Chain(cx.begin() + 1, cx.end()), d + 1); return;
            }
            if (auto *ld = dyn_cast<LoadInst>(v)) {
              if (d >= 12) return;
              auto k = location(ld->getPointerOperand());
              auto it = stores_at.find(k);
              if (it != stores_at.end()) for (auto *st : it->second) if (st->getFunction() == ld->getFunction() || cx.empty())
                walk(st->getValueOperand(), st->getFunction() == ld->getFunction() ? cx : Chain{}, d + 4);
              return;
            }
            auto *bo = dyn_cast<BinaryOperator>(v);
            if (!bo) return;
            auto op = bo->getOpcode();
            if (op != Instruction::Add && op != Instruction::Sub && op != Instruction::Mul && op != Instruction::Shl) {
              if (op == Instruction::And || op == Instruction::Or || op == Instruction::Xor || op == Instruction::LShr ||
                  op == Instruction::AShr || op == Instruction::UDiv || op == Instruction::SDiv) { walk(bo->getOperand(0), cx, d + 1); walk(bo->getOperand(1), cx, d + 1); }
              return;
            }
            walk(bo->getOperand(0), cx, d + 1); walk(bo->getOperand(1), cx, d + 1);
            if (!seen.insert({bo, cx.size()}).second) return;
            std::set<const Value *> open; A.budget = 3000;
            A.guards_used.clear();
            Range ra = A.range(bo->getOperand(0), bo, cx, 0, open);
            open.clear(); A.budget = 3000;
            Range rb = A.range(bo->getOperand(1), bo, cx, 0, open);
            json::Array guards; { std::set<const Instruction *> gs; for (auto *g : A.guards_used) if (gs.insert(g).second) guards.push_back(pos(*g)); }
            json::Object o{{"at", pos(*bo)}, {"op", bo->getOpcodeName()}, {"context", [&] { json::Array a; for (auto *q : cx) a.push_back(pos(*q)); return a; }()},
                           {"guards", std::move(guards)}};
            if (!ra.ok || !rb.ok || ra.r.isEmptySet() || rb.r.isEmptySet()) {
              // Guards can only narrow a value: if the operand types alone rule out a wrap, the operation is bounded.
              auto type_range = [&](const Value *x) {
                unsigned w = x->getType()->getIntegerBitWidth();
                if (auto *c = dyn_cast<ConstantInt>(x)) return ConstantRange(c->getValue());
                if (auto *z = dyn_cast<ZExtInst>(x)) return ConstantRange(z->getSrcTy()->getIntegerBitWidth(), true).zeroExtend(w);
                if (auto *z = dyn_cast<SExtInst>(x)) return ConstantRange(z->getSrcTy()->getIntegerBitWidth(), true).signExtend(w);
                return ConstantRange(w, true);
              };
              ConstantRange ta = type_range(bo->getOperand(0)), tb = type_range(bo->getOperand(1));
              bool sg = bo->hasNoSignedWrap(); bool any = false;
              APInt a1 = sg ? ta.getSignedMin() : ta.getUnsignedMin(), a2 = sg ? ta.getSignedMax() : ta.getUnsignedMax();
              APInt b1 = sg ? tb.getSignedMin() : tb.getUnsignedMin(), b2 = sg ? tb.getSignedMax() : tb.getUnsignedMax();
              auto opc = bo->getOpcode();
              if (opc != Instruction::Shl) for (auto &x : {a1, a2}) for (auto &y : {b1, b2}) {
                bool ov = false;
                if (opc == Instruction::Add) (void)(sg ? x.sadd_ov(y, ov) : x.uadd_ov(y, ov));
                else if (opc == Instruction::Sub) (void)(sg ? x.ssub_ov(y, ov) : x.usub_ov(y, ov));
                else (void)(sg ? x.smul_ov(y, ov) : x.umul_ov(y, ov));
                any |= ov;
              } else any = true;
              if (!any) { ++bounded; o["status"] = "bounded"; o["sanitizer"] = "the operand types rule out a wrap"; ops.push_back(std::move(o)); return; }
              ++unresolved; o["status"] = "unresolved"; ops.push_back(std::move(o)); return;
            }
            bool sgn = bo->hasNoSignedWrap();
            unsigned wd = ra.r.getBitWidth();
            APInt amin = sgn ? ra.r.getSignedMin() : ra.r.getUnsignedMin(), amax = sgn ? ra.r.getSignedMax() : ra.r.getUnsignedMax();
            APInt bmin = sgn ? rb.r.getSignedMin() : rb.r.getUnsignedMin(), bmax = sgn ? rb.r.getSignedMax() : rb.r.getUnsignedMax();
            if (op == Instruction::Shl) {
              if (!rb.r.isSingleElement() || rb.r.getSingleElement()->uge(wd)) { ++unresolved; o["status"] = "unresolved"; ops.push_back(std::move(o)); return; }
              APInt two = APInt(wd, 1).shl(rb.r.getSingleElement()->getZExtValue());
              bmin = bmax = two; op = Instruction::Mul;
            }
            bool dependent = false;
            for (auto *x : ra.srcs) if (rb.srcs.count(x)) dependent = true;
            bool const_b = rb.r.isSingleElement() || isa<ConstantInt>(bo->getOperand(1)), const_a = ra.r.isSingleElement();
            Optional<std::pair<APInt, APInt>> wit;
            auto ovf = [&](const APInt &x, const APInt &y) {
              bool ov = false;
              if (op == Instruction::Add) (void)(sgn ? x.sadd_ov(y, ov) : x.uadd_ov(y, ov));
              else if (op == Instruction::Sub) (void)(sgn ? x.ssub_ov(y, ov) : x.usub_ov(y, ov));
              else (void)(sgn ? x.smul_ov(y, ov) : x.umul_ov(y, ov));
              return ov;
            };
            // A corner is attainable when both operands attain their extremes and do not depend on each other.
            bool attain_a = ra.monotone || const_a, attain_b = rb.monotone || const_b;
            if (attain_a && attain_b && (!dependent || const_a || const_b))
              for (auto &x : {amin, amax}) for (auto &y : {bmin, bmax}) if (!wit && ovf(x, y)) wit = std::make_pair(x, y);
            bool may = false;
            for (auto &x : {amin, amax}) for (auto &y : {bmin, bmax}) may |= ovf(x, y);
            auto num = [&](const APInt &x) { return sgn ? json::Value(x.getSExtValue()) : json::Value(int64_t(x.getZExtValue())); };
            o["signed"] = sgn; o["a"] = json::Array{num(amin), num(amax)}; o["b"] = json::Array{num(bmin), num(bmax)};
            o["a_free_input"] = ra.input; o["b_free_input"] = rb.input;
            o["a_from_input_routine"] = ra.contract; o["b_from_input_routine"] = rb.contract;
            if (wit) { ++admitted; o["status"] = "wrap_admitted"; o["witness"] = json::Array{num(wit->first), num(wit->second)}; }
            else if (may) { ++unresolved; o["status"] = "extremes_not_jointly_attainable"; }
            else { ++bounded; o["status"] = "bounded"; }
            ops.push_back(std::move(o));
          };
          walk(arg, ctx0, 0);
        }
        args.push_back(json::Object{{"arg", int64_t(k)}, {"ops", std::move(ops)}, {"admitted", int64_t(admitted)},
                                    {"bounded", int64_t(bounded)}, {"unresolved", int64_t(unresolved)}});
      }
      // A copy into a destination of constant capacity: can the length (free values, guards) exceed what is left?
      json::Object copy;
      {
        StringRef cn = callee(c) ? callee(c)->getName() : StringRef();
        if (cn.startswith("__isoc99_")) cn = cn.drop_front(9);
        int dst = -1, len = -1; int64_t unit = 1;
        if (cn == "memcpy" || cn == "memmove" || cn == "memset" || cn == "strncpy" || cn.startswith("llvm.memcpy") ||
            cn.startswith("llvm.memmove") || cn.startswith("llvm.memset")) { dst = 0; len = 2; }
        else if (cn == "fgets") { dst = 0; len = 1; }
        else if (cn == "recv" || cn == "read") { dst = 1; len = 2; }
        else if (cn == "snprintf" || cn == "vsnprintf") { dst = 0; len = 1; }
        else if (cn == "wmemcpy" || cn == "wmemmove" || cn == "wcsncpy") { dst = 0; len = 2; unit = 4; }
        if (dst >= 0 && len < int(c->arg_size()) && c->getArgOperand(len)->getType()->isIntegerTy()) {
          const DataLayout &dl = mod->getDataLayout();
          APInt off(64, 0);
          const Value *obj = c->getArgOperand(dst)->stripAndAccumulateConstantOffsets(dl, off, true);
          int64_t cap = -1;
          if (auto *al = dyn_cast<AllocaInst>(obj)) if (auto *n = dyn_cast<ConstantInt>(al->getArraySize()))
            cap = int64_t(dl.getTypeAllocSize(al->getAllocatedType())) * n->getSExtValue();
          if (auto *gv = dyn_cast<GlobalVariable>(obj)) if (gv->getValueType()->isSized()) cap = int64_t(dl.getTypeAllocSize(gv->getValueType()));
          if (auto *mc = dyn_cast<CallBase>(obj)) if (callee(mc) && callee(mc)->getName() == "malloc") if (auto *n = dyn_cast<ConstantInt>(mc->getArgOperand(0))) cap = n->getSExtValue();
          if (cap > 0) {
            int64_t left = cap - off.getSExtValue();
            bool exceeds = false, bounded = true, any = false; json::Array guards; int64_t witness = 0;
            for (auto &ctx0 : contexts) {
              std::set<const Value *> open; A.budget = 3000; A.guards_used.clear();
              Range r = A.range(c->getArgOperand(len), c, ctx0, 0, open);
              if (!r.ok || r.r.isEmptySet()) { bounded = false; continue; }
              any = true;
              APInt mx = r.r.getUnsignedMax();
              uint64_t mxv = mx.getActiveBits() > 62 ? (uint64_t(1) << 62) : mx.getZExtValue();
              if (int64_t(mxv) * unit > left) { bounded = false; if (r.monotone) { exceeds = true; witness = int64_t(mxv); } }
              for (auto *g : A.guards_used) guards.push_back(pos(*g));
            }
            copy = json::Object{{"capacity_left", left}, {"unit_bytes", unit},
                                {"status", exceeds ? "length_may_exceed" : (any && bounded) ? "length_bounded" : "unresolved"},
                                {"witness_length", witness}, {"guards", std::move(guards)}};
          }
        }
      }
      json::Object rec{{"call", pos(i)}, {"callee", callee(c) ? callee(c)->getName().str() : std::string("")},
                       {"live", live.count(&b) > 0}, {"args", std::move(args)}};
      if (!copy.empty()) rec["copy"] = std::move(copy);
      calls.push_back(std::move(rec));
    }
  }
  outs() << json::Value(std::move(calls)) << "\n";
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 5 && std::string(argv[1]) == "--sink-condition") return sink_condition(argv[2], unsigned(atoi(argv[3])), argv[4]);
  if (argc != 2) return 2;
  LLVMContext ctx; SMDiagnostic err;
  auto mod = parseIRFile(argv[1], err, ctx);
  if (!mod) { err.print(argv[0], errs()); return 2; }
  { auto *mf = mod->getFunction("main"); closed_program = mf && !mf->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM"); }
  Analysis A{*mod, mod->getDataLayout(), Folder{}, {}, {}, {}, {}, 0};
  A.fold.closed = closed_program;
  for (auto &f : *mod) for (auto &b : f) for (auto &i : b)
    if (auto *c = dyn_cast<CallBase>(&i)) if (auto *dest = callee(c))
      if (!dest->isDeclaration() && dest != &f && !pos(i).empty() && c->arg_size() == dest->arg_size()) A.callers[dest].push_back(c);
  json::Array out;
  auto emit = [&](const Instruction &i, const char *kind, json::Object d) {
    auto w = pos(i); if (w.empty()) return;
    d["where"] = std::move(w); d["kind"] = kind; out.push_back(std::move(d));
  };
  static const std::map<std::string, unsigned> size_args = {{"malloc", 0}, {"memcpy", 2}, {"memmove", 2}, {"strncpy", 2},
                                                            {"memset", 2}, {"calloc", 1}, {"realloc", 1}, {"alloca", 0}};
  for (auto &f : *mod) {
    if (f.isDeclaration()) continue;
    const std::set<const BasicBlock *> &live = A.live(&f);
    for (auto &b : f) {
      if (!live.count(&b)) continue;
      for (auto &i : b) {
        // Contexts: none, and up to five direct callers.
        std::vector<Chain> chains{{}};
        std::function<void(Chain &)> extend = [&](Chain &cur) {
          if (cur.size() >= 5 || chains.size() > 64) return;
          const Function *top = cur.empty() ? &f : cur.back()->getFunction();
          for (auto *q : A.callers[top]) {
            bool cyc = q->getFunction() == &f; for (auto *x : cur) cyc |= x->getFunction() == q->getFunction();
            if (cyc) continue;
            cur.push_back(q); chains.push_back(cur); extend(cur); cur.pop_back();
          }
        };
        auto check = [&](const Value *v, auto pred, const char *kind, json::Object extra) {
          bool done = false;
          Optional<json::Object> guarded, potential;
          for (auto &chain : chains) {
            if (done) break;
            if (!chain.empty() && !A.live_in(&f, chain[0]).count(i.getParent())) continue;     // dead in this calling context
            std::set<const Value *> open; A.budget = 400;
            A.guards_used.clear(); A.cut_cycle = false; A.copy_cycles = true;
            Range r = A.range(v, &i, chain, 0, open);
            A.copy_cycles = false;
            if (!r.ok || r.r.isEmptySet()) continue;
            Optional<APInt> witness = pred(r);
            if (!witness) {
              // A sanitizer only when the range itself admits no failing value: with every value of it taken as
              // attainable input, still no witness. (Otherwise the analysis just could not establish one.)
              Range all = r; all.exact = all.monotone = all.input = true;
              bool decided = !pred(all) && !A.cut_cycle;
              if (decided && !A.guards_used.empty() && !guarded) {
                json::Array g; std::set<const Instruction *> seen;
                for (auto *x : A.guards_used) if (seen.insert(x).second) g.push_back(pos(*x));
                guarded = json::Object{{"would_be", kind}, {"sanitizer", "the value is narrowed by these comparisons and no admitted value fails"},
                                       {"sanitizer_at", std::move(g)}, {"from_input", r.input},
                                       {"range_signed", json::Array{r.r.getSignedMin().getSExtValue(), r.r.getSignedMax().getSExtValue()}}};
              }
              continue;
            }
            // Certain reachability (typed_range_cr.inc): the witness comes from the input routines alone and every
            // execution that runs them reaches the operation with their value; otherwise the record is potential.
            std::string why; Range rc = r; Optional<APInt> w0 = witness;
            if (r.srcs.empty()) { if (!r.r.isSingleElement()) { witness = None; why = "the value is not the same constant on every path"; } }
            else {
              std::set<const Value *> open2; A.budget = 400; A.guards_used.clear(); A.cut_cycle = false; A.copy_cycles = true;
              A.only = true; A.only_srcs = r.srcs;
              rc = A.range(v, &i, chain, 0, open2);
              A.only = false; A.copy_cycles = false;
              witness = rc.ok && !rc.r.isEmptySet() ? pred(rc) : None;
              if (!witness) why = "no failing value comes from the input routine itself";
              else if (!A.certain(rc, v, *witness, &i, chain, why)) witness = None;
            }
            auto num = [](const APInt &x) { return x.isSignBitSet() && x.getBitWidth() <= 64 ? json::Value(x.getSExtValue()) : json::Value(int64_t(x.getZExtValue())); };
            json::Array ctxs; for (auto *q : chain) ctxs.push_back(pos(*q));
            if (!witness) {
              if (!potential) {
                json::Object d = extra;
                d["witness"] = num(*w0); d["from_input"] = r.input; d["context"] = std::move(ctxs);
                d["tier"] = "potential"; d["not_established"] = why;
                d["range_signed"] = json::Array{r.r.getSignedMin().getSExtValue(), r.r.getSignedMax().getSExtValue()};
                potential = std::move(d);
              }
              continue;
            }
            json::Object d = extra;
            d["witness"] = num(*witness);
            d["from_input"] = rc.input; d["context"] = std::move(ctxs);
            d["range_signed"] = json::Array{rc.r.getSignedMin().getSExtValue(), rc.r.getSignedMax().getSExtValue()};
            emit(i, kind, std::move(d));
            done = true;
          }
          if (!done && potential) emit(i, kind, std::move(*potential));
          else if (!done && guarded) { json::Object g = std::move(*guarded); g["tier"] = "sanitized"; emit(i, "guarded", std::move(g)); }
        };
        bool built = false;
        auto contexts = [&]() { if (!built) { Chain cur; extend(cur); built = true; } };
        // CWE 681: a floating input value converted without a range check to a narrower or integer type.
        if (isa<FPToSIInst>(&i) || isa<FPToUIInst>(&i) || isa<FPTruncInst>(&i)) {
          contexts();
          for (auto &chain : chains) {
            std::set<const Value *> open; A.budget = 400;
            Analysis::FZ z = A.fzero(i.getOperand(0), &i, chain, 0, open);
            if (!z.ok || !z.anyfp) continue;
            json::Array ctxs; for (auto *q : chain) ctxs.push_back(pos(*q));
            emit(i, "float_conversion_unchecked", json::Object{{"from_input", true}, {"context", std::move(ctxs)},
                                                               {"to", isa<FPTruncInst>(&i) ? "narrower floating type" : "integer type"}});
            break;
          }
          continue;
        }
        if (auto *bo = dyn_cast<BinaryOperator>(&i)) {
          auto op = bo->getOpcode();
          if (op == Instruction::SDiv || op == Instruction::UDiv || op == Instruction::SRem || op == Instruction::URem) {
            if (auto *k = dyn_cast<ConstantInt>(bo->getOperand(1))) { if (k->isZero()) emit(i, "division_by_zero_reachable", json::Object{{"witness", 0}, {"from_input", false}, {"context", json::Array{}}}); continue; }
            contexts();
            check(bo->getOperand(1), [](const Range &r) -> Optional<APInt> {
              APInt z(r.r.getBitWidth(), 0); if (r.exact && r.r.contains(z)) return z; return None; }, "division_by_zero_reachable", json::Object{});
          }
          (void)0;
          if (op == Instruction::FDiv) {
            const Value *d = bo->getOperand(1);
            contexts();
            for (auto &chain : chains) {
              std::set<const Value *> open; A.budget = 400;
              Analysis::FZ z = A.fzero(d, &i, chain, 0, open);
              if (!z.ok || !z.zero) continue;
              json::Array ctxs; for (auto *q : chain) ctxs.push_back(pos(*q));
              emit(i, "float_division_by_zero_reachable", json::Object{{"witness", 0}, {"from_input", z.input}, {"context", std::move(ctxs)}});
              break;
            }
          }
          continue;
        }
        if (auto *c = dyn_cast<CallBase>(&i)) {
          auto *g = callee(c);
          if (!g) continue;
          StringRef n = g->getName();
          if (auto *mt = dyn_cast<MemTransferInst>(c)) n = isa<MemMoveInst>(mt) ? "memmove" : "memcpy";
          else if (isa<MemSetInst>(c)) n = "memset";
          auto it = size_args.find(n.str());
          if (it != size_args.end() && it->second < c->arg_size()) {
            // The size argument is the sign-extension of a narrower signed value that can be negative.
            const Value *arg = c->getArgOperand(it->second);
            auto *ext = dyn_cast<SExtInst>(arg);
            const Value *src = ext ? ext->getOperand(0) : nullptr;
            if (src) {
              contexts();
              check(src, [](const Range &r) -> Optional<APInt> {
                if (r.monotone && r.r.getSignedMin().isNegative()) return r.r.getSignedMin(); return None; }, "negative_size_argument",
                json::Object{{"routine", n.str()}, {"argument", int64_t(it->second)}});
            }
          }
        }
        // ---- input-controlled quantities: allocation sizes, sleep durations, write counts
        const uint64_t HUGE = 1ull << 24;
        if (auto *c = dyn_cast<CallBase>(&i)) {
          auto *g = callee(c);
          static const std::map<std::string, std::pair<const char *, unsigned>> qty = {
              {"malloc", {"unbounded_allocation_size", 0}}, {"_Znam", {"unbounded_allocation_size", 0}}, {"_Znwm", {"unbounded_allocation_size", 0}},
              {"_Znaj", {"unbounded_allocation_size", 0}}, {"_Znwj", {"unbounded_allocation_size", 0}}, {"calloc", {"unbounded_allocation_size", 0}},
              {"realloc", {"unbounded_allocation_size", 1}}, {"sleep", {"unbounded_sleep_duration", 0}}, {"usleep", {"unbounded_sleep_duration", 0}},
              {"Sleep", {"unbounded_sleep_duration", 0}}, {"fwrite", {"unbounded_write_count", 2}}};
          auto it = g ? qty.find(g->getName().str()) : qty.end();
          if (it != qty.end() && it->second.second < c->arg_size()) {
            contexts();
            const Value *qv = c->getArgOperand(it->second.second);
            // A quantity scaled by a constant element size: x * c, x << k, or the compiler-checked product of
            // new[] (select of umul.with.overflow(x, c)). The product of an input-wide x wraps, so the claim is
            // made on x: some admitted x gives a product >= HUGE that does not wrap.
            uint64_t scale = 0; const Value *x = nullptr;
            if (auto *bo = dyn_cast<BinaryOperator>(qv)) {
              if (bo->getOpcode() == Instruction::Mul)
                for (unsigned s = 0; s < 2 && !x; ++s)
                  if (auto *k = dyn_cast<ConstantInt>(bo->getOperand(s)))
                    if (k->getValue().ugt(1) && k->getValue().getActiveBits() <= 32) { scale = k->getZExtValue(); x = bo->getOperand(1 - s); }
              if (bo->getOpcode() == Instruction::Shl)
                if (auto *k = dyn_cast<ConstantInt>(bo->getOperand(1)))
                  if (k->getValue().ugt(0) && k->getValue().ult(32)) { scale = 1ull << k->getZExtValue(); x = bo->getOperand(0); }
            }
            if (auto *sel = dyn_cast<SelectInst>(qv)) {
              auto *prod = dyn_cast<ExtractValueInst>(sel->getFalseValue());
              auto *ovf = dyn_cast<ExtractValueInst>(sel->getCondition());
              auto *mul = prod ? dyn_cast<IntrinsicInst>(prod->getAggregateOperand()) : nullptr;
              if (mul && ovf && ovf->getAggregateOperand() == mul && mul->getIntrinsicID() == Intrinsic::umul_with_overflow &&
                  prod->getIndices()[0] == 0 && ovf->getIndices()[0] == 1 && isa<ConstantInt>(sel->getTrueValue()))
                if (auto *k = dyn_cast<ConstantInt>(mul->getArgOperand(1)))
                  if (k->getValue().ugt(1) && k->getValue().getActiveBits() <= 32) { scale = k->getZExtValue(); x = mul->getArgOperand(0); }
            }
            if (x && x->getType() == qv->getType()) {
              check(x, [HUGE, scale](const Range &r) -> Optional<APInt> {
                if (!r.input) return None;
                unsigned w = r.r.getBitWidth();
                if (w < 2 || w > 64) return None;
                APInt cap = APInt::getMaxValue(w).udiv(APInt(w, scale));           // largest x whose product does not wrap
                APInt need(w, (HUGE + scale - 1) / scale);                           // smallest x whose product is >= HUGE
                if (need.ugt(cap)) return None;
                std::vector<APInt> cand;
                if (r.exact) { cand.push_back(need); cand.push_back(cap); }
                cand.push_back(r.r.getUnsignedMax()); cand.push_back(r.r.getSignedMax());
                for (auto &v : cand) {
                  if (!r.r.contains(v) || v.ult(need) || v.ugt(cap)) continue;
                  // only an extreme (unsigned or signed) is known to occur when the range is not exact
                  if (!r.exact && v != r.r.getUnsignedMax() && v != r.r.getSignedMax()) continue;
                  if (!r.exact && !r.monotone) continue;
                  return v * APInt(w, scale);
                }
                return None; }, it->second.first, json::Object{{"routine", g->getName().str()}, {"scaled_by", int64_t(scale)}});
              // The product itself wraps (x * c, x << k computed in the size type, not the compiler-checked product of
              // new[]): an admitted count x above the largest whose product fits gives a size below x elements.
              size_t emitted = out.size();
              if (!isa<SelectInst>(qv) && it->second.first == std::string("unbounded_allocation_size"))
                check(x, [scale](const Range &r) -> Optional<APInt> {
                  if (!r.input) return None;
                  unsigned w = r.r.getBitWidth();
                  if (w < 2 || w > 64) return None;
                  APInt cap = APInt::getMaxValue(w).udiv(APInt(w, scale));
                  if (r.exact) { APInt v = cap + 1; if (r.r.contains(v)) return v; }
                  if (!r.exact && !r.monotone) return None;
                  // an extreme that occurs: the signed minimum (a negative count, sign-extended) or the unsigned maximum
                  APInt lo = r.r.getSignedMin(), hi = r.r.getUnsignedMax();
                  if (lo.ugt(cap)) return lo;
                  if (hi.ugt(cap)) return hi;
                  return None; }, "allocation_size_wraps", json::Object{{"routine", g->getName().str()}, {"element_size", int64_t(scale)}});
              // also where the product is computed (a size computed on a line of its own)
              if (out.size() > emitted)
                if (auto *pi = dyn_cast<Instruction>(qv))
                  if (auto *o = out.back().getAsObject()) if (o->getString("kind") && *o->getString("kind") == "allocation_size_wraps") {
                    auto w = pos(*pi);
                    if (!w.empty()) { json::Object e(*o); e["where"] = std::move(w); e["product"] = true; out.push_back(std::move(e)); }
                  }
            } else
            check(qv, [HUGE](const Range &r) -> Optional<APInt> {
              if (!r.input || !r.monotone) return None;
              APInt mx = r.r.getUnsignedMax();
              if (mx.getActiveBits() > 63 || mx.getZExtValue() >= HUGE) return mx;
              return None; }, it->second.first, json::Object{{"routine", g->getName().str()}});
          }
          // An assertion failure routine reached unconditionally.
          if (g && (g->getName() == "__assert_fail" || g->getName() == "_assert" || g->getName() == "__assert_rtn" || g->getName() == "_wassert")) {
            // Which comparison, if any, leads here?
            const BasicBlock *bb = c->getParent();
            const BasicBlock *pred = bb->getSinglePredecessor();
            auto *br = pred ? dyn_cast<BranchInst>(pred->getTerminator()) : nullptr;
            auto *cmp = br && br->isConditional() ? dyn_cast<ICmpInst>(br->getCondition()) : nullptr;
            if (!pred || !br || !br->isConditional()) {
              // Only when every path from the entry that returns or ends reaches the failure call.
              bool always = true;
              { std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> w{&f.getEntryBlock()};
                while (!w.empty() && always) { auto *x = w.back(); w.pop_back();
                  if (x == bb || !seen.insert(x).second) continue;
                  if (isa<ReturnInst>(x->getTerminator())) always = false;
                  std::vector<const BasicBlock *> next; A.fold.successors_of(x, next); for (auto *y : next) w.push_back(y); } }
              if (always) emit(i, "assertion_always_fails", json::Object{{"context", json::Array{}}});
            } else if (cmp && cmp->getDebugLoc() && c->getDebugLoc() && cmp->getDebugLoc().getLine() == c->getDebugLoc().getLine()) {
              // The comparison of the assert expression itself (same source line as the failure call).
              unsigned s = br->getSuccessor(0) == bb ? 0 : 1;
              for (unsigned side = 0; side < 2; ++side) {
                auto kv = constant_of(cmp->getOperand(1 - side));
                const Value *x = cmp->getOperand(side);
                if (!kv || !x->getType()->isIntegerTy() || kv->getBitWidth() != x->getType()->getIntegerBitWidth()) continue;
                auto pred_ = side == 0 ? cmp->getPredicate() : cmp->getSwappedPredicate();
                auto fail = ConstantRange::makeExactICmpRegion(s == 0 ? pred_ : CmpInst::getInversePredicate(pred_), *kv);
                contexts();
                check(x, [fail](const Range &r) -> Optional<APInt> {
                  // A witness only from input, or from a value fixed to a single constant.
                  if ((!r.input && !r.r.isSingleElement()) || !r.exact) return None;
                  ConstantRange both = r.r.intersectWith(fail);
                  if (both.isEmptySet()) return None;
                  return both.getSignedMin(); }, "assertion_can_fail", json::Object{});
                break;
              }
            }
          }
        }
        // ---- a constant string copied into an object too small for it: strcpy / wcscpy whose source is a constant
        // string (a global constant array, the same on every path) and whose destination is an object created in this
        // function with one known size on every path. The copy writes (length + 1) units; past the end, the claim.
        if (auto *cb = dyn_cast<CallBase>(&i)) if (auto *g = callee(cb)) if (cb->arg_size() >= 2) {
          StringRef n = g->getName();
          bool win = Triple(mod->getTargetTriple()).isOSWindows();
          unsigned unit = (n == "strcpy" || n == "__strcpy_chk") ? 1 : (n == "wcscpy" || n == "__wcscpy_chk") ? (win ? 2 : 4) : 0;
          if (unit) {
            APInt so(64, 0);
            const Value *sp = cb->getArgOperand(1)->stripAndAccumulateConstantOffsets(A.dl, so, true)->stripPointerCasts();
            auto *sg = dyn_cast<GlobalVariable>(sp);
            const ConstantDataSequential *cds = sg && sg->isConstant() && sg->hasDefinitiveInitializer() ? dyn_cast<ConstantDataSequential>(sg->getInitializer()) : nullptr;
            Optional<uint64_t> copied;
            if (cds && !so.isNegative()) {
              StringRef raw = cds->getRawDataValues();
              uint64_t off = so.getZExtValue();
              for (uint64_t k = off; k + unit <= raw.size(); k += unit) {
                bool zero = true; for (unsigned b = 0; b < unit; ++b) zero = zero && raw[k + b] == 0;
                if (zero) { copied = k - off + unit; break; }
              }
            }
            // the destination
            APInt doff(64, 0);
            const Value *dp = cb->getArgOperand(0)->stripAndAccumulateConstantOffsets(A.dl, doff, true)->stripPointerCasts();
            Optional<uint64_t> dsize; const char *storage = nullptr;
            auto one_value = [&](const Value *x, const Instruction *at2) -> Optional<uint64_t> {
              if (auto *ci = dyn_cast<ConstantInt>(x)) return ci->getValue().getActiveBits() <= 40 ? Optional<uint64_t>(ci->getZExtValue()) : None;
              Chain none; std::set<const Value *> open; A.budget = 400; A.guards_used.clear();
              Range r = A.range(x, at2, none, 0, open);
              if (!r.ok || !r.r.isSingleElement() || !r.srcs.empty()) return None;
              const APInt &c = *r.r.getSingleElement();
              if (c.getActiveBits() > 40) return None;
              return c.getZExtValue(); };
            if (auto *al = dyn_cast<AllocaInst>(dp)) {
              if (al->getAllocatedType()->isSized()) if (auto cnt = one_value(al->getArraySize(), al)) { dsize = A.dl.getTypeAllocSize(al->getAllocatedType()) * *cnt; storage = "stack"; }
            } else if (auto *gv = dyn_cast<GlobalVariable>(dp)) {
              if (!gv->isDeclaration() && gv->hasExactDefinition() && !gv->hasCommonLinkage() && gv->getValueType()->isSized()) { dsize = A.dl.getTypeAllocSize(gv->getValueType()); storage = "global"; }
            } else if (auto *ac = dyn_cast<CallBase>(dp)) if (auto *h = callee(ac)) if (h->isDeclaration()) {
              StringRef an = h->getName();
              if ((an == "malloc" || an == "_Znam" || an == "_Znaj" || an == "_Znwm" || an == "_Znwj") && ac->arg_size() >= 1) { if (auto v = one_value(ac->getArgOperand(0), ac)) { dsize = *v; storage = "heap"; } }
              else if (an == "calloc" && ac->arg_size() >= 2) { auto a = one_value(ac->getArgOperand(0), ac), b = one_value(ac->getArgOperand(1), ac); if (a && b) { dsize = *a * *b; storage = "heap"; } }
            }
            if (copied && dsize && !doff.isNegative()) {
              uint64_t d0 = doff.getZExtValue();
              json::Object d{{"routine", n.str()}, {"storage", storage}, {"object_bytes", int64_t(*dsize)}, {"offset_bytes", int64_t(d0)},
                             {"copied_bytes", int64_t(*copied)}, {"unit_bytes", int64_t(unit)}, {"context", json::Array{}}};
              if (d0 + *copied > *dsize) emit(i, "constant_string_copy_exceeds", std::move(d));
              else { d["tier"] = "sanitized"; d["would_be"] = "constant_string_copy_exceeds"; d["sanitizer"] = "the constant string and its terminator fit in the destination";
                     d["sanitizer_at"] = json::Array{pos(i)}; emit(i, "guarded", std::move(d)); }
            }
          }
        }
        // ---- input-controlled index: a load or store at base + constant offsets + index * element size, where
        // base is an object of constant size created in this module (an array alloca, a defined global, or a
        // malloc/calloc/new[] block of constant size) and the index has an attainable input-derived range.
        // The claim: some index value that the input can produce and every guard controlling the access admits
        // (the witness) places the accessed bytes past the end of the object or before its start.
        if (isa<LoadInst>(&i) || isa<StoreInst>(&i)) {
          const bool is_store = isa<StoreInst>(&i);
          const Value *ptr = is_store ? cast<StoreInst>(&i)->getPointerOperand() : cast<LoadInst>(&i)->getPointerOperand();
          Type *acc = is_store ? cast<StoreInst>(&i)->getValueOperand()->getType() : i.getType();
          auto *gep = dyn_cast<GetElementPtrInst>(ptr->stripPointerCasts());
          if (gep && acc->isSized()) {
            const Value *var = nullptr; int64_t stride = 0, cofs = 0; bool shape = true;
            gep_type_iterator gti = gep_type_begin(gep);
            for (unsigned k = 1; k < gep->getNumOperands() && shape; ++k, ++gti) {
              const Value *ix = gep->getOperand(k);
              if (StructType *st = gti.getStructTypeOrNull()) {
                auto *ci = dyn_cast<ConstantInt>(ix); if (!ci) { shape = false; break; }
                cofs += int64_t(A.dl.getStructLayout(st)->getElementOffset(ci->getZExtValue())); continue;
              }
              int64_t sz = int64_t(A.dl.getTypeAllocSize(gti.getIndexedType()));
              if (auto *ci = dyn_cast<ConstantInt>(ix)) { if (ci->getValue().getMinSignedBits() > 32) { shape = false; break; } cofs += ci->getSExtValue() * sz; continue; }
              if (var || sz <= 0) { shape = false; break; }
              var = ix; stride = sz;
            }
            // The object: its exact size in bytes, known from its creation.
            // (through member / row addresses at constant offsets: s.a[d] is base + offsetof(a) + d * size)
            APInt boff(A.dl.getIndexTypeSizeInBits(gep->getPointerOperand()->getType()), 0);
            const Value *base = gep->getPointerOperand()->stripAndAccumulateConstantOffsets(A.dl, boff, true)->stripPointerCasts();
            if (boff.getMinSignedBits() > 32) shape = false; else cofs += boff.getSExtValue();
            uint64_t objsize = 0; const char *storage = nullptr;
            if (auto *al = dyn_cast<AllocaInst>(base)) {
              if (auto *cnt = dyn_cast<ConstantInt>(al->getArraySize()))
                if (al->getAllocatedType()->isSized() && cnt->getValue().getActiveBits() <= 32) {
                  objsize = A.dl.getTypeAllocSize(al->getAllocatedType()) * cnt->getZExtValue(); storage = "stack"; }
            } else if (auto *gv = dyn_cast<GlobalVariable>(base)) {
              if (!gv->isDeclaration() && gv->hasExactDefinition() && !gv->hasCommonLinkage() && gv->getValueType()->isSized()) {
                objsize = A.dl.getTypeAllocSize(gv->getValueType()); storage = "global"; }
            } else if (auto *cb = dyn_cast<CallBase>(base)) {
              auto *g = callee(cb);
              StringRef n = g && g->isDeclaration() ? g->getName() : StringRef();
              auto cint = [&](unsigned k) -> Optional<uint64_t> {
                if (k >= cb->arg_size()) return None;
                auto *ci = dyn_cast<ConstantInt>(cb->getArgOperand(k));
                if (!ci || ci->getValue().getActiveBits() > 32) return None;
                return ci->getZExtValue(); };
              if (n == "malloc" || n == "_Znam" || n == "_Znaj" || n == "_Znwm" || n == "_Znwj") {
                if (auto v = cint(0)) { objsize = *v; storage = "heap"; } }
              else if (n == "calloc") { auto a = cint(0), b = cint(1); if (a && b) { objsize = *a * *b; storage = "heap"; } }
            }
            const uint64_t accsize = A.dl.getTypeStoreSize(acc);
            if (shape && var && storage && objsize > 0 && var->getType()->isIntegerTy() && var->getType()->getIntegerBitWidth() <= 64 &&
                cofs >= 0 && uint64_t(cofs) + accsize <= objsize) {
              contexts();
              // Largest index that stays inside the object, smallest that stays at or after its start.
              const int64_t hi_in = (int64_t(objsize) - int64_t(accsize) - cofs) / stride;     // >= 0
              const int64_t lo_in = -(cofs / stride);                                           // <= 0
              const char *exceeds = is_store ? "input_index_write_exceeds" : "input_index_read_exceeds";
              const char *precedes = is_store ? "input_index_write_precedes" : "input_index_read_precedes";
              json::Object extra{{"storage", storage}, {"object_bytes", int64_t(objsize)}, {"element_bytes", stride},
                                 {"offset_bytes", cofs}, {"access_bytes", int64_t(accsize)}, {"last_index_inside", hi_in}, {"first_index_inside", lo_in}};
              // The byte offset of a witness must be computed without wrapping (both in the source type and here).
              auto fits = [stride, cofs](const APInt &v) {
                if (v.getMinSignedBits() > 40) return false;
                bool ov = false; APInt p = v.sext(128).smul_ov(APInt(128, stride, true), ov);
                return !ov && p.sadd_ov(APInt(128, cofs, true), ov).getMinSignedBits() <= 63 && !ov; };
              check(var, [hi_in, fits](const Range &r) -> Optional<APInt> {
                if (!r.input || (!r.exact && !r.monotone)) return None;
                unsigned w = r.r.getBitWidth();
                APInt first(128, hi_in + 1, true);
                if (r.exact && first.getMinSignedBits() <= w) {
                  APInt f = first.trunc(w);
                  if (r.r.contains(f) && fits(f)) return f;
                }
                APInt mx = r.r.getSignedMax();
                if (mx.sext(128).sge(first) && fits(mx)) return mx;
                return None; }, exceeds, json::Object(extra));
              check(var, [lo_in, fits](const Range &r) -> Optional<APInt> {
                if (!r.input || (!r.exact && !r.monotone)) return None;
                unsigned w = r.r.getBitWidth();
                APInt last(128, lo_in - 1, true);
                if (r.exact && last.getMinSignedBits() <= w) {
                  APInt l = last.trunc(w);
                  if (r.r.contains(l) && fits(l)) return l;
                }
                APInt mn = r.r.getSignedMin();
                if (mn.sext(128).sle(last) && fits(mn)) return mn;
                return None; }, precedes, json::Object(extra));
            }
          }
        }
        // ---- loop bounds: an exiting comparison of an induction variable with an input-derived value
        if (auto *cmp = dyn_cast<ICmpInst>(&i)) {
          auto &x = A.fa(&f);
          const Loop *L = x.li->getLoopFor(&b);
          if (L && L->isLoopExiting(&b)) {
            for (unsigned side = 0; side < 2; ++side) {
              auto *ind = dyn_cast<PHINode>(cmp->getOperand(side));
              const Value *bound = cmp->getOperand(1 - side);
              // allow a cast of the induction variable
              if (!ind) if (auto *cst = dyn_cast<CastInst>(cmp->getOperand(side))) ind = dyn_cast<PHINode>(cst->getOperand(0));
              if (!ind || ind->getParent() != L->getHeader() || isa<Constant>(bound)) continue;
              auto *ar = dyn_cast<SCEVAddRecExpr>(x.se->getSCEV(ind));
              if (!ar || !ar->isAffine() || ar->getLoop() != L) continue;
              contexts();
              A.sink_cmp = cmp;
              check(bound, [HUGE](const Range &r) -> Optional<APInt> {
                if (!r.input || !r.monotone) return None;
                APInt mx = r.r.getSignedMax();
                if (mx.isNegative()) return None;
                if (mx.getActiveBits() > 63 || mx.getZExtValue() >= HUGE) return mx;
                return None; }, "unbounded_loop_bound", json::Object{});
              A.sink_cmp = nullptr;
              break;
            }
          }
          continue;
        }
        if (auto *t = dyn_cast<TruncInst>(&i)) {
          if (!t->getType()->isIntegerTy() || t->getType()->getIntegerBitWidth() == 1) continue;
          contexts();
          unsigned nw = t->getType()->getIntegerBitWidth();
          // Signedness of the narrow value, from how it is used: sign/zero extension or a signext/zeroext parameter.
          int sign = 0;     // 1 signed, 2 unsigned, 3 both seen
          for (auto *u : t->users()) {
            if (isa<SExtInst>(u)) sign |= 1; else if (isa<ZExtInst>(u)) sign |= 2;
            else if (auto *cb = dyn_cast<CallBase>(u)) for (unsigned k = 0; k < cb->arg_size(); ++k) if (cb->getArgOperand(k) == t) {
              if (cb->paramHasAttr(k, Attribute::SExt)) sign |= 1; else if (cb->paramHasAttr(k, Attribute::ZExt)) sign |= 2;
            }
          }
          check(t->getOperand(0), [nw, sign](const Range &r) -> Optional<APInt> {
            if (r.bits || !r.exact) return None;                       // deliberate bit extraction / unattainable values
            ConstantRange sfit = ConstantRange::getNonEmpty(APInt::getSignedMinValue(nw).sext(r.r.getBitWidth()),
                                                           APInt::getSignedMaxValue(nw).sext(r.r.getBitWidth()) + 1);
            ConstantRange ufit(APInt(r.r.getBitWidth(), 0), APInt::getMaxValue(nw).zext(r.r.getBitWidth()) + 1);
            // Values the narrow type keeps: its signed range, its unsigned range, or (unknown) either.
            ConstantRange fit = sign == 1 ? sfit : sign == 2 ? ufit : sfit.unionWith(ufit);
            ConstantRange outside = r.r.difference(fit);
            if (outside.isEmptySet()) return None;
            return outside.getSignedMax().isNegative() ? outside.getSignedMin() : outside.getSignedMax();
          }, "truncation_changes_value", json::Object{{"to_bits", int64_t(nw)}});
        }
      }
    }
  }
  outs() << json::Value(std::move(out)) << "\n";
}
