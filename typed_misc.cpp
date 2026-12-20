// Assorted program facts in LLVM 10 IR after mem2reg (build/typed-misc).
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_misc.cpp -o build/typed-misc \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// Records (JSON array; blocks unreachable in the decided CFG are ignored):
//   store_to_input_address     a store whose address is a pointer loaded from bytes an input routine
//                              (recv/fgets/fread/read/ReadFile) wrote, with no other writer of those bytes
//   socket_call_out_of_order   on one socket, accept() is reached before listen(), or listen() before
//                              bind() (the earlier call dominates the later one, or the later one is absent)
//   condition_always_false / condition_always_true
//                              a branch decided by constants (literals, constant or never-written
//                              globals, functions returning one constant, comparisons of string
//                              literals), or a comparison whose outcome the value's type already fixes
//                              (unsigned < 0, x < INT_MIN, x <= INT_MAX, x == x - 1)
//   pointer_difference_of_distinct_objects  p - q where p and q point into different objects
//   overlapping_memcpy         memcpy whose source and destination ranges overlap (same object, constant
//                              offsets and length)
//   check_then_open_by_name    access/stat/lstat of a path, then open/fopen/creat of the same path value
//   returns_stack_address      a function returns a pointer into its own stack frame
//   unconditional_recursion    every path from a function's entry to a return calls the function itself
//   loop_without_exit          a reachable loop with no exiting edge (and no call that may leave it)
//   unsafe_call_in_signal_handler  a function registered with signal() calls a routine that is not
//                              async-signal-safe (malloc, free, printf family, exit, ...)
//   timed_file_deletion        unlink/remove/DeleteFile of a literal path, controlled by a branch on
//                              time(), rand(), a file time comparison or a loop counter
//   handler_object_freed       free(G) of an object that a registered signal handler accesses through the
//                              global G, with the handler still registered (no signal-family call in between)
//   unlock_of_unheld_lock      pthread_mutex_unlock of a mutex that pthread_mutex_init initialised earlier in the
//                              function, with no lock of it (and no call that could lock it) on any path in between
//   lock_not_released          pthread_mutex_lock of a mutex the function initialised, after which some path returns
//                              with no unlock, while no other code can reach the mutex (it does not escape)
// The last two are reported at the call and at each inlined call site of it within the function.
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/ConstantRange.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <set>
using namespace llvm;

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
static StringRef cname(const CallBase *c) { auto *f = callee(c); return f ? f->getName() : StringRef(); }
static bool closed_program = false;

// Literal string behind a pointer.
static Optional<std::string> literal(const Value *v) {
  v = v->stripPointerCasts();
  if (auto *g = dyn_cast<GEPOperator>(v)) { if (!g->hasAllZeroIndices()) return None; v = g->getPointerOperand()->stripPointerCasts(); }
  auto *gv = dyn_cast<GlobalVariable>(v);
  if (!gv || !gv->isConstant() || !gv->hasDefinitiveInitializer()) return None;
  auto *cda = dyn_cast<ConstantDataSequential>(gv->getInitializer());
  if (!cda || !cda->isString()) return None;
  return cda->getAsCString().str();
}

struct Folder {
  std::map<const Function *, Optional<APInt>> rets;
  Optional<APInt> value(const Value *v, unsigned d = 0) {
    if (d > 8) return None;
    if (auto *c = dyn_cast<ConstantInt>(v)) return c->getValue();
    if (auto *l = dyn_cast<LoadInst>(v)) {
      auto *g = dyn_cast<GlobalVariable>(l->getPointerOperand()->stripPointerCasts());
      if (!g || l->isVolatile() || !g->hasDefinitiveInitializer() || !l->getType()->isIntegerTy()) return None;
      if (!g->isConstant()) { if (!g->hasLocalLinkage() && !closed_program) return None; for (auto *u : g->users()) if (!isa<LoadInst>(u)) return None; }
      auto *ci = dyn_cast<ConstantInt>(g->getInitializer());
      if (!ci || ci->getType() != l->getType()) return None;
      return ci->getValue();
    }
    if (auto *c = dyn_cast<CallBase>(v)) {
      StringRef n = cname(c);
      if ((n == "strcmp" || n == "wcscmp") && c->arg_size() == 2) {
        auto a = strvalue(c->getArgOperand(0)), b = strvalue(c->getArgOperand(1));
        if (a && b && c->getType()->isIntegerTy()) { int r = a->compare(*b); return APInt(c->getType()->getIntegerBitWidth(), r < 0 ? -1 : r > 0 ? 1 : 0, true); }
        return None;
      }
      auto *f = callee(c);
      if (!f || f->isDeclaration() || !f->hasExactDefinition() || !c->getType()->isIntegerTy()) return None;
      auto it = rets.find(f); if (it != rets.end()) return it->second;
      rets[f] = None; Optional<APInt> got;
      for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
        auto *rc = r->getReturnValue() ? dyn_cast<ConstantInt>(r->getReturnValue()) : nullptr;
        if (!rc || (got && *got != rc->getValue())) return None;
        got = rc->getValue();
      }
      return rets[f] = got;
    }
    if (auto *cs = dyn_cast<CastInst>(v)) {
      auto x = value(cs->getOperand(0), d + 1);
      if (!x || !cs->getType()->isIntegerTy()) return None;
      unsigned w = cs->getType()->getIntegerBitWidth();
      if (isa<TruncInst>(cs)) return x->trunc(w); if (isa<ZExtInst>(cs)) return x->zext(w); if (isa<SExtInst>(cs)) return x->sext(w);
      return None;
    }
    if (auto *cmp = dyn_cast<ICmpInst>(v)) {
      auto a = value(cmp->getOperand(0), d + 1), b = value(cmp->getOperand(1), d + 1);
      if (!a || !b || a->getBitWidth() != b->getBitWidth()) return None;
      return APInt(1, ConstantRange::makeExactICmpRegion(cmp->getPredicate(), *b).contains(*a));
    }
    return None;
  }
  // A pointer that is a string literal, directly or as the only value a local pointer cell / PHI holds.
  Optional<std::string> strvalue(const Value *v, unsigned d = 0) {
    if (d > 4) return None;
    if (auto s = literal(v)) return s;
    if (auto *phi = dyn_cast<PHINode>(v)) {
      Optional<std::string> got;
      for (auto &in : phi->incoming_values()) { auto s = strvalue(in.get(), d + 1); if (!s || (got && *got != *s)) return None; got = s; }
      return got;
    }
    return None;
  }
  void succ(const BasicBlock *bb, std::vector<const BasicBlock *> &out) {
    auto *t = bb->getTerminator();
    if (auto *br = dyn_cast<BranchInst>(t)) if (br->isConditional()) if (auto v = value(br->getCondition())) { out.push_back(br->getSuccessor(v->isNullValue() ? 1 : 0)); return; }
    if (auto *sw = dyn_cast<SwitchInst>(t)) if (auto v = value(sw->getCondition())) {
      out.push_back(sw->findCaseValue(ConstantInt::get(sw->getCondition()->getType()->getContext(), *v))->getCaseSuccessor()); return;
    }
    for (auto *x : successors(bb)) out.push_back(x);
  }
};

int main(int argc, char **argv) {
  if (argc < 2) { errs() << "usage: typed-misc module.bc\n"; return 2; }
  LLVMContext ctx; SMDiagnostic err;
  auto m = parseIRFile(argv[1], err, ctx);
  if (!m) { err.print(argv[0], errs()); return 1; }
  if (auto *mf = m->getFunction("main")) closed_program = !mf->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM");
  const DataLayout &dl = m->getDataLayout();
  Folder fold;
  json::Array out;
  auto emit = [&](const Instruction &i, const char *kind, json::Object d) {
    auto w = pos(i); if (w.empty()) return;
    d["where"] = std::move(w); d["kind"] = kind; out.push_back(std::move(d));
  };
  std::map<const Function *, std::set<const BasicBlock *>> live;
  auto alive = [&](const BasicBlock *b) {
    auto *f = b->getParent();
    auto it = live.find(f);
    if (it == live.end()) {
      std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work{&f->getEntryBlock()};
      while (!work.empty()) { auto *x = work.back(); work.pop_back(); if (!seen.insert(x).second) continue; std::vector<const BasicBlock *> n; fold.succ(x, n); for (auto *y : n) work.push_back(y); }
      it = live.emplace(f, std::move(seen)).first;
    }
    return it->second.count(b) > 0;
  };
  std::map<const Function *, std::unique_ptr<DominatorTree>> doms;
  auto dom = [&](const Function *f) -> DominatorTree & { auto &t = doms[f]; if (!t) t.reset(new DominatorTree(*const_cast<Function *>(f))); return *t; };
  auto base_of = [&](const Value *p, int64_t &off) -> const Value * {
    APInt o(64, 0); const Value *b = p->stripAndAccumulateConstantOffsets(dl, o, true); off = o.getSExtValue(); return b;
  };

  for (auto &f : *m) {
    if (f.isDeclaration()) continue;
    // ---------------- conditions decided by constants or by the value's type
    for (auto &b : f) {
      if (!alive(&b)) continue;
      auto *br = dyn_cast<BranchInst>(b.getTerminator());
      if (!br || !br->isConditional() || br->getSuccessor(0) == br->getSuccessor(1)) continue;
      const Value *cond = br->getCondition();
      Optional<bool> decided;
      if (auto v = fold.value(cond)) decided = !v->isNullValue();
      if (!decided) if (auto *cmp = dyn_cast<ICmpInst>(cond)) {
        auto *k = dyn_cast<ConstantInt>(cmp->getOperand(1));
        if (k && !isa<Constant>(cmp->getOperand(0))) {
          // The value's possible range from its type (an extension narrows it further).
          const Value *x = cmp->getOperand(0);
          unsigned w = x->getType()->getIntegerBitWidth();
          ConstantRange r(w, true);
          if (auto *z = dyn_cast<ZExtInst>(x)) r = ConstantRange(z->getSrcTy()->getIntegerBitWidth(), true).zeroExtend(w);
          if (auto *z = dyn_cast<SExtInst>(x)) r = ConstantRange(z->getSrcTy()->getIntegerBitWidth(), true).signExtend(w);
          auto region = ConstantRange::makeExactICmpRegion(cmp->getPredicate(), k->getValue());
          if (region.intersectWith(r).isEmptySet()) decided = false;
          else if (region.contains(r)) decided = true;
        }
        // x == x - c / x == x + c (c != 0): never.
        if (!decided && cmp->isEquality()) for (unsigned s = 0; s < 2 && !decided; ++s) {
          auto *bo = dyn_cast<BinaryOperator>(cmp->getOperand(1 - s));
          if (bo && (bo->getOpcode() == Instruction::Add || bo->getOpcode() == Instruction::Sub) && bo->getOperand(0) == cmp->getOperand(s))
            if (auto *c = dyn_cast<ConstantInt>(bo->getOperand(1))) if (!c->isZero()) decided = cmp->getPredicate() == ICmpInst::ICMP_NE;
        }
      }
      if (decided) emit(*br, *decided ? "condition_always_true" : "condition_always_false", json::Object{});
    }
    // ---------------- returns a stack address
    for (auto &b : f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) if (alive(&b) && r->getReturnValue() && r->getReturnValue()->getType()->isPointerTy()) {
      int64_t off = 0; const Value *o = base_of(r->getReturnValue(), off);
      if (auto *a = dyn_cast<AllocaInst>(o)) if (a->getFunction() == &f) emit(*r, "returns_stack_address", json::Object{});
    }
    // ---------------- unconditional recursion: no path entry -> return avoids a self call
    {
      std::set<const BasicBlock *> self;
      for (auto &b : f) for (auto &i : b) if (auto *c = dyn_cast<CallBase>(&i)) if (callee(c) == &f) self.insert(&b);
      if (!self.empty()) {
        bool escapes = false; std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work{&f.getEntryBlock()};
        while (!work.empty() && !escapes) {
          auto *x = work.back(); work.pop_back();
          if (self.count(x) || !seen.insert(x).second) continue;
          if (isa<ReturnInst>(x->getTerminator())) escapes = true;
          std::vector<const BasicBlock *> n; fold.succ(x, n); for (auto *y : n) work.push_back(y);
        }
        if (!escapes) for (auto &b : f) for (auto &i : b) if (auto *c = dyn_cast<CallBase>(&i))
          if (callee(c) == &f && alive(&b)) emit(i, "unconditional_recursion", json::Object{});
      }
    }
    // ---------------- loops without an exit
    {
      DominatorTree &dt = dom(&f); LoopInfo li(dt);
      for (auto *L : li.getLoopsInPreorder()) {
        if (!alive(L->getHeader())) continue;
        bool exits = false;
        // A call that can end the loop: exit/abort/longjmp/throw, directly or in a defined callee (depth 3);
        // an indirect call or an invoke. Other calls are assumed to return.
        std::function<bool(const Function *, unsigned)> may_leave = [&](const Function *g, unsigned d) -> bool {
          if (!g) return true;
          StringRef gn = g->getName();
          if (gn == "exit" || gn == "_exit" || gn == "abort" || gn.contains("longjmp") || gn == "__cxa_throw" || gn == "ExitProcess" ||
              gn == "pthread_exit" || gn == "quick_exit" || g->doesNotReturn()) return true;
          if (g->isDeclaration() || d >= 3) return false;
          for (auto &bb : *g) for (auto &x : bb) if (auto *cc = dyn_cast<CallBase>(&x)) if (!isa<DbgInfoIntrinsic>(cc) && callee(cc) != g && may_leave(callee(cc), d + 1)) return true;
          return false;
        };
        for (auto *bb : L->blocks()) {
          std::vector<const BasicBlock *> n; fold.succ(bb, n);
          for (auto *y : n) if (!L->contains(y)) exits = true;
          if (isa<ReturnInst>(bb->getTerminator()) || isa<InvokeInst>(bb->getTerminator())) exits = true;
          for (auto &i : *bb) if (auto *c = dyn_cast<CallBase>(&i)) if (!isa<DbgInfoIntrinsic>(c) && may_leave(callee(c), 0)) exits = true;
        }
        if (!exits) emit(*L->getHeader()->getTerminator(), "loop_without_exit", json::Object{});
      }
    }
    // ---------------- calls
    for (auto &b : f) {
      if (!alive(&b)) continue;
      for (auto &i : b) {
        auto *c = dyn_cast<CallBase>(&i);
        if (!c) {
          // pointer difference of distinct objects
          if (auto *bo = dyn_cast<BinaryOperator>(&i)) if (bo->getOpcode() == Instruction::Sub) {
            auto *pa = dyn_cast<PtrToIntInst>(bo->getOperand(0)), *pb = dyn_cast<PtrToIntInst>(bo->getOperand(1));
            if (pa && pb) {
              std::function<const Value *(const Value *, unsigned)> obj = [&](const Value *p, unsigned d) -> const Value * {
                int64_t off; p = base_of(p, off);
                if (auto *cc = dyn_cast<CallBase>(p)) { StringRef n = cname(cc); if ((n == "strchr" || n == "strrchr" || n == "strstr" || n == "wcschr" || n == "wcsrchr" || n == "wcsstr" || n == "memchr") && d < 4) return obj(cc->getArgOperand(0), d + 1); }
                if (auto *gep = dyn_cast<GEPOperator>(p)) return obj(gep->getPointerOperand(), d + 1);
                return p;
              };
              const Value *x = obj(pa->getOperand(0), 0), *y = obj(pb->getOperand(0), 0);
              if (x != y && (isa<AllocaInst>(x) || isa<GlobalVariable>(x)) && (isa<AllocaInst>(y) || isa<GlobalVariable>(y)))
                emit(i, "pointer_difference_of_distinct_objects", json::Object{});
            }
          }
          continue;
        }
        StringRef n = cname(c);
        // overlapping memcpy
        if ((n == "memcpy" || n == "wmemcpy" || n.startswith("llvm.memcpy")) && c->arg_size() >= 3) if (auto *len = dyn_cast<ConstantInt>(c->getArgOperand(2))) {
          int64_t od = 0, os = 0; const Value *bd = base_of(c->getArgOperand(0), od), *bs = base_of(c->getArgOperand(1), os);
          int64_t l = len->getSExtValue() * (n == "wmemcpy" ? 4 : 1);
          if (bd == bs && l > 0 && od != os && std::max(od, os) < std::min(od, os) + l)
            emit(i, "overlapping_memcpy", json::Object{{"destination_offset", od}, {"source_offset", os}, {"bytes", l}});
        }
        // check then open by name
        if ((n == "open" || n == "open64" || n == "fopen" || n == "creat" || n == "_open" || n == "_wopen" || n == "_wfopen") && c->arg_size() >= 1) {
          const Value *path = c->getArgOperand(0)->stripPointerCasts();
          for (auto &b2 : f) for (auto &j : b2) if (auto *c2 = dyn_cast<CallBase>(&j)) {
            StringRef m2 = cname(c2);
            if ((m2 == "access" || m2 == "stat" || m2 == "lstat" || m2 == "__xstat" || m2 == "__lxstat" || m2 == "_access" || m2 == "_waccess" || m2 == "_stat" || m2 == "_wstat" || m2 == "_stat64i32") && c2->arg_size() >= 1 && alive(&b2)) {
              unsigned k = (m2 == "__xstat" || m2 == "__lxstat") ? 1 : 0;
              if (c2->getArgOperand(k)->stripPointerCasts() == path && dom(&f).dominates(c2, c))
                { emit(j, "check_then_open_by_name", json::Object{{"open", pos(*c)}}); emit(*c, "check_then_open_by_name", json::Object{{"check", pos(j)}}); }
            }
          }
        }
        // signal handlers
        if ((n == "signal" || n == "sigset") && c->arg_size() == 2) if (auto *h = dyn_cast<Function>(c->getArgOperand(1)->stripPointerCasts())) if (!h->isDeclaration()) {
          static const std::set<std::string> unsafe = {"malloc", "calloc", "realloc", "free", "printf", "fprintf", "sprintf", "puts", "fputs", "fopen",
                                                        "fclose", "exit", "longjmp", "syslog", "strtok", "_Znwm", "_ZdlPv", "_Znam", "_ZdaPv"};
          std::function<void(const Function *, unsigned)> scan = [&](const Function *g, unsigned d) {
            if (d > 2) return;
            for (auto &bb : *g) for (auto &x : bb) if (auto *cc = dyn_cast<CallBase>(&x)) if (auto *t = callee(cc)) {
              if (t->isDeclaration() && unsafe.count(t->getName().str())) emit(x, "unsafe_call_in_signal_handler", json::Object{{"handler", h->getName().str()}, {"registered", pos(*c)}, {"routine", t->getName().str()}});
              else if (!t->isDeclaration() && t != g) scan(t, d + 1);
            }
          };
          scan(h, 0);
        }
        // CWE 526: an environment variable's value written out
        if ((n == "getenv" || n == "_wgetenv" || n == "secure_getenv") && c->arg_size() == 1) {
          static const std::set<std::string> outs_ = {"printf", "puts", "fputs", "fprintf", "wprintf", "fwprintf", "putws", "fputws", "write", "send", "syslog"};
          std::function<const CallBase *(const Value *, unsigned)> reaches_out = [&](const Value *v, unsigned d) -> const CallBase * {
            if (d > 2) return nullptr;
            for (auto *u : v->users()) {
              if (auto *cast_ = dyn_cast<CastInst>(u)) { if (auto *r = reaches_out(cast_, d)) return r; continue; }
              auto *cc = dyn_cast<CallBase>(u);
              if (!cc) continue;
              auto *g = callee(cc);
              if (!g) continue;
              if (g->isDeclaration() && outs_.count(g->getName().str())) return cc;
              if (!g->isDeclaration() && !g->isVarArg())
                for (unsigned k = 0; k < cc->arg_size() && k < g->arg_size(); ++k)
                  if (cc->getArgOperand(k) == v) if (reaches_out(g->getArg(k), d + 1)) return cc;
            }
            return nullptr;
          };
          if (auto *o = reaches_out(c, 0)) emit(i, "environment_value_output", json::Object{{"output", pos(*o)}});
        }
        // deletion of a literal path under a time / random / counter condition
        if ((n == "unlink" || n == "remove" || n == "_unlink" || n == "_wunlink" || n == "DeleteFileA" || n == "DeleteFileW") && c->arg_size() >= 1 && literal(c->getArgOperand(0))) {
          DominatorTree &dt = dom(&f);
          std::function<bool(const Value *, unsigned)> timed = [&](const Value *v, unsigned d) -> bool {
            if (d > 6) return false;
            if (auto *cc = dyn_cast<CallBase>(v)) { StringRef t = cname(cc); return t == "time" || t == "rand" || t == "random" || t == "_time64" || t == "CompareFileTime" || t == "GetSystemTime"; }
            if (auto *phi = dyn_cast<PHINode>(v)) {   // a loop counter: x = phi [init, x + c]
              for (auto &in : phi->incoming_values()) if (auto *bo = dyn_cast<BinaryOperator>(in.get())) if (bo->getOperand(0) == phi && isa<ConstantInt>(bo->getOperand(1))) return true;
              return false;
            }
            if (auto *l = dyn_cast<LoadInst>(v)) {    // a local cell filled by time()/GetSystemTime
              const Value *cell = l->getPointerOperand()->stripPointerCasts();
              for (auto *u : cell->users()) if (auto *cc = dyn_cast<CallBase>(u)) { StringRef t = cname(cc); if (t == "time" || t == "GetSystemTime" || t == "GetSystemTimeAsFileTime") return true; }
              int64_t off; const Value *bo = base_of(l->getPointerOperand(), off);
              for (auto *u : bo->users()) if (auto *cc = dyn_cast<CallBase>(u)) { StringRef t = cname(cc); if (t == "time" || t == "GetSystemTime" || t == "GetSystemTimeAsFileTime") return true; }
            }
            if (auto *in = dyn_cast<Instruction>(v)) for (auto &o : in->operands()) if (timed(o.get(), d + 1)) return true;
            return false;
          };
          for (auto *node = dt.getNode(const_cast<BasicBlock *>(&b)); node && node->getIDom(); node = node->getIDom()) {
            auto *br = dyn_cast<BranchInst>(node->getIDom()->getBlock()->getTerminator());
            if (br && br->isConditional() && timed(br->getCondition(), 0)) { emit(i, "timed_file_deletion", json::Object{{"condition", pos(*br)}}); break; }
          }
        }
      }
    }
  }
  // ---------------- input bytes used as a store address
  {
    // objects an input routine writes, with the byte range
    struct W { const Value *obj; int64_t lo, hi; const CallBase *at; };
    std::vector<W> inputs;
    for (auto &f : *m) for (auto &b : f) if (!f.isDeclaration() && alive(&b)) for (auto &i : b) if (auto *c = dyn_cast<CallBase>(&i)) {
      StringRef n = cname(c); int arg = -1, lenarg = -1;
      if (n == "recv" || n == "read" || n == "_read") { arg = 1; lenarg = 2; }
      else if (n == "fgets") { arg = 0; lenarg = 1; }
      else if (n == "fread") { arg = 0; lenarg = -2; }
      else if (n == "ReadFile") { arg = 1; lenarg = 2; }
      if (arg < 0 || int(c->arg_size()) <= arg) continue;
      int64_t off = 0; const Value *o = base_of(c->getArgOperand(arg), off);
      int64_t len = -1;
      if (lenarg >= 0) { if (auto *k = dyn_cast<ConstantInt>(c->getArgOperand(lenarg))) len = k->getSExtValue(); }
      else if (auto *k1 = dyn_cast<ConstantInt>(c->getArgOperand(1))) if (auto *k2 = dyn_cast<ConstantInt>(c->getArgOperand(2))) len = k1->getSExtValue() * k2->getSExtValue();
      if (len > 0 && (isa<AllocaInst>(o) || isa<GlobalVariable>(o))) inputs.push_back({o, off, off + len, c});
    }
    // A constant-length copy of input bytes makes the destination's bytes input too (a struct passed by value).
    for (unsigned round = 0; round < 3; ++round) {
      size_t before = inputs.size();
      for (auto &f : *m) for (auto &b : f) if (!f.isDeclaration() && alive(&b)) for (auto &i : b) if (auto *mt = dyn_cast<MemTransferInst>(&i)) {
        auto *len = dyn_cast<ConstantInt>(mt->getLength()); if (!len) continue;
        int64_t so = 0, dof = 0; const Value *sb = base_of(mt->getRawSource(), so), *db = base_of(mt->getRawDest(), dof);
        if (!isa<AllocaInst>(db) && !isa<GlobalVariable>(db)) continue;
        bool dup = false; for (auto &w : inputs) if (w.at == mt) dup = true;
        if (dup) continue;
        for (size_t k = 0; k < before; ++k) { auto w = inputs[k];
          if (w.obj == sb && w.lo <= so && so < w.hi) {
            int64_t n = std::min<int64_t>(len->getSExtValue(), w.hi - so);
            if (n > 0) { inputs.push_back({db, dof, dof + n, mt}); break; }
          } }
      }
      if (inputs.size() == before) break;
    }
    // Is pointer value v read from input bytes (or from a cell every store of which puts such a value there)?
    std::function<const W *(const Value *, const Instruction *, unsigned)> input_pointer = [&](const Value *v, const Instruction *use, unsigned d) -> const W * {
      if (d > 3) return nullptr;
      int64_t o0; const Value *q = base_of(v, o0);
      auto *l = dyn_cast<LoadInst>(q);
      if (!l || !l->getType()->isPointerTy() || l->isVolatile()) return nullptr;
      int64_t off = 0; const Value *o = base_of(l->getPointerOperand(), off);
      int64_t sz = dl.getTypeStoreSize(l->getType());
      // The input call reaches the load in the decided CFG (on that path the bytes are input; every other writer
      // of them comes before the input call, see below).
      auto reaches = [&](const Instruction *a, const Instruction *b) {
        if (a->getFunction() != b->getFunction() || !alive(a->getParent()) || !alive(b->getParent())) return false;
        if (a->getParent() == b->getParent()) { for (auto *x = a->getNextNode(); x; x = x->getNextNode()) if (x == b) return true; }
        std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work;
        { std::vector<const BasicBlock *> n; fold.succ(a->getParent(), n); work = n; }
        while (!work.empty()) { auto *x = work.back(); work.pop_back(); if (x == b->getParent()) return true; if (!seen.insert(x).second) continue; std::vector<const BasicBlock *> n; fold.succ(x, n); for (auto *y : n) work.push_back(y); }
        return false;
      };
      for (auto &w : inputs) if (w.obj == o && w.lo <= off && off + sz <= w.hi && reaches(w.at, l)) {
        // any other write of those bytes must come before the input call
        bool other = false;
        std::vector<const Value *> work(o->user_begin(), o->user_end());
        for (size_t k = 0; k < work.size() && k < 256 && !other; ++k) {
          auto *x = work[k];
          if (auto *s2 = dyn_cast<StoreInst>(x)) {
            int64_t o3; if (base_of(s2->getPointerOperand(), o3) == o && o3 < off + sz && off < o3 + int64_t(dl.getTypeStoreSize(s2->getValueOperand()->getType())))
              if (!(s2->getFunction() == w.at->getFunction() && dom(s2->getFunction()).dominates(s2, w.at))) other = true;
          } else if (auto *cc = dyn_cast<CallBase>(x)) { if (cc != w.at && !isa<DbgInfoIntrinsic>(cc)) other = true; }   // passed away: may be rewritten
          else if (isa<GEPOperator>(x) || isa<BitCastInst>(x) || isa<BitCastOperator>(x)) for (auto *uu : x->users()) work.push_back(uu);
        }
        if (!other) return &w;
      }
      // a cell (global or local) holding the pointer
      const Value *cell = l->getPointerOperand()->stripPointerCasts();
      if (!isa<GlobalVariable>(cell) && !isa<AllocaInst>(cell)) return nullptr;
      // The last write of the cell before the load in the same block, with no call in between, decides it.
      for (auto *x = l->getPrevNode(); x; x = x->getPrevNode()) {
        if (auto *s2 = dyn_cast<StoreInst>(x)) {
          if (s2->getPointerOperand()->stripPointerCasts() == cell) return input_pointer(s2->getValueOperand(), s2, d + 1);
          int64_t o4; const Value *wb = base_of(s2->getPointerOperand(), o4);
          if (wb == cell || (!isa<AllocaInst>(wb) && !isa<GlobalVariable>(wb))) break;           // may write the cell
        } else if (isa<CallBase>(x) && !isa<DbgInfoIntrinsic>(x)) break;
      }
      const W *src = nullptr; bool dominated = false;
      auto reaches2 = [&](const Instruction *a, const Instruction *b) {
        if (a->getFunction() != b->getFunction() || !alive(a->getParent()) || !alive(b->getParent())) return false;
        if (a->getParent() == b->getParent()) { for (auto *x = a->getNextNode(); x; x = x->getNextNode()) if (x == b) return true; }
        std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work;
        { std::vector<const BasicBlock *> n; fold.succ(a->getParent(), n); work = n; }
        while (!work.empty()) { auto *x = work.back(); work.pop_back(); if (x == b->getParent()) return true; if (!seen.insert(x).second) continue; std::vector<const BasicBlock *> n; fold.succ(x, n); for (auto *y : n) work.push_back(y); }
        return false;
      };
      for (auto *u : cell->users()) {
        if (isa<LoadInst>(u)) continue;
        auto *s2 = dyn_cast<StoreInst>(u);
        if (!s2 || s2->getPointerOperand()->stripPointerCasts() != cell) return nullptr;
        const W *w = input_pointer(s2->getValueOperand(), s2, d + 1);
        if (!w) return nullptr;
        src = w;
        if (reaches2(s2, l)) dominated = true;
      }
      return dominated ? src : nullptr;
    };
    for (auto &f : *m) for (auto &b : f) if (!f.isDeclaration() && alive(&b)) for (auto &i : b) if (auto *st = dyn_cast<StoreInst>(&i)) {
      if (const W *w = input_pointer(st->getPointerOperand(), st, 0))
        emit(i, "store_to_input_address", json::Object{{"input", pos(*w->at)}});
    }
  }
  // ---------------- socket call order (per socket value in a function)
  for (auto &f : *m) {
    if (f.isDeclaration()) continue;
    std::map<const Value *, std::map<std::string, const CallBase *>> first;
    std::map<const Value *, std::vector<const CallBase *>> order;
    for (auto &b : f) if (alive(&b)) for (auto &i : b) if (auto *c = dyn_cast<CallBase>(&i)) {
      StringRef n = cname(c);
      if ((n == "bind" || n == "listen" || n == "accept") && c->arg_size() >= 1) {
        const Value *s = c->getArgOperand(0);
        if (!first[s].count(n.str())) first[s][n.str()] = c;
        order[s].push_back(c);
      }
    }
    DominatorTree &dt = dom(&f);
    for (auto &kv : first) {
      auto &calls = kv.second;
      auto before = [&](const char *a, const char *b) {   // a reached before b (b absent or a dominates b)
        auto ia = calls.find(a); if (ia == calls.end()) return false;
        auto ib = calls.find(b); return ib == calls.end() || dt.dominates(ia->second, ib->second);
      };
      bool bad = (calls.count("accept") && before("accept", "listen")) || (calls.count("listen") && before("listen", "bind") && calls.count("bind")) ||
                 (calls.count("accept") && calls.count("bind") && before("accept", "bind"));
      if (!bad) continue;
      const CallBase *firstcall = nullptr;
      for (auto *c : order[kv.first]) if (!firstcall || dt.dominates(c, firstcall)) firstcall = c;
      json::Array seq; for (auto *c : order[kv.first]) seq.push_back(json::Array{cname(c).str(), pos(*c)});
      if (firstcall) emit(*firstcall, "socket_call_out_of_order", json::Object{{"sequence", std::move(seq)}});
    }
  }
  // ---------------- POSIX mutexes, and objects a signal handler reaches
  // A claim at an instruction and at each inlined call site of it (a wrapper's call in the caller's code).
  auto emit_chain = [&](const Instruction &i, const char *kind, const json::Object &d) {
    emit(i, kind, json::Object(d));
    for (DILocation *l = i.getDebugLoc() ? i.getDebugLoc()->getInlinedAt() : nullptr; l; l = l->getInlinedAt()) {
      SmallString<256> path;
      if (!sys::path::is_absolute(l->getFilename())) path = l->getDirectory();
      sys::path::append(path, l->getFilename()); sys::path::remove_dots(path, true);
      json::Object e(d); e["where"] = json::Array{path.str().str(), int64_t(l->getLine()), int64_t(l->getColumn())};
      e["kind"] = kind; e["inlined_call_site"] = true; out.push_back(std::move(e));
    }
  };
  auto precedes = [](const Instruction *a, const Instruction *b) {
    for (auto *x = a->getNextNode(); x; x = x->getNextNode()) if (x == b) return true;
    return false;
  };
  // Is some instruction on a path from a (exclusive) to b (exclusive) 'bad'? (Whole blocks of loops are included.)
  auto on_path = [&](const Instruction *a, const Instruction *b, const std::function<bool(const Instruction &)> &bad) {
    const BasicBlock *ab = a->getParent(), *bb = b->getParent();
    std::set<const BasicBlock *> fwd, bwd; std::vector<const BasicBlock *> w(succ_begin(ab), succ_end(ab));
    while (!w.empty()) { auto *x = w.back(); w.pop_back(); if (fwd.insert(x).second) for (auto *y : successors(x)) w.push_back(y); }
    w.assign(pred_begin(bb), pred_end(bb));
    while (!w.empty()) { auto *x = w.back(); w.pop_back(); if (bwd.insert(x).second) for (auto *y : predecessors(x)) w.push_back(y); }
    bool straight = ab == bb && precedes(a, b);
    for (auto *x = a->getNextNode(); x; x = x->getNextNode()) { if (straight && x == b) break; if (bad(*x)) return true; }
    if (!straight || fwd.count(bb)) {
      for (auto *x : fwd) if (bwd.count(x) && x != bb) for (auto &i : *x) if (bad(i)) return true;
      if (fwd.count(bb)) for (auto &i : *bb) { if (&i == b) break; if (bad(i)) return true; }
    }
    return false;
  };
  auto is_call_to = [&](const Instruction &i, std::initializer_list<const char *> names) {
    auto *c = dyn_cast<CallBase>(&i); if (!c) return false;
    StringRef n = cname(c); for (auto *x : names) if (n == x) return true; return false;
  };
  // Library routines that neither lock nor unlock a mutex they are not given.
  static const std::set<std::string> benign = {"printf", "puts", "fputs", "fprintf", "putchar", "fputc", "fwrite", "fflush", "strlen",
                                               "wcslen", "malloc", "calloc", "free", "time", "rand", "srand", "sleep", "usleep",
                                               "printLine", "printIntLine", "wprintf", "fputws", "putwchar", "pthread_mutex_init"};
  for (auto &f : *m) {
    if (f.isDeclaration()) continue;
    std::vector<const CallBase *> inits, locks, unlocks, frees, sigs;
    for (auto &b : f) {
      if (!alive(&b)) continue;
      for (auto &i : b) if (auto *c = dyn_cast<CallBase>(&i)) {
        StringRef n = cname(c);
        if (n == "pthread_mutex_init" && c->arg_size() >= 1) inits.push_back(c);
        else if (n == "pthread_mutex_lock" && c->arg_size() == 1) locks.push_back(c);
        else if (n == "pthread_mutex_unlock" && c->arg_size() == 1) unlocks.push_back(c);
        else if (n == "free" && c->arg_size() == 1) frees.push_back(c);
        else if ((n == "signal" || n == "sigset") && c->arg_size() == 2) sigs.push_back(c);
      }
    }
    auto same_mutex = [&](const Value *p, const Value *q) {
      int64_t a = 0, b = 0; const Value *x = base_of(p, a), *y = base_of(q, b); return x == y && a == b;
    };
    // A call between that could lock / unlock this mutex: a lock-family call on it or on a mutex not known to be
    // another one, a call given a pointer into its object, or a call of a defined function or of an unlisted routine.
    auto may_touch = [&](const Value *mu) {
      int64_t mo = 0; const Value *mb = base_of(mu, mo);
      return [=](const Instruction &i) {
        auto *c = dyn_cast<CallBase>(&i);
        if (!c || isa<DbgInfoIntrinsic>(c)) return false;
        auto *g = callee(c);
        for (auto &a : c->args()) if (a->getType()->isPointerTy()) { int64_t o = 0; if (base_of(a.get(), o) == mb) return true; }
        if (!g) return true;
        if (g->getName().startswith("pthread_mutex_")) {
          if (c->arg_size() == 0) return true;
          int64_t o = 0; const Value *b2 = base_of(c->getArgOperand(0), o);
          return !(isa<AllocaInst>(b2) || isa<GlobalVariable>(b2) || isa<CallBase>(b2)) || b2 == mb;   // unknown or the same object
        }
        if (g->isIntrinsic()) return false;
        if (!g->isDeclaration()) return true;
        return benign.count(g->getName().str()) == 0;
      };
    };
    // CWE 832: unlock of a mutex initialised here and not locked since.
    for (auto *u : unlocks)
      for (auto *in : inits)
        if (same_mutex(u->getArgOperand(0), in->getArgOperand(0)) && dom(&f).dominates(in, u) &&
            !on_path(in, u, may_touch(u->getArgOperand(0)))) {
          emit_chain(*u, "unlock_of_unheld_lock", json::Object{{"initialised", pos(*in)}});
          break;
        }
    // CWE 667: a mutex this function initialised, locked, and on some path still locked at a return; the mutex's
    // object does not escape (its pointer reaches only mutex calls, free, GEPs and comparisons, or is kept in a
    // global of internal linkage that only this function uses).
    // Can code outside this function unlock the object's mutex, or the object reach code that is not followed?
    std::function<bool(const Value *, unsigned)> escapes = [&](const Value *v, unsigned d) -> bool {
      if (d > 8) return true;
      for (auto *u : v->users()) {
        if (isa<GetElementPtrInst>(u) || isa<BitCastInst>(u)) { if (escapes(u, d + 1)) return true; continue; }
        if (isa<ICmpInst>(u) || isa<DbgInfoIntrinsic>(u) || isa<LoadInst>(u)) continue;
        if (auto *st = dyn_cast<StoreInst>(u)) {
          if (st->getPointerOperand() == v) continue;                   // a write into the object
          // kept in a global of internal linkage: every read of it is followed in turn
          auto *g = dyn_cast<GlobalVariable>(st->getPointerOperand()->stripPointerCasts());
          if (!g || !g->hasLocalLinkage() || st->getPointerOperand() != g) return true;
          for (auto *gu : g->users()) {
            if (auto *gl = dyn_cast<LoadInst>(gu)) { if (escapes(gl, d + 1)) return true; continue; }
            if (auto *gs = dyn_cast<StoreInst>(gu)) { if (gs->getPointerOperand() != g) return true; continue; }
            if (auto *ce = dyn_cast<ConstantExpr>(gu)) {           // its address only handed to free()
              if (!ce->isCast()) return true;
              for (auto *cu : ce->users()) { auto *c = dyn_cast<CallBase>(cu); if (!c || cname(c) != "free" || c->getCalledOperand() == ce) return true; }
              continue;
            }
            return true;
          }
          continue;
        }
        if (auto *c = dyn_cast<CallBase>(u)) {
          StringRef n = cname(c);
          if (n == "pthread_mutex_unlock") { if (c->getFunction() != &f) return true; continue; }    // paths in f are searched
          if (n.startswith("pthread_mutex_") || n == "free") continue;
          return true;
        }
        return true;
      }
      return false;
    };
    for (auto *l : locks) {
      const CallBase *owner = nullptr;
      for (auto *in : inits) if (same_mutex(l->getArgOperand(0), in->getArgOperand(0)) && dom(&f).dominates(in, l)) owner = in;
      if (!owner) continue;
      int64_t mo = 0; const Value *mb = base_of(l->getArgOperand(0), mo);
      if (!isa<CallBase>(mb) || cname(cast<CallBase>(mb)) != "malloc" || escapes(mb, 0)) continue;
      auto touch = may_touch(l->getArgOperand(0));
      // forward from the lock: the first return reached with no call that could unlock the mutex
      const ReturnInst *held = nullptr;
      std::set<const BasicBlock *> seen; std::vector<std::pair<const BasicBlock *, const Instruction *>> w{{l->getParent(), l->getNextNode()}};
      while (!w.empty() && !held) {
        const BasicBlock *b = w.back().first; const Instruction *from = w.back().second; w.pop_back();
        bool cut = false;
        for (auto *x = from; x && !cut; x = x->getNextNode()) {
          if (touch(*x)) cut = true;
          else if (auto *r = dyn_cast<ReturnInst>(x)) { held = r; cut = true; }
        }
        if (cut) continue;
        std::vector<const BasicBlock *> next; fold.succ(b, next);
        for (auto *y : next) if (seen.insert(y).second) w.push_back({y, &y->front()});
      }
      if (!held) continue;
      json::Object d{{"initialised", pos(*owner)}, {"returns_locked", pos(*held)}};
      emit_chain(*l, "lock_not_released", d);
      emit(*held, "lock_not_released", json::Object{{"initialised", pos(*owner)}, {"locked", pos(*l)}});
    }
    // CWE 364: free(G) while a handler that accesses the object through G is registered.
    for (auto *fr : frees) {
      auto *ld = dyn_cast<LoadInst>(fr->getArgOperand(0)->stripPointerCasts());
      auto *gv = ld ? dyn_cast<GlobalVariable>(ld->getPointerOperand()) : nullptr;
      if (!gv) continue;
      for (auto *s : sigs) {
        auto *h = dyn_cast<Function>(s->getArgOperand(1)->stripPointerCasts());
        if (!h || h->isDeclaration() || !dom(&f).dominates(s, fr)) continue;
        if (on_path(s, fr, [&](const Instruction &i) { return is_call_to(i, {"signal", "sigset", "sigaction", "sigprocmask", "pthread_sigmask", "sighold", "sigignore"}); }))
          continue;
        // does the handler (or what it calls, two levels) dereference a pointer loaded from G?
        std::function<bool(const Function *, unsigned)> reaches = [&](const Function *g, unsigned dd) -> bool {
          if (dd > 2) return false;
          for (auto &bb : *g) for (auto &x : bb) {
            if (auto *gl = dyn_cast<LoadInst>(&x)) if (gl->getPointerOperand() == gv) {
              std::function<bool(const Value *, unsigned)> deref = [&](const Value *v, unsigned k) -> bool {
                if (k > 4) return false;
                for (auto *u : v->users()) {
                  if (isa<GetElementPtrInst>(u) || isa<BitCastInst>(u)) { if (deref(u, k + 1)) return true; continue; }
                  if (auto *a = dyn_cast<LoadInst>(u)) if (a->getPointerOperand() == v) return true;
                  if (auto *a = dyn_cast<StoreInst>(u)) if (a->getPointerOperand() == v) return true;
                }
                return false;
              };
              if (deref(gl, 0)) return true;
            }
            if (auto *cc = dyn_cast<CallBase>(&x)) if (auto *t = callee(cc)) if (!t->isDeclaration() && t != g && reaches(t, dd + 1)) return true;
          }
          return false;
        };
        if (!reaches(h, 0)) continue;
        json::Object d{{"handler", h->getName().str()}, {"registered", pos(*s)}, {"global", gv->getName().str()}};
        emit(*fr, "handler_object_freed", json::Object(d));
        // the null test of G that the free depends on: the start of the test / free / reset sequence
        if (auto *pb = fr->getParent()->getSinglePredecessor())
          if (auto *br = dyn_cast<BranchInst>(pb->getTerminator())) if (br->isConditional())
            if (auto *cmp = dyn_cast<ICmpInst>(br->getCondition()))
              for (unsigned k = 0; k < 2; ++k) if (auto *cl = dyn_cast<LoadInst>(cmp->getOperand(k)->stripPointerCasts()))
                if (cl->getPointerOperand() == gv && isa<ConstantPointerNull>(cmp->getOperand(1 - k))) { emit(*cmp, "handler_object_freed", json::Object(d)); break; }
        break;
      }
    }
  }
  outs() << json::Value(std::move(out)) << "\n";
  return 0;
}
