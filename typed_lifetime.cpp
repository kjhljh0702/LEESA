// Typestate of resource instances (memory, FILE*, file descriptors, Windows
// handles) in LLVM 10 IR after mem2reg.
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_lifetime.cpp -o build/typed-lifetime \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// An instance is produced by a call of an acquiring routine (malloc, new,
// fopen, open, CreateFile, ...) or of a defined function that returns such a
// result, in a function G. Its values in G are SSA aliases (casts, zero-offset
// GEPs, PHIs whose every incoming value is an alias or null) and loads of a
// private cell (a non-escaping local or global) whose only non-null stored
// value is the instance. Events in G are direct releases and dereferences of
// those values, and calls of defined functions whose summary releases or uses
// a parameter, the value a parameter points to, or the value of a global cell
// on every returning path from their entry.
//
// Records (JSON array):
//   double_release   release E1 dominates release E2 of the same instance; the
//                    producer is not re-executed after E1
//   use_after_release  release E dominates a dereference U of the instance
//   release_family_mismatch  the release routine belongs to another family
//   never_released   the instance is not released, returned, stored outside
//                    private cells or passed to a function that may keep it,
//                    on any path
#include "llvm/IR/CFG.h"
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
#include <functional>
#include <cstdlib>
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

// True when the module defines main: then it is taken to be the whole program, and the
// writers of an external global are all visible. Otherwise only internal globals are.
static bool closed_program = false;
// ---------------- routine tables
static std::string acquires(const Function *f) {
  if (!f || !f->isDeclaration()) return "";
  static const std::map<std::string, std::string> t = {
      {"malloc", "c_heap"}, {"calloc", "c_heap"}, {"realloc", "c_heap"}, {"strdup", "c_heap"}, {"strndup", "c_heap"},
      {"wcsdup", "c_heap"}, {"_strdup", "c_heap"}, {"_wcsdup", "c_heap"},
      {"_Znwm", "new"}, {"_Znwj", "new"}, {"_ZnwmRKSt9nothrow_t", "new"}, {"_ZnwjRKSt9nothrow_t", "new"},
      {"_Znam", "new_array"}, {"_Znaj", "new_array"}, {"_ZnamRKSt9nothrow_t", "new_array"}, {"_ZnajRKSt9nothrow_t", "new_array"},
      {"fopen", "stdio"}, {"fopen64", "stdio"}, {"_wfopen", "stdio"}, {"freopen", "stdio"}, {"fdopen", "stdio"}, {"tmpfile", "stdio"},
      {"popen", "pipe"},
      {"open", "fd"}, {"open64", "fd"}, {"_open", "fd"}, {"_wopen", "fd"}, {"creat", "fd"}, {"socket", "fd"}, {"accept", "fd"}, {"dup", "fd"},
      {"CreateFileA", "handle"}, {"CreateFileW", "handle"},
  };
  auto it = t.find(f->getName().str());
  return it == t.end() ? "" : it->second;
}
// Release routine: family and the released argument.
static std::pair<std::string, int> releases(const Function *f) {
  if (!f || !f->isDeclaration()) return {"", -1};
  static const std::map<std::string, std::pair<std::string, int>> t = {
      {"free", {"c_heap", 0}}, {"realloc", {"c_heap", 0}},
      {"_ZdlPv", {"new", 0}}, {"_ZdlPvm", {"new", 0}}, {"_ZdlPvj", {"new", 0}}, {"_ZdlPvRKSt9nothrow_t", {"new", 0}},
      {"_ZdaPv", {"new_array", 0}}, {"_ZdaPvm", {"new_array", 0}}, {"_ZdaPvj", {"new_array", 0}}, {"_ZdaPvRKSt9nothrow_t", {"new_array", 0}},
      {"fclose", {"stdio", 0}}, {"pclose", {"pipe", 0}},
      {"close", {"fd", 0}}, {"_close", {"fd", 0}}, {"closesocket", {"fd", 0}},
      {"CloseHandle", {"handle", 0}},
  };
  auto it = t.find(f->getName().str());
  return it == t.end() ? std::make_pair(std::string(), -1) : it->second;
}
// Library routines that dereference a pointer argument (a use of a freed object).
static const std::map<std::string, std::vector<unsigned>> &derefs() {
  static const std::map<std::string, std::vector<unsigned>> t = {
      {"strcpy", {0, 1}}, {"strcat", {0, 1}}, {"strlen", {0}}, {"strcmp", {0, 1}}, {"strncpy", {0, 1}}, {"strncat", {0, 1}},
      {"wcscpy", {0, 1}}, {"wcscat", {0, 1}}, {"wcslen", {0}}, {"printf", {0}}, {"puts", {0}}, {"fputs", {0, 1}},
      {"fprintf", {0, 1}}, {"fgets", {0, 2}}, {"fputc", {1}}, {"fgetc", {0}}, {"fread", {3}}, {"fwrite", {3}}, {"fseek", {0}},
      {"ftell", {0}}, {"fflush", {0}}, {"feof", {0}}, {"fscanf", {0}},
  };
  return t;
}
// Arguments a printf-family call reads as strings (%s, %ls, %S) under a literal format.
static std::vector<unsigned> string_args(const CallBase *c, const Function *f) {
  static const std::map<std::string, unsigned> fmt = {{"printf", 0}, {"fprintf", 1}, {"sprintf", 1}, {"snprintf", 2},
                                                      {"wprintf", 0}, {"fwprintf", 1}, {"swprintf", 2}};
  std::vector<unsigned> out;
  auto it = fmt.find(f->getName().str());
  if (it == fmt.end() || c->arg_size() <= it->second) return out;
  auto *g = dyn_cast<GlobalVariable>(c->getArgOperand(it->second)->stripPointerCasts());
  if (!g || !g->isConstant() || !g->hasDefinitiveInitializer()) return out;
  auto *cda = dyn_cast<ConstantDataSequential>(g->getInitializer());
  if (!cda) return out;
  std::vector<uint64_t> ch; for (unsigned k = 0; k < cda->getNumElements(); ++k) ch.push_back(cda->getElementAsInteger(k));
  unsigned arg = it->second + 1;
  for (size_t k = 0; k < ch.size() && ch[k]; ++k) {
    if (ch[k] != '%') continue;
    ++k;
    if (k < ch.size() && ch[k] == '%') continue;
    bool wide = false;
    while (k < ch.size() && ch[k] && std::string("-+ #0").find(char(ch[k])) != std::string::npos) ++k;
    auto star = [&]() { if (k < ch.size() && ch[k] == '*') { ++arg; ++k; } else while (k < ch.size() && ch[k] >= '0' && ch[k] <= '9') ++k; };
    star();
    if (k < ch.size() && ch[k] == '.') { ++k; star(); }
    while (k < ch.size() && ch[k] && std::string("hlLqjzt").find(char(ch[k])) != std::string::npos) { if (ch[k] == 'l') wide = true; ++k; }
    if (k >= ch.size() || !ch[k]) break;
    char conv = char(ch[k]);
    if (conv == 's' || conv == 'S') out.push_back(arg);
    (void)wide;
    ++arg;
  }
  return out;
}

// Library routines that neither keep nor release a pointer or descriptor argument.
static bool non_retaining(const Function *f) {
  if (!f || !f->isDeclaration()) return false;
  static const std::set<std::string> s = {
      "strcpy", "strncpy", "strcat", "strncat", "strlen", "strcmp", "strncmp", "strchr", "strrchr", "strstr", "memcpy", "memmove",
      "memset", "memcmp", "wcscpy", "wcsncpy", "wcscat", "wcsncat", "wcslen", "wcscmp", "wmemset", "wmemcpy", "sprintf", "snprintf",
      "swprintf", "printf", "wprintf", "puts", "fputs", "fputws", "fprintf", "fwprintf", "fgets", "fgetws", "fputc", "fgetc", "getc",
      "putc", "fread", "fwrite", "fseek", "ftell", "rewind", "fflush", "feof", "ferror", "fscanf", "fileno", "read", "write", "lseek",
      "send", "recv", "atoi", "atol", "strtol", "strtoul", "strtod", "toupper", "tolower", "qsort", "ReadFile", "WriteFile",
  };
  return s.count(f->getName().str()) || isa<MemIntrinsic>(f) || f->getName().startswith("llvm.mem") ||
         f->getName().startswith("llvm.dbg") || f->getName().startswith("llvm.lifetime");
}

// The function a call reaches directly, also through a cast of the callee (K&R declarations).
static const Function *callee(const CallBase *c) {
  if (auto *f = c->getCalledFunction()) return f;
  return dyn_cast<Function>(c->getCalledOperand()->stripPointerCasts());
}

// A defined function every return of which is one of its parameters, unchanged (std::forward, std::move, ...).
static int returns_param(const Function *f) {
  if (!f || f->isDeclaration() || f->isVarArg()) return -1;
  int which = -1;
  for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
    auto *a = r->getReturnValue() ? dyn_cast<Argument>(r->getReturnValue()->stripPointerCasts()) : nullptr;
    if (!a || (which >= 0 && unsigned(which) != a->getArgNo())) return -1;
    which = a->getArgNo();
  }
  return which;
}

static bool is_cast(const Value *v) {
  return isa<BitCastInst>(v) || isa<PtrToIntInst>(v) || isa<IntToPtrInst>(v) || isa<AddrSpaceCastInst>(v) || isa<TruncInst>(v) ||
         isa<ZExtInst>(v) || isa<SExtInst>(v);
}
static const Value *strip(const Value *v) {
  for (unsigned k = 0; k < 16; ++k) {
    if (auto *c = dyn_cast<CastInst>(v)) { if (is_cast(c)) { v = c->getOperand(0); continue; } }
    if (auto *g = dyn_cast<GEPOperator>(v)) { if (g->hasAllZeroIndices()) { v = g->getPointerOperand(); continue; } }
    if (auto *ce = dyn_cast<ConstantExpr>(v)) if (ce->isCast()) { v = ce->getOperand(0); continue; }
    break;
  }
  return v;
}
static bool null_like(const Value *v) {
  v = strip(v);
  if (isa<ConstantPointerNull>(v) || isa<UndefValue>(v)) return true;
  if (auto *c = dyn_cast<ConstantInt>(v)) return c->isMinusOne() || c->isZero();   // -1 / 0: the failure value of open / socket
  return false;
}

// A slot of a function through which an instance reaches it.
struct Slot {
  enum K { Param, ParamCell, GlobalCell } k; unsigned arg = 0; const GlobalVariable *g = nullptr;
  bool operator<(const Slot &o) const { return std::tie(k, arg, g) < std::tie(o.k, o.arg, o.g); }
};
struct Summary {
  bool rel_all = false, rel_any = false, use_all = false, escape = false; std::string family; bool done = false;
  std::vector<const Instruction *> rel_sites, use_sites;     // where, inside the callee, the unavoidable event happens
  std::vector<const Instruction *> frame_ends;               // returns of callees that got the instance and kept no reference
};

struct Event { const Instruction *at; enum T { Release, Use } t; std::string family; std::vector<const Instruction *> sites; };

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
  // Values assumed non-null (the instance; claims are conditional on a valid instance).
  const std::set<const Value *> *nonnull = nullptr;
  // Successors that can be taken.
  void successors_of(const BasicBlock *bb, std::vector<const BasicBlock *> &out) {
    auto *t = bb->getTerminator();
    if (nonnull) if (auto *br = dyn_cast<BranchInst>(t)) if (br->isConditional())
      if (auto *cmp = dyn_cast<ICmpInst>(br->getCondition())) if (cmp->isEquality()) {
        const Value *a = cmp->getOperand(0), *b = cmp->getOperand(1);
        bool an = isa<ConstantPointerNull>(b->stripPointerCasts()) || (isa<ConstantInt>(b) && (cast<ConstantInt>(b)->isMinusOne() || cast<ConstantInt>(b)->isZero()));
        if (an && (nonnull->count(a) || nonnull->count(strip(a)))) {
          // eq null -> successor 1 is the non-null edge; ne null -> successor 0.
          out.push_back(br->getSuccessor(cmp->getPredicate() == ICmpInst::ICMP_EQ ? 1 : 0)); return;
        }
      }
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

struct Analysis {
  Module &m;
  const DataLayout &dl;
  Folder fold;
  // Does every path (in the decided CFG) from the entry to b pass a?
  bool dominates(const Instruction *a, const Instruction *b) {
    if (a->getFunction() != b->getFunction()) return false;
    if (a->getParent() == b->getParent()) {
      for (auto *x = a->getNextNode(); x; x = x->getNextNode()) if (x == b) return true;
      return false;
    }
    const BasicBlock *avoid = a->getParent(), *target = b->getParent();
    // Never vacuously: b must be reachable at all in the decided CFG.
    {
      std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work{&a->getFunction()->getEntryBlock()};
      bool found = false;
      while (!work.empty() && !found) {
        auto *bb = work.back(); work.pop_back();
        if (bb == target) { found = true; break; }
        if (!seen.insert(bb).second) continue;
        std::vector<const BasicBlock *> next; fold.successors_of(bb, next);
        for (auto *s : next) work.push_back(s);
      }
      if (!found) return false;
    }
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work{&a->getFunction()->getEntryBlock()};
    if (work[0] == avoid) return true;
    while (!work.empty()) {
      auto *bb = work.back(); work.pop_back();
      if (bb == target) return false;
      if (bb == avoid || !seen.insert(bb).second) continue;
      std::vector<const BasicBlock *> next; fold.successors_of(bb, next);
      for (auto *s : next) work.push_back(s);
    }
    return true;
  }
  std::map<const Function *, std::unique_ptr<DominatorTree>> doms;
  std::map<std::pair<const Function *, Slot>, Summary> sums;
  std::vector<const Instruction *> frame_ends;     // collected by events() for the current producer

  DominatorTree &dom(const Function *f) {
    auto &t = doms[f];
    if (!t) t.reset(new DominatorTree(*const_cast<Function *>(f)));
    return *t;
  }
  // Reached on every path from the entry that returns (paths ending in unreachable ignored).
  bool unavoidable(const Instruction *i) {
    const BasicBlock *target = i->getParent();
    std::set<const BasicBlock *> seen;
    std::vector<const BasicBlock *> work{&i->getFunction()->getEntryBlock()};
    while (!work.empty()) {
      auto *bb = work.back(); work.pop_back();
      if (bb == target || !seen.insert(bb).second) continue;
      if (isa<ReturnInst>(bb->getTerminator()) || isa<ResumeInst>(bb->getTerminator())) return false;
      std::vector<const BasicBlock *> next; fold.successors_of(bb, next);
      for (auto *s : next) work.push_back(s);
    }
    return true;
  }
  bool reaches(const BasicBlock *from, const BasicBlock *to) {
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work;
    { std::vector<const BasicBlock *> next; fold.successors_of(from, next); for (auto *s : next) work.push_back(s); }
    while (!work.empty()) {
      auto *bb = work.back(); work.pop_back();
      if (bb == to) return true;
      if (!seen.insert(bb).second) continue;
      std::vector<const BasicBlock *> next; fold.successors_of(bb, next);
      for (auto *s : next) work.push_back(s);
    }
    return false;
  }

  // ---- private cells: every use of the object is a load, a store into it, a cast/GEP,
  // a null test, or an argument of a defined function (then its parameter is a ParamCell slot).
  bool private_cell(const Value *base, std::vector<const Value *> &addrs) {
    if (auto *g = dyn_cast<GlobalVariable>(base)) {
      if (g->isThreadLocal() || !g->hasDefinitiveInitializer() || g->isConstant() || !g->getInitializer()->isNullValue()) return false;
      if (!g->hasLocalLinkage() && !closed_program) return false;      // other units may write it
    } else if (!isa<AllocaInst>(base)) return false;
    std::vector<const Value *> work{base};
    std::set<const Value *> seen;
    while (!work.empty()) {
      auto *v = work.back(); work.pop_back();
      if (!seen.insert(v).second) continue;
      addrs.push_back(v);
      for (auto *u : v->users()) {
        if (isa<LoadInst>(u)) continue;
        if (auto *s = dyn_cast<StoreInst>(u)) { if (s->getValueOperand() == v) return false; continue; }
        if (isa<BitCastInst>(u) || (isa<GEPOperator>(u) && cast<GEPOperator>(u)->hasAllZeroIndices()) ||
            (isa<ConstantExpr>(u) && cast<ConstantExpr>(u)->isCast())) { work.push_back(u); continue; }
        if (auto *ii = dyn_cast<IntrinsicInst>(u)) {
          auto id = ii->getIntrinsicID();
          if (id == Intrinsic::lifetime_start || id == Intrinsic::lifetime_end || id == Intrinsic::dbg_declare) continue;
          return false;
        }
        if (auto *c = dyn_cast<CallBase>(u)) {
          auto *f = c->getCalledFunction();
          if (!f || f->isDeclaration() || f->isVarArg() || c->getCalledOperand() == v) return false;
          for (unsigned k = 0; k < c->arg_size(); ++k) if (c->getArgOperand(k) == v && f->getArg(k)->hasByValAttr()) return false;
          continue;
        }
        if (isa<ICmpInst>(u)) continue;
        return false;
      }
    }
    return true;
  }

  // ---- values of an instance inside function F, starting from 'roots'.
  // pure: a PHI / select mixes only aliases and null; impure aliases are not used for must events.
  struct Values { std::set<const Value *> pure, any, cells, derived; bool escape = false, global = false; };
  void spread(const Function *F, const std::vector<const Value *> &roots, Values &v) {
    std::vector<const Value *> work(roots.begin(), roots.end());
    for (auto *r : roots) { v.pure.insert(r); v.any.insert(r); }
    while (!work.empty()) {
      auto *x = work.back(); work.pop_back();
      for (auto *u : x->users()) {
        auto *ui = dyn_cast<Instruction>(u);
        if (!ui || ui->getFunction() != F) continue;
        if (is_cast(ui) || (isa<GetElementPtrInst>(ui) && cast<GetElementPtrInst>(ui)->hasAllZeroIndices())) {
          if (v.any.insert(ui).second) { if (v.pure.count(x)) v.pure.insert(ui); work.push_back(ui); }
          continue;
        }
        // Derived pointers (offsets, ptrtoint arithmetic) keep the object reachable: aliases for
        // escapes, never for release / use events.
        if ((isa<GetElementPtrInst>(ui) && cast<GetElementPtrInst>(ui)->getPointerOperand() == x) ||
            (isa<BinaryOperator>(ui) && x->getType()->isIntegerTy() && isa<PtrToIntInst>(x))) {
          if (v.any.insert(ui).second) { v.derived.insert(ui); work.push_back(ui); }
          continue;
        }
        if (isa<PHINode>(ui) || isa<SelectInst>(ui)) {
          bool pure = true;
          if (auto *phi = dyn_cast<PHINode>(ui)) { for (auto &in : phi->incoming_values()) if (!v.pure.count(in.get()) && !null_like(in.get()) && in.get() != phi) pure = false; }
          else { auto *s = cast<SelectInst>(ui); if (s->getCondition() == x) continue;
                 for (auto *in : {s->getTrueValue(), s->getFalseValue()}) if (!v.pure.count(in) && !null_like(in)) pure = false; }
          bool fresh = v.any.insert(ui).second;
          if (pure && v.pure.insert(ui).second) fresh = true;
          if (fresh) work.push_back(ui);
          continue;
        }
        if (auto *s = dyn_cast<StoreInst>(ui)) {
          if (s->getValueOperand() != x) continue;           // a store through the pointer is a use, not an escape
          std::vector<const Value *> addrs;
          const Value *base = s->getPointerOperand()->stripPointerCasts();
          if (!private_cell(base, addrs)) { v.escape = true; continue; }
          for (auto *a : addrs) v.cells.insert(strip(a));
          v.cells.insert(base);
          if (isa<GlobalVariable>(base)) v.global = true;     // still reachable after the frame ends
          // Loads of the cell are values of the instance when no other non-null value is stored there.
          bool only = true;
          for (auto *a : addrs) for (auto *au : a->users()) if (auto *st = dyn_cast<StoreInst>(au))
            if (st->getPointerOperand() == a && !v.any.count(st->getValueOperand()) && !null_like(st->getValueOperand()) &&
                st->getValueOperand() != x) only = false;
          for (auto *a : addrs) for (auto *au : a->users()) if (auto *ld = dyn_cast<LoadInst>(au)) if (ld->getFunction() == F)
            if (v.any.insert(ld).second) { if (only && v.pure.count(x)) v.pure.insert(ld); work.push_back(ld); }
          continue;
        }
        if (isa<ReturnInst>(ui)) { v.escape = true; continue; }
        // Into an aggregate or vector value (a struct returned by value, after SROA / inlining): not followed,
        // so the instance may live on through it.
        if (isa<InsertValueInst>(ui) || isa<InsertElementInst>(ui) || isa<ShuffleVectorInst>(ui)) { v.escape = true; continue; }
        if (auto *c = dyn_cast<CallBase>(ui)) {
          int k = returns_param(callee(c));
          if (k >= 0 && unsigned(k) < c->arg_size() && c->getArgOperand(k) == x && v.any.insert(c).second) {
            if (v.pure.count(x)) v.pure.insert(c);
            work.push_back(c);
          }
        }
      }
    }
  }
  // Addresses of cells holding the instance, closed under casts and identity calls in F.
  void close_cells(const Function *F, Values &v) {
    for (bool changed = true; changed;) {
      changed = false;
      for (auto &b : *F) for (auto &i : b) {
        const Value *src = nullptr;
        if (is_cast(&i) || (isa<GetElementPtrInst>(&i) && cast<GetElementPtrInst>(&i)->hasAllZeroIndices())) src = i.getOperand(0);
        else if (auto *c = dyn_cast<CallBase>(&i)) { int k = returns_param(callee(c)); if (k >= 0 && unsigned(k) < c->arg_size()) src = c->getArgOperand(k); }
        if (src && v.cells.count(strip(src)) && v.cells.insert(&i).second) changed = true;
      }
    }
  }

  // ---- events of the instance values in F (direct, and through callee summaries)
  void events(const Function *F, Values &v, std::vector<Event> &out, bool &rel_any, bool &escape, unsigned depth) {
    close_cells(F, v);
    for (auto &b : *F) for (auto &i : b) {
      if (auto *l = dyn_cast<LoadInst>(&i)) { if (v.pure.count(l->getPointerOperand())) out.push_back({&i, Event::Use, ""}); continue; }
      if (auto *s = dyn_cast<StoreInst>(&i)) { if (v.pure.count(s->getPointerOperand())) out.push_back({&i, Event::Use, ""}); continue; }
      auto *c = dyn_cast<CallBase>(&i);
      if (!c) continue;
      auto *f = callee(c);
      if (f && !f->isVarArg() && c->arg_size() != f->arg_size()) f = nullptr;     // mismatched K&R call
      for (unsigned k = 0; k < c->arg_size(); ++k) {
        const Value *a = c->getArgOperand(k);
        bool val = v.any.count(a) > 0, pure = v.pure.count(a) > 0;
        if (v.derived.count(a)) {                // a pointer into the object: only its escape matters
          if (!f || (!f->isDeclaration() ? false : !non_retaining(f))) { if (!f || !f->getName().startswith("llvm.")) escape = true; }
          else if (!f->isDeclaration()) { Summary &s = summary(f, Slot{Slot::Param, k, nullptr}, depth + 1); escape |= s.escape || s.rel_any; }
          continue;
        }
        // A pointer to a cell holding the instance.
        bool cell = !val && (v.cells.count(a) || v.cells.count(strip(a)));
        // An identity call only forwards the value or the cell address; it is not an event.
        if (returns_param(f) == int(k)) continue;
        if (!val && !cell) continue;
        if (!f) { escape = true; continue; }
        // The address of a cell holding the instance, given to a routine without a body: it may copy or keep it.
        if (cell && f->isDeclaration()) { escape = true; continue; }
        auto rel = releases(f);
        if (val && rel.second == int(k)) { rel_any = true; if (pure) out.push_back({&i, Event::Release, rel.first}); continue; }
        if (f->isDeclaration()) {
          auto it = derefs().find(f->getName().str());
          if (val && it != derefs().end()) for (unsigned d : it->second) if (d == k && pure) out.push_back({&i, Event::Use, ""});
          if (val && pure) for (unsigned d : string_args(c, f)) if (d == k) out.push_back({&i, Event::Use, ""});
          if (!non_retaining(f) && !f->getName().startswith("llvm.")) escape = true;
          continue;
        }
        if (f->isVarArg() || depth >= 5) { escape = true; continue; }
        Slot sl{val ? Slot::Param : Slot::ParamCell, k, nullptr};
        Summary &s = summary(f, sl, depth + 1);
        rel_any |= s.rel_any; escape |= s.escape;
        if (!s.rel_any && !s.escape) frame_ends.insert(frame_ends.end(), s.frame_ends.begin(), s.frame_ends.end());
        if (pure || cell) {
          if (s.use_all) out.push_back({&i, Event::Use, "", s.use_sites});
          if (s.rel_all) out.push_back({&i, Event::Release, s.family, s.rel_sites});
        }
      }
      // Global cells read by a callee.
      if (f && !f->isDeclaration() && depth < 5)
        for (auto *x : v.cells) if (auto *g = dyn_cast<GlobalVariable>(x)) {
          Summary &s = summary(f, Slot{Slot::GlobalCell, 0, g}, depth + 1);
          rel_any |= s.rel_any; escape |= s.escape;
          if (s.use_all) out.push_back({&i, Event::Use, "", s.use_sites});
          if (s.rel_all) out.push_back({&i, Event::Release, s.family, s.rel_sites});
        }
    }
  }

  Summary &summary(const Function *f, Slot sl, unsigned depth) {
    auto key = std::make_pair(f, sl);
    auto it = sums.find(key);
    if (it != sums.end()) return it->second;
    Summary &s = sums[key];
    s.rel_any = true; s.escape = true;                  // provisional for recursion: assume the worst
    std::vector<const Value *> roots;
    if (sl.k == Slot::Param) roots.push_back(f->getArg(sl.arg));
    else {
      const Value *base = sl.k == Slot::ParamCell ? (const Value *)f->getArg(sl.arg) : (const Value *)sl.g;
      std::vector<const Value *> work{base}; std::set<const Value *> seen;
      while (!work.empty()) {
        auto *x = work.back(); work.pop_back();
        if (!seen.insert(x).second) continue;
        for (auto *u : x->users()) {
          if (auto *ld = dyn_cast<LoadInst>(u)) { if (ld->getFunction() == f) roots.push_back(ld); continue; }
          if (isa<BitCastInst>(u) || (isa<GEPOperator>(u) && cast<GEPOperator>(u)->hasAllZeroIndices())) work.push_back(u);
          if (auto *c = dyn_cast<CallBase>(u)) {                     // forwarded address of the same cell
            int k = returns_param(callee(c));
            if (k >= 0 && unsigned(k) < c->arg_size() && c->getArgOperand(k) == x) work.push_back(c);
          }
        }
      }
      // A store into the cell inside the callee replaces the instance: give up on this slot.
      for (auto *x : seen) for (auto *u : x->users()) if (auto *st = dyn_cast<StoreInst>(u))
        if (st->getPointerOperand() == x && st->getFunction() == f && !null_like(st->getValueOperand())) { s.done = true; return s; }
    }
    Values v;
    // The cell itself holds the instance: passing its address on is an event too.
    if (sl.k == Slot::ParamCell) v.cells.insert(f->getArg(sl.arg));
    if (sl.k == Slot::GlobalCell) { v.cells.insert(sl.g); v.global = true; }
    spread(f, roots, v);
    std::vector<Event> ev; bool rel_any = false, escape = v.escape || v.global;
    auto outer_ends = std::move(frame_ends); frame_ends.clear();
    events(f, v, ev, rel_any, escape, depth);
    Summary r; r.rel_any = rel_any; r.escape = escape; r.done = true;
    r.frame_ends = std::move(frame_ends);
    frame_ends = std::move(outer_ends);
    auto *saved = fold.nonnull; fold.nonnull = &v.any;
    std::vector<bool> must; for (auto &e : ev) must.push_back(unavoidable(e.at));
    fold.nonnull = saved;
    if (!rel_any && !escape) {
      for (auto &b : *f) if (auto *ret = dyn_cast<ReturnInst>(b.getTerminator())) r.frame_ends.push_back(ret);
    }
    for (size_t k = 0; k < ev.size(); ++k) if (must[k]) { auto &e = ev[k];
      auto &sites = e.t == Event::Release ? r.rel_sites : r.use_sites;
      if (e.sites.empty()) sites.push_back(e.at); else sites.insert(sites.end(), e.sites.begin(), e.sites.end());
      if (e.t == Event::Release) { r.rel_all = true; r.family = e.family; }
      else r.use_all = true;
    }
    return s = r;
  }

  // Producer of a fresh instance: an acquiring call, or a defined function whose returns are all
  // acquiring calls of one family (its own SSA values only).
  // Unavoidable releases, inside a producing callee, of the instance it returns.
  std::map<const CallBase *, std::vector<const Instruction *>> released_inside;
  std::string produced(const CallBase *c, unsigned depth = 0) {
    auto *f = callee(c);
    std::string fam = acquires(f);
    if (!fam.empty() || !f || f->isDeclaration() || f->isVarArg() || depth > 3) return fam;
    std::string got;
    for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
      if (!r->getReturnValue()) return "";
      auto *rc = dyn_cast<CallBase>(strip(r->getReturnValue()));
      std::string one = rc ? produced(rc, depth + 1) : "";
      if (one.empty() || (!got.empty() && got != one)) return "";
      got = one;
      // The callee must not keep the instance anywhere but in its return value.
      {
        Values w; spread(f, {rc}, w);
        bool kept = false;
        for (auto *x : w.any) for (auto *u : x->users()) {
          if (auto *st = dyn_cast<StoreInst>(u)) if (st->getValueOperand() == x) {
            std::vector<const Value *> addrs;
            if (!private_cell(st->getPointerOperand()->stripPointerCasts(), addrs) ||
                isa<GlobalVariable>(st->getPointerOperand()->stripPointerCasts())) kept = true;
          }
          if (auto *cb = dyn_cast<CallBase>(u)) {
            auto *g = callee(cb);
            if (g && releases(g).second >= 0) continue;
            if (!g || (g->isDeclaration() && !non_retaining(g) && !g->getName().startswith("llvm."))) kept = true;
            else if (g && !g->isDeclaration() && returns_param(g) < 0)
              for (unsigned k = 0; k < cb->arg_size(); ++k) if (cb->getArgOperand(k) == x) {
                Summary &sm = summary(g, Slot{Slot::Param, k, nullptr}, depth + 2);
                if (sm.escape) kept = true;
              }
          }
        }
        if (kept) return "";
      }
      // Did the callee release this instance before returning it?
      if (depth == 0 && rc) {
        Values v; spread(f, {rc}, v);
        std::vector<Event> ev; bool ra = false, es = false;
        events(f, v, ev, ra, es, 1);
        auto *saved = fold.nonnull; fold.nonnull = &v.any;
        for (auto &e : ev) if (e.t == Event::Release && unavoidable(e.at)) {
          auto &dst = released_inside[c];
          if (e.sites.empty()) dst.push_back(e.at); else dst.insert(dst.end(), e.sites.begin(), e.sites.end());
        }
        fold.nonnull = saved;
      }
    }
    // The callee must not keep the instance anywhere else.
    return got;
  }
};

// In IR before mem2reg: the producer call at 'where' whose only use is one store S1 into a local
// slot X, and stores S2 into X that S1 dominates with no load of X on the way (the reference dies at S2).
static std::vector<const Instruction *> overwrites(Module &m, const json::Array &where) {
  std::vector<const Instruction *> out;
  if (where.size() < 3) return out;
  for (auto &f : m) for (auto &b : f) for (auto &i : b) {
    auto p = pos(i);
    if (p.size() < 3 || !isa<CallBase>(&i) || !(p[0] == where[0]) || !(p[1] == where[1]) || !(p[2] == where[2])) continue;
    if (!i.hasOneUse()) continue;
    auto *s1 = dyn_cast<StoreInst>(*i.user_begin());
    if (!s1 || s1->getValueOperand() != &i) continue;
    auto *slot = dyn_cast<AllocaInst>(s1->getPointerOperand());
    if (!slot) continue;
    DominatorTree dt(f);
    for (auto *u : slot->users()) {
      auto *s2 = dyn_cast<StoreInst>(u);
      if (!s2 || s2 == s1 || s2->getPointerOperand() != slot || !dt.dominates(s1, s2)) continue;
      // No load of the slot on any path from S1 to S2: same block, between them, or anywhere reachable from S1 before S2.
      bool loaded = false;
      if (s1->getParent() == s2->getParent()) {
        for (auto *x = s1->getNextNode(); x && x != s2; x = x->getNextNode())
          if (auto *l = dyn_cast<LoadInst>(x)) if (l->getPointerOperand() == slot) loaded = true;
      } else {
        for (auto *lu : slot->users()) if (auto *l = dyn_cast<LoadInst>(lu))
          if (dt.dominates(s1, l) && !dt.dominates(s2, l)) loaded = true;
      }
      if (!loaded) out.push_back(s2);
    }
  }
  return out;
}

// In IR before mem2reg: is the result of the call at 'where' never used (not even stored to a variable)?
static bool discarded(Module &m, const json::Array &where) {
  if (where.size() < 3) return false;
  for (auto &f : m) for (auto &b : f) for (auto &i : b) {
    auto p = pos(i);
    if (p.size() >= 3 && isa<CallBase>(&i) && p[0] == where[0] && p[1] == where[1] && p[2] == where[2]) return i.use_empty();
  }
  return false;
}

// The call whose result a branch condition is, when that result is a random value: rand / random, or a defined
// function every return of which is such a value, through comparisons and arithmetic with constants.
static const CallBase *input_call(const Value *v, unsigned d = 0) {
  if (d > 6) return nullptr;
  if (auto *c = dyn_cast<CastInst>(v)) return input_call(c->getOperand(0), d + 1);
  if (auto *b = dyn_cast<BinaryOperator>(v)) {
    if (isa<ConstantInt>(b->getOperand(1))) return input_call(b->getOperand(0), d + 1);
    if (isa<ConstantInt>(b->getOperand(0))) return input_call(b->getOperand(1), d + 1);
    return nullptr;
  }
  if (auto *cmp = dyn_cast<ICmpInst>(v)) {
    if (isa<ConstantInt>(cmp->getOperand(1))) return input_call(cmp->getOperand(0), d + 1);
    if (isa<ConstantInt>(cmp->getOperand(0))) return input_call(cmp->getOperand(1), d + 1);
    return nullptr;
  }
  auto *c = dyn_cast<CallBase>(v);
  auto *f = c ? dyn_cast<Function>(c->getCalledOperand()->stripPointerCasts()) : nullptr;
  if (!f) return nullptr;
  auto rnd_decl = [](const Function *g) { return g && g->isDeclaration() && (g->getName() == "rand" || g->getName() == "random"); };
  if (f->isDeclaration()) return rnd_decl(f) ? c : nullptr;
  bool any = false;
  for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
    if (!r->getReturnValue()) return nullptr;
    std::function<bool(const Value *, unsigned)> rnd = [&](const Value *x, unsigned k) -> bool {
      if (k > 6) return false;
      if (auto *cc = dyn_cast<CastInst>(x)) return rnd(cc->getOperand(0), k + 1);
      if (auto *bo = dyn_cast<BinaryOperator>(x)) return (isa<ConstantInt>(bo->getOperand(1)) && rnd(bo->getOperand(0), k + 1)) ||
                                                         (isa<ConstantInt>(bo->getOperand(0)) && rnd(bo->getOperand(1), k + 1));
      auto *q = dyn_cast<CallBase>(x);
      return q && rnd_decl(dyn_cast<Function>(q->getCalledOperand()->stripPointerCasts()));
    };
    if (!rnd(r->getReturnValue(), 0)) return nullptr;
    any = true;
  }
  return any ? c : nullptr;
}

int main(int argc, char **argv) {
  if (argc != 2 && argc != 3) return 2;
  LLVMContext ctx; SMDiagnostic err;
  auto mod = parseIRFile(argv[1], err, ctx);
  if (!mod) { err.print(argv[0], errs()); return 2; }
  std::unique_ptr<Module> unpromoted_mod;
  if (argc == 3) { unpromoted_mod = parseIRFile(argv[2], err, ctx); if (!unpromoted_mod) { err.print(argv[0], errs()); return 2; } }
  Module *unpromoted = unpromoted_mod.get();
  { auto *mf = mod->getFunction("main"); closed_program = mf && !mf->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM"); }
  Analysis A{*mod, mod->getDataLayout(), Folder{}, {}, {}};
  A.fold.closed = closed_program;
  json::Array out;
  auto emit = [&](const Instruction &i, const char *kind, json::Object d) {
    auto w = pos(i); if (w.empty()) return;
    d["where"] = std::move(w); d["kind"] = kind; out.push_back(std::move(d));
  };
  // CWE 401: realloc(p, n) whose failure loses p. p is a block this function allocated, every use of it is one that
  // keeps no copy (a comparison, a load or store through it, a string / memory / output routine), the result is
  // tested against NULL, and no use of p is reachable from the call: on the failure path (the result NULL, p still
  // allocated) nothing refers to p any more. A failure path that ends the program (exit, abort) is not judged.
  auto realloc_failure = [&](const CallBase *r) {
    const Value *p = r->getArgOperand(0)->stripPointerCasts();
    auto *pc = dyn_cast<CallBase>(p);
    if (!pc || !callee(pc) || !callee(pc)->isDeclaration()) return;
    StringRef pn = callee(pc)->getName();
    if (pn != "malloc" && pn != "calloc" && pn != "realloc") return;
    static const std::set<std::string> nocopy = {"strcpy", "strncpy", "strcat", "strncat", "memcpy", "memmove", "memset", "strlen",
                                                 "printf", "puts", "fputs", "wcscpy", "wcsncpy", "wcscat", "wcslen", "wprintf", "fputws",
                                                 "llvm.memcpy.p0i8.p0i8.i64", "llvm.memset.p0i8.i64", "llvm.memmove.p0i8.p0i8.i64"};
    const BasicBlock *rb = r->getParent();
    auto reachable = [&](const Instruction *u) {
      if (u->getParent() == rb) { for (auto *x = r->getNextNode(); x; x = x->getNextNode()) if (x == u) return true; }
      std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> w(succ_begin(rb), succ_end(rb));
      while (!w.empty()) { auto *x = w.back(); w.pop_back(); if (x == u->getParent()) return true; if (seen.insert(x).second) for (auto *y : successors(x)) w.push_back(y); }
      return false;
    };
    bool ok = true;
    std::function<void(const Value *, unsigned)> uses = [&](const Value *v, unsigned d) {
      for (auto *u : v->users()) {
        if (!ok) return;
        auto *ui = dyn_cast<Instruction>(u);
        if (!ui) { ok = false; return; }
        if (ui == r) continue;
        if (reachable(ui)) { ok = false; return; }                 // p is still referred to after the call
        if (isa<BitCastInst>(ui) || isa<GetElementPtrInst>(ui)) { if (d > 6) { ok = false; return; } uses(ui, d + 1); continue; }
        if (isa<ICmpInst>(ui) || isa<LoadInst>(ui) || isa<DbgInfoIntrinsic>(ui)) continue;
        if (auto *st = dyn_cast<StoreInst>(ui)) { if (st->getValueOperand() == v) ok = false; continue; }
        if (auto *cc = dyn_cast<CallBase>(ui)) { auto *g = callee(cc); if (g && g->isDeclaration() && nocopy.count(g->getName().str())) continue; }
        ok = false;
      }
    };
    uses(p, 0);
    if (!ok) return;
    // the NULL test of the result, and its failure edge
    const ICmpInst *test = nullptr; const BasicBlock *fail = nullptr;
    std::vector<const Value *> names{r};
    for (auto *u : r->users()) if (isa<BitCastInst>(u)) names.push_back(u);
    for (auto *n : names) for (auto *u : n->users()) if (auto *cmp = dyn_cast<ICmpInst>(u))
      if (cmp->isEquality() && (isa<ConstantPointerNull>(cmp->getOperand(0)) || isa<ConstantPointerNull>(cmp->getOperand(1))))
        for (auto *cu : cmp->users()) if (auto *br = dyn_cast<BranchInst>(cu)) if (br->isConditional()) {
          test = cmp; fail = br->getSuccessor(cmp->getPredicate() == CmpInst::ICMP_EQ ? 0 : 1);
        }
    if (!test || !fail) return;
    // a failure path that ends the program
    const BasicBlock *x = fail;
    for (unsigned k = 0; x && k < 8; ++k) {
      for (auto &ins : *x) if (auto *cc = dyn_cast<CallBase>(&ins)) if (auto *g = callee(cc))
        if (g->getName() == "exit" || g->getName() == "abort" || g->getName() == "_exit" || g->getName() == "__assert_fail" || g->doesNotReturn()) return;
      if (isa<UnreachableInst>(x->getTerminator())) return;
      x = x->getUniqueSuccessor();
    }
    emit(*r, "realloc_failure_leak", json::Object{{"original", pos(*pc)}, {"null_test", pos(*test)}});
  };
  for (auto &F : *mod) {
    if (F.isDeclaration()) continue;
    // Blocks reachable in the decided CFG only.
    std::set<const BasicBlock *> live; { std::vector<const BasicBlock *> w{&F.getEntryBlock()};
      while (!w.empty()) { auto *b = w.back(); w.pop_back(); if (!live.insert(b).second) continue;
        std::vector<const BasicBlock *> next; A.fold.successors_of(b, next); for (auto *s : next) w.push_back(s); } }
    for (auto &b : F) {
      if (!live.count(&b)) continue;
      for (auto &i : b) {
        auto *c = dyn_cast<CallBase>(&i);
        if (!c) continue;
        if (callee(c) && callee(c)->getName() == "realloc" && c->arg_size() == 2) realloc_failure(c);
        std::string fam = A.produced(c);
        if (fam.empty()) continue;
        Analysis::Values v; A.spread(&F, {c}, v);
        std::vector<Event> ev; bool rel_any = false, escape = v.escape || v.global;
        A.frame_ends.clear();
        A.events(&F, v, ev, rel_any, escape, 0);
        auto inside = A.released_inside.find(c);
        if (inside != A.released_inside.end() && !inside->second.empty()) {
          ev.push_back({c, Event::Release, fam, inside->second});
          rel_any = true;
        }

        // Non-null is assumed only for values that exist after the producer ran.
        std::set<const Value *> after;
        { DominatorTree &dt = A.dom(&F);
          for (auto *x : v.any) { auto *xi = dyn_cast<Instruction>(x); if (xi && (xi == &i || dt.dominates(&i, xi))) after.insert(x); } }
        A.fold.nonnull = &after;
        // Family of every release.
        for (auto &e : ev)
          if (e.t == Event::Release && !e.family.empty() && e.family != fam && live.count(e.at->getParent())) {
            emit(*e.at, "release_family_mismatch", json::Object{{"producer", pos(i)}, {"family", fam}, {"release_family", e.family}});
            for (auto *x : e.sites) emit(*x, "release_family_mismatch", json::Object{{"producer", pos(i)}, {"family", fam}, {"release_family", e.family}, {"call", pos(*e.at)}});
          }
        // Ordered pairs.
        for (auto &e1 : ev) {
          bool at_producer = e1.at == &i;
          if (e1.t != Event::Release || !live.count(e1.at->getParent()) || (!at_producer && !A.dominates(&i, e1.at))) continue;
          if (A.reaches(e1.at->getParent(), i.getParent())) continue;     // the producer may run again after e1
          for (auto &e2 : ev) {
            if (e2.at == e1.at || !live.count(e2.at->getParent()) || !A.dominates(e1.at, e2.at)) continue;
            const char *kind = e2.t == Event::Release ? "double_release" : "use_after_release";
            emit(*e2.at, kind, json::Object{{"producer", pos(i)}, {"family", fam}, {"first_release", pos(*e1.at)}, {"role", "second"}});
            for (auto *x : e2.sites) emit(*x, kind, json::Object{{"producer", pos(i)}, {"family", fam}, {"first_release", pos(*e1.at)}, {"role", "second_inside_callee"}, {"call", pos(*e2.at)}});
            // The same claim, at the release that starts it.
            emit(*e1.at, kind, json::Object{{"producer", pos(i)}, {"family", fam}, {"then", pos(*e2.at)}, {"role", "first"}});
            for (auto *x : e1.sites) emit(*x, kind, json::Object{{"producer", pos(i)}, {"family", fam}, {"then", pos(*e2.at)}, {"role", "first_inside_callee"}, {"call", pos(*e1.at)}});
          }
        }
        // CWE 415 / 416 on some path: after a release of the instance, a path reaches a release or dereference whose
        // operand is the instance on that path (through phis, by the predecessor the path came from), the producer
        // does not run again in between, and every branch on the path is decided by constants or tests the result
        // of a different random call (each can go either way independently).
        for (auto &e1 : ev) {
          if (e1.t != Event::Release || !live.count(e1.at->getParent())) continue;
          if (e1.at != &i && !A.dominates(&i, e1.at)) continue;
          if (A.reaches(e1.at->getParent(), i.getParent())) continue;
          std::map<const BasicBlock *, const BasicBlock *> pred; std::set<const BasicBlock *> onpath; std::set<const CallBase *> used;
          unsigned steps = 0; const Instruction *hit = nullptr; bool hit_release = false;
          auto resolves = [&](const Value *a) -> bool {
            for (unsigned k = 0; k < 16 && a; ++k) {
              a = a->stripPointerCasts();
              if (a == &i) return true;
              auto *phi = dyn_cast<PHINode>(a);
              if (!phi) return false;
              auto it = pred.find(phi->getParent());
              if (it == pred.end() || !it->second || phi->getBasicBlockIndex(it->second) < 0) return false;
              a = phi->getIncomingValueForBlock(it->second);
            }
            return false;
          };
          auto object_of = [&](const Value *p) { APInt o(64, 0); return p->stripAndAccumulateConstantOffsets(A.dl, o, true); };
          std::function<void(const BasicBlock *, const Instruction *)> dfs = [&](const BasicBlock *b, const Instruction *from) {
            if (++steps > 4000 || hit) return;
            for (auto *x = from; x; x = x->getNextNode()) {
              if (x == &i) return;                                          // the producer runs again
              if (auto *cc = dyn_cast<CallBase>(x)) {
                auto *g = callee(cc);
                if (g && (g->doesNotReturn() || g->getName() == "exit" || g->getName() == "abort")) return;
                if (g && g->isDeclaration()) {
                  auto rel = releases(g);
                  if (rel.second >= 0 && unsigned(rel.second) < cc->arg_size() && resolves(cc->getArgOperand(rel.second))) { hit = x; hit_release = true; return; }
                  auto it = derefs().find(g->getName().str());
                  if (it != derefs().end()) for (unsigned d : it->second) if (d < cc->arg_size() && resolves(cc->getArgOperand(d))) { hit = x; return; }
                  for (unsigned d : string_args(cc, g)) if (d < cc->arg_size() && resolves(cc->getArgOperand(d))) { hit = x; return; }
                }
              }
              if (auto *ld = dyn_cast<LoadInst>(x)) if (resolves(object_of(ld->getPointerOperand()))) { hit = x; return; }
              if (auto *st = dyn_cast<StoreInst>(x)) if (resolves(object_of(st->getPointerOperand()))) { hit = x; return; }
            }
            std::vector<const BasicBlock *> next; A.fold.successors_of(b, next);
            onpath.insert(b);
            auto go = [&](const BasicBlock *s2) {
              if (onpath.count(s2) || hit) return;
              auto had = pred.find(s2); const BasicBlock *old = had == pred.end() ? nullptr : had->second;
              pred[s2] = b; dfs(s2, &s2->front()); if (!hit) pred[s2] = old;
            };
            if (next.size() == 1) go(next[0]);
            else if (next.size() == 2) {
              auto *br = dyn_cast<BranchInst>(b->getTerminator());
              const CallBase *src = br && br->isConditional() ? input_call(br->getCondition()) : nullptr;
              if (src && !used.count(src)) { used.insert(src); for (auto *s2 : next) go(s2); used.erase(src); }
            }
            onpath.erase(b);
          };
          dfs(e1.at->getParent(), e1.at->getNextNode());
          if (!hit) continue;
          bool dominated = false;
          for (auto &e2 : ev) if (e2.at == hit && A.dominates(e1.at, e2.at)) dominated = true;
          if (dominated) continue;                                         // already claimed above
          const char *kind = hit_release ? "double_release" : "use_after_release";
          emit(*hit, kind, json::Object{{"producer", pos(i)}, {"family", fam}, {"first_release", pos(*e1.at)}, {"role", "second_on_some_path"}});
          // ... and at each inlined call site of it (a support routine's dereference, in the case's call of it)
          for (DILocation *l = hit->getDebugLoc() ? hit->getDebugLoc()->getInlinedAt() : nullptr; l; l = l->getInlinedAt()) {
            SmallString<256> path;
            if (!sys::path::is_absolute(l->getFilename())) path = l->getDirectory();
            sys::path::append(path, l->getFilename()); sys::path::remove_dots(path, true);
            out.push_back(json::Object{{"where", json::Array{path.str().str(), int64_t(l->getLine()), int64_t(l->getColumn())}}, {"kind", kind},
                                       {"producer", pos(i)}, {"family", fam}, {"first_release", pos(*e1.at)}, {"role", "second_on_some_path_call_site"}});
          }
          emit(*e1.at, kind, json::Object{{"producer", pos(i)}, {"family", fam}, {"then", pos(*hit)}, {"role", "first_on_some_path"}});
        }
        A.fold.nonnull = nullptr;
        // CWE 401 / 772 / 775: released on some paths only. A path from the producer to a return of the function
        // releases nothing, and every branch on it is decided by constants (non-null assumed after the producer) or
        // tests the result of a different random call (each such branch can go either way independently); the
        // instance does not escape. Reported at the producer, where the path takes the branch that skips the
        // release, and at the return.
        if (rel_any && !escape) {
          std::set<const Instruction *> rels;
          for (auto &e : ev) if (e.t == Event::Release) { rels.insert(e.at); for (auto *x : e.sites) rels.insert(x); }
          // ... and every call given a value that may be this instance, unless the callee neither releases nor
          // keeps it (a release of a merged value counts: it may be this instance's)
          for (auto &bb2 : F) for (auto &x : bb2) if (auto *cc = dyn_cast<CallBase>(&x)) {
            if (isa<DbgInfoIntrinsic>(cc)) continue;
            auto *g = callee(cc);
            for (unsigned k = 0; k < cc->arg_size(); ++k) {
              const Value *a = cc->getArgOperand(k);
              // a cell holding the instance, given to a call: the callee may release it through the cell
              if (v.cells.count(a) || v.cells.count(a->stripPointerCasts())) {
                bool kill = !g || g->isDeclaration();
                if (g && !g->isDeclaration()) { auto &sm = A.summary(g, Slot{Slot::ParamCell, k, nullptr}, 1); kill = sm.rel_any || sm.escape; }
                if (kill) rels.insert(&x);
                continue;
              }
              if (!v.any.count(a) && !v.derived.count(a) && !v.any.count(a->stripPointerCasts())) continue;
              bool kill = !g;
              if (g && g->isDeclaration()) kill = releases(g).second == int(k) || !(non_retaining(g) || g->getName().startswith("llvm."));
              else if (g) { auto &sm = A.summary(g, Slot{Slot::Param, k, nullptr}, 1); kill = sm.rel_any || sm.escape; }
              if (kill) rels.insert(&x);
            }
          }
          A.fold.nonnull = &after;
          std::set<const BasicBlock *> onpath; std::set<const CallBase *> used; unsigned steps = 0;
          const ReturnInst *ret = nullptr; const Instruction *skip = nullptr;
          std::vector<const Instruction *> chosen;
          std::function<bool(const BasicBlock *, const Instruction *)> dfs = [&](const BasicBlock *b, const Instruction *from) -> bool {
            if (++steps > 4000 || (from == &b->front() && onpath.count(b))) return false;
            for (auto *x = from; x; x = x->getNextNode()) {
              if (rels.count(x)) return false;
              if (auto *cc = dyn_cast<CallBase>(x)) if (auto *g = callee(cc)) if (g->doesNotReturn() || g->getName() == "exit" || g->getName() == "abort") return false;
              if (auto *r = dyn_cast<ReturnInst>(x)) { ret = r; return true; }
            }
            std::vector<const BasicBlock *> next; A.fold.successors_of(b, next);
            onpath.insert(b);
            bool ok = false;
            if (next.size() == 1) ok = dfs(next[0], &next[0]->front());
            else if (next.size() == 2) {
              auto *br = dyn_cast<BranchInst>(b->getTerminator());
              const CallBase *src = br && br->isConditional() ? input_call(br->getCondition()) : nullptr;
              if (src && !used.count(src)) {
                used.insert(src);
                for (auto *s2 : next) if (!ok) { chosen.push_back(&s2->front()); ok = dfs(s2, &s2->front()); if (!ok) chosen.pop_back(); }
                used.erase(src);
              }
            }
            onpath.erase(b);
            return ok;
          };
          if (dfs(i.getParent(), i.getNextNode()) && ret) {
            emit(i, "released_on_some_paths_only", json::Object{{"producer", pos(i)}, {"family", fam}, {"role", "producer"}, {"returns", pos(*ret)}});
            if (!chosen.empty()) skip = chosen.back();
            if (skip) emit(*skip, "released_on_some_paths_only", json::Object{{"producer", pos(i)}, {"family", fam}, {"role", "branch_skipping_release"}});
            emit(*ret, "released_on_some_paths_only", json::Object{{"producer", pos(i)}, {"family", fam}, {"role", "frame_end"}});
          }
          A.fold.nonnull = nullptr;
        }
        // freopen() re-targets an existing stream and dup() is used to re-target a descriptor: no new resource to lose.
        std::string pname = callee(c) ? callee(c)->getName().str() : "";
        bool retarget = pname == "freopen" || pname == "dup" || pname == "dup2";
        // A descriptor whose number is discarded outright is the "close(0); open(...)" idiom: it lives on as that slot.
        if ((fam == "fd" || fam == "handle") && unpromoted && discarded(*unpromoted, pos(i))) retarget = true;
        if (rel_any || escape || retarget) {
          // Not a leak: name what takes care of the instance.
          json::Array rels;
          for (auto &e : ev) if (e.t == Event::Release && live.count(e.at->getParent())) rels.push_back(pos(*e.at));
          emit(i, "resource_accounted", json::Object{{"tier", "sanitized"}, {"would_be", "never_released"}, {"family", fam},
                                                     {"sanitizer", rel_any ? "released" : escape ? "kept beyond the frame (returned, stored or passed on)"
                                                                                                 : "re-targets an existing stream/descriptor"},
                                                     {"sanitizer_at", std::move(rels)}});
        }
        if (!rel_any && !escape && !retarget) {
          emit(i, "never_released", json::Object{{"producer", pos(i)}, {"family", fam}, {"role", "producer"}});
          // ... and at every return reachable from the producer, where the last reference dies.
          for (auto &rb : F) if (live.count(&rb)) if (auto *ret = dyn_cast<ReturnInst>(rb.getTerminator()))
            if (&rb == i.getParent() || A.reaches(i.getParent(), &rb)) {
              emit(*ret, "never_released", json::Object{{"producer", pos(i)}, {"family", fam}, {"role", "frame_end"}});
              // ... and at the last statement of each path into that return (the jump out of a switch arm, loop or
              // branch), when it is on another line: the instance is still unreleased there and nothing follows.
              unsigned rl = ret->getDebugLoc() ? ret->getDebugLoc().getLine() : 0;
              for (auto *pb : predecessors(&rb)) {
                if (!live.count(pb) || !(pb == i.getParent() || A.reaches(i.getParent(), pb))) continue;
                auto *br = dyn_cast<BranchInst>(pb->getTerminator());
                if (!br || br->isConditional() || !br->getDebugLoc() || br->getDebugLoc().getLine() == rl) continue;
                emit(*br, "never_released", json::Object{{"producer", pos(i)}, {"family", fam}, {"role", "path_end"}});
              }
            }
          for (auto *x : A.frame_ends)
            emit(*x, "never_released", json::Object{{"producer", pos(i)}, {"family", fam}, {"role", "callee_frame_end"}});
          // Overwrite of the only reference, found in the IR before mem2reg.
          if (unpromoted) {
            auto where = pos(i);
            for (auto *s2 : overwrites(*unpromoted, where))
              emit(*s2, "never_released", json::Object{{"producer", pos(i)}, {"family", fam}, {"role", "reference_overwritten"}});
          }
        }
      }
    }
  }
  outs() << json::Value(std::move(out)) << "\n";
}
