// Null dereferences, unchecked null-returning API results, and reads of never
// written memory, in LLVM 10 IR (after mem2reg).
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_nullinit.cpp -o build/typed-nullinit \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// A dereference is a load or store through a pointer, or a call of a C library
// routine that reads or writes through one of its pointer arguments, or a call
// of a defined function that dereferences that parameter on every path from
// its entry. For each dereference and calling context (up to five direct
// callers, each call and the dereference reached on every returning path) the
// pointer is resolved to a set of origins: null, the result of a null-returning
// API (malloc, calloc, realloc, fopen, ...), an object, or unknown. Values
// read from memory cells are resolved when every writer of the cell is visible.
//
// Output records (JSON array), the caller decides tiers:
//   null_dereference       every origin is null
//   dereference_after_null_test   the dereference lies on the null edge of a
//                          comparison of the same value with null
//   unchecked_api_result   every origin is a null-returning API result (or
//                          null), and no comparison of any value on the
//                          resolution path with null dominates the dereference
//                          (in the dereference's frame) or exists at all (in
//                          the other frames). "check_after" lists comparisons
//                          that the dereference dominates.
//   undefined_operand      an instruction uses 'undef' produced by reading a
//                          local that no path stored (mem2reg)
//   maybe_undefined_operand  a PHI with an 'undef' incoming value is used
//   never_written_read     a read of bytes of a local or fresh heap object
//                          that no instruction of the program writes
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

// C library routines that read or write through a pointer argument; the
// argument indices are dereferenced whenever the routine is called.
static const std::map<std::string, std::vector<unsigned>> &deref_table() {
  static const std::map<std::string, std::vector<unsigned>> t = {
      {"strcpy", {0, 1}}, {"strcat", {0, 1}}, {"strlen", {0}}, {"strcmp", {0, 1}}, {"strchr", {0}}, {"strrchr", {0}},
      {"strstr", {0, 1}}, {"strdup", {0}}, {"strtol", {0}}, {"strtoul", {0}}, {"atoi", {0}}, {"atol", {0}}, {"atof", {0}},
      {"wcscpy", {0, 1}}, {"wcscat", {0, 1}}, {"wcslen", {0}}, {"wcscmp", {0, 1}},
      {"sprintf", {0, 1}}, {"swprintf", {0}}, {"printf", {0}}, {"wprintf", {0}}, {"puts", {0}}, {"fputs", {0, 1}},
      {"fputws", {0, 1}}, {"fprintf", {0, 1}}, {"fwprintf", {0, 1}}, {"fgets", {0, 2}}, {"fgetws", {0, 2}},
      {"fclose", {0}}, {"fgetc", {0}}, {"getc", {0}}, {"fputc", {1}}, {"putc", {1}}, {"feof", {0}},
      {"ferror", {0}}, {"fseek", {0}}, {"ftell", {0}}, {"rewind", {0}}, {"fread", {3}}, {"fwrite", {3}},
      {"fscanf", {0, 1}}, {"fileno", {0}},
  };
  return t;
}
static bool null_returning(const Function *f) {
  static const std::set<std::string> s = {"malloc", "calloc", "realloc", "aligned_alloc", "fopen", "fopen64", "_wfopen",
                                          "freopen", "fdopen", "tmpfile", "popen"};
  return f && f->isDeclaration() && s.count(f->getName().str());
}

// True when the module defines main: then it is taken to be the whole program, and the
// writers of an external global are all visible. Otherwise only internal globals are.
static bool closed_program = false;
// Branch decisions by constants (literals, constant / never-written globals, constant-returning functions):
// is the edge from -> to taken on some execution?
struct EdgeFolder {
  std::map<const Function *, Optional<APInt>> rets;
  Optional<APInt> value(const Value *v, unsigned d = 0) {
    if (d > 6) return None;
    if (auto *c = dyn_cast<ConstantInt>(v)) return c->getValue();
    if (auto *l = dyn_cast<LoadInst>(v)) {
      auto *g = dyn_cast<GlobalVariable>(l->getPointerOperand()->stripPointerCasts());
      if (!g || l->isVolatile() || !g->hasDefinitiveInitializer() || !l->getType()->isIntegerTy()) return None;
      if (!g->isConstant()) {
        if (!g->hasLocalLinkage() && !closed_program) return None;
        for (auto *u : g->users()) if (!isa<LoadInst>(u)) return None;
      }
      auto *ci = dyn_cast<ConstantInt>(g->getInitializer());
      if (!ci || ci->getType() != l->getType()) return None;
      return ci->getValue();
    }
    if (auto *c = dyn_cast<CallBase>(v)) {
      auto *f = c->getCalledFunction();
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
  bool taken(const BasicBlock *from, const BasicBlock *to) {
    auto *t = from->getTerminator();
    if (auto *br = dyn_cast<BranchInst>(t)) if (br->isConditional()) if (auto v = value(br->getCondition()))
      return br->getSuccessor(v->isNullValue() ? 1 : 0) == to;
    if (auto *sw = dyn_cast<SwitchInst>(t)) if (auto v = value(sw->getCondition())) {
      auto *ci = ConstantInt::get(sw->getCondition()->getType()->getContext(), *v);
      return sw->findCaseValue(ci)->getCaseSuccessor() == to;
    }
    return true;
  }
};
static EdgeFolder edge_folder;

// Literal printf format of a call, and the arguments it reads as strings (%s, %ls, %S).
static const ConstantDataSequential *format_data(const CallBase *c, unsigned fi) {
  if (c->arg_size() <= fi) return nullptr;
  const Value *f = c->getArgOperand(fi)->stripPointerCasts();
  if (auto *ge = dyn_cast<GEPOperator>(f)) f = ge->getPointerOperand()->stripPointerCasts();
  auto *g = dyn_cast<GlobalVariable>(f);
  if (!g || !g->isConstant() || !g->hasDefinitiveInitializer()) return nullptr;
  return dyn_cast<ConstantDataSequential>(g->getInitializer());
}
static bool literal_format(const CallBase *c, unsigned fi) { return format_data(c, fi) != nullptr; }
static std::vector<unsigned> string_args(const CallBase *c, unsigned fi) {
  std::vector<unsigned> out;
  auto *cda = format_data(c, fi);
  if (!cda) return out;
  std::vector<uint64_t> ch; for (unsigned k = 0; k < cda->getNumElements(); ++k) ch.push_back(cda->getElementAsInteger(k));
  unsigned arg = fi + 1;
  for (size_t k = 0; k < ch.size() && ch[k]; ++k) {
    if (ch[k] != '%') continue;
    ++k;
    if (k < ch.size() && ch[k] == '%') continue;
    while (k < ch.size() && ch[k] && std::string("-+ #0").find(char(ch[k])) != std::string::npos) ++k;
    auto star = [&]() { if (k < ch.size() && ch[k] == '*') { ++arg; ++k; } else while (k < ch.size() && ch[k] >= '0' && ch[k] <= '9') ++k; };
    star();
    if (k < ch.size() && ch[k] == '.') { ++k; star(); }
    while (k < ch.size() && ch[k] && std::string("hlLqjzt").find(char(ch[k])) != std::string::npos) ++k;
    if (k >= ch.size() || !ch[k]) break;
    char conv = char(ch[k]);
    if (conv == 's' || conv == 'S') out.push_back(arg);
    ++arg;
  }
  return out;
}

struct Origin {
  enum K { Null, Api, Object, Unknown } k;
  const Instruction *at = nullptr;
};
struct Res {
  std::vector<Origin> origins;
  std::vector<std::pair<const Value *, const Instruction *>> path;   // value and the point it is used at
  std::vector<std::pair<const Value *, int64_t>> cells;               // memory cells passed through
  bool unknown() const { for (auto &o : origins) if (o.k == Origin::Unknown) return true; return origins.empty(); }
  bool all(Origin::K k) const { for (auto &o : origins) if (o.k != k) return false; return !origins.empty(); }
};

struct Resolver {
  const DataLayout &dl;
  std::map<const Function *, std::vector<const CallBase *>> &callers;
  unsigned budget = 0;
  std::map<const Value *, int> escape_cache;

  const Value *strip(const Value *p, int64_t &off, bool &ok) {
    unsigned bits = dl.getIndexTypeSizeInBits(p->getType());
    APInt step(bits ? bits : 64, 0);
    const Value *q = p->stripAndAccumulateConstantOffsets(dl, step, false);
    // Non-constant GEPs are also stripped for nullness: null + x is still not an object.
    while (auto *gep = dyn_cast<GEPOperator>(q)) { q = gep->getPointerOperand()->stripPointerCasts(); ok = false; }
    if (step.getMinSignedBits() > 48) ok = false; else off += step.getSExtValue();
    return q;
  }

  void resolve(const Value *p, const Instruction *use, const Chain &chain, unsigned depth, std::set<const Value *> &open, Res &r) {
    for (;;) {
      int64_t off = 0; bool exact = true;
      r.path.push_back({p, use});
      p = strip(p, off, exact);
      if (p != r.path.back().first) r.path.push_back({p, use});
      if (isa<ConstantPointerNull>(p)) { r.origins.push_back({Origin::Null}); return; }
      if (isa<UndefValue>(p) || isa<ConstantExpr>(p)) { r.origins.push_back({Origin::Unknown}); return; }
      if (isa<AllocaInst>(p) || isa<GlobalValue>(p)) { r.origins.push_back({Origin::Object}); return; }
      if (auto *a = dyn_cast<Argument>(p)) {
        if (depth >= chain.size() || a->getParent() != chain[depth]->getCalledFunction() || a->hasByValAttr()) {
          r.origins.push_back({Origin::Unknown}); return;
        }
        use = chain[depth];
        p = chain[depth]->getArgOperand(a->getArgNo());
        ++depth;
        continue;
      }
      if (!budget || !open.insert(p).second) { r.origins.push_back({Origin::Unknown}); return; }
      --budget;
      node(p, use, chain, depth, open, r);
      open.erase(p);
      return;
    }
  }

  void node(const Value *p, const Instruction *use, const Chain &chain, unsigned depth, std::set<const Value *> &open, Res &r) {
    // The result of an implicitly declared routine (C's int-returning implicit declaration) converted to a pointer:
    // a null-returning routine's 0 on failure is still the null pointer.
    if (auto *ip = dyn_cast<IntToPtrInst>(p)) {
      const Value *x = ip->getOperand(0);
      if (auto *e = dyn_cast<CastInst>(x)) if (isa<SExtInst>(e) || isa<ZExtInst>(e)) x = e->getOperand(0);
      if (auto *c = dyn_cast<CallBase>(x))
        if (null_returning(dyn_cast<Function>(c->getCalledOperand()->stripPointerCasts()))) { r.origins.push_back({Origin::Api, c}); return; }
    }
    if (auto *s = dyn_cast<SelectInst>(p)) {
      resolve(s->getTrueValue(), use, chain, depth, open, r);
      resolve(s->getFalseValue(), use, chain, depth, open, r);
      return;
    }
    if (auto *phi = dyn_cast<PHINode>(p)) {
      for (auto &u : phi->incoming_values()) {
        int64_t o = 0; bool ok = true;
        if (strip(u.get(), o, ok) == phi) continue;
        resolve(u.get(), use, chain, depth, open, r);
      }
      return;
    }
    if (auto *c = dyn_cast<CallBase>(p)) {
      auto *dest = c->getCalledFunction();
      if (null_returning(dest)) { r.origins.push_back({Origin::Api, c}); return; }
      if (dest && !dest->isDeclaration() && !dest->isVarArg() &&
          (dest->hasExactDefinition() || dest->hasLinkOnceODRLinkage() || dest->hasWeakODRLinkage())) {
        Chain inside{c};
        inside.insert(inside.end(), chain.begin() + std::min<size_t>(depth, chain.size()), chain.end());
        bool any = false;
        for (auto &b : *dest)
          if (auto *ret = dyn_cast<ReturnInst>(b.getTerminator())) {
            if (!ret->getReturnValue()) { r.origins.push_back({Origin::Unknown}); return; }
            resolve(ret->getReturnValue(), ret, inside, 0, open, r); any = true;
          }
        if (!any) r.origins.push_back({Origin::Unknown});
        return;
      }
      r.origins.push_back({Origin::Unknown});
      return;
    }
    if (auto *l = dyn_cast<LoadInst>(p)) { cell(l, chain, depth, open, r); return; }
    r.origins.push_back({Origin::Unknown});
  }

  // Every load of the cell (base, want): through constant GEPs, casts and the
  // parameters of defined callees that receive an address inside the object.
  void readers(const Value *v, int64_t at, int64_t want, unsigned depth, std::set<std::pair<const Value *, int64_t>> &seen,
               std::vector<const LoadInst *> &out) {
    if (!seen.insert({v, at}).second) return;
    for (auto *u : v->users()) {
      if (auto *l = dyn_cast<LoadInst>(u)) { if (at == want) out.push_back(l); continue; }
      if (auto *gep = dyn_cast<GEPOperator>(u)) {
        APInt step(dl.getIndexTypeSizeInBits(gep->getType()), 0);
        if (gep->accumulateConstantOffset(dl, step)) readers(u, at + step.getSExtValue(), want, depth, seen, out);
        continue;
      }
      if (isa<BitCastInst>(u) || isa<AddrSpaceCastInst>(u) ||
          (isa<ConstantExpr>(u) && cast<ConstantExpr>(u)->getOpcode() == Instruction::BitCast)) { readers(u, at, want, depth, seen, out); continue; }
      if (auto *c = dyn_cast<CallBase>(u)) {
        auto *f = c->getCalledFunction();
        if (!f || f->isDeclaration() || depth >= 3) continue;
        for (unsigned i = 0; i < c->arg_size(); ++i)
          if (c->getArgOperand(i) == v && !f->getArg(i)->hasByValAttr()) readers(f->getArg(i), at, want, depth + 1, seen, out);
      }
    }
  }

  // ---- memory cells (same visibility rules as typed_release.cpp)
  bool contained(const Value *v, unsigned depth, std::set<const Value *> &seen) {
    if (!seen.insert(v).second) return true;
    for (auto *u : v->users()) {
      if (auto *l = dyn_cast<LoadInst>(u)) { if (l->isVolatile()) return false; continue; }
      if (auto *s = dyn_cast<StoreInst>(u)) { if (s->getValueOperand() == v || s->isVolatile()) return false; continue; }
      if (isa<BitCastInst>(u) || isa<GetElementPtrInst>(u) || isa<AddrSpaceCastInst>(u)) {
        if (!contained(u, depth, seen)) return false; continue;
      }
      if (auto *ce = dyn_cast<ConstantExpr>(u)) {
        if (ce->getOpcode() == Instruction::BitCast || ce->getOpcode() == Instruction::GetElementPtr) {
          if (!contained(ce, depth, seen)) return false; continue;
        }
        return false;
      }
      if (auto *ii = dyn_cast<IntrinsicInst>(u)) {
        auto id = ii->getIntrinsicID();
        if (id == Intrinsic::lifetime_start || id == Intrinsic::lifetime_end || id == Intrinsic::dbg_declare) continue;
        return false;
      }
      if (auto *c = dyn_cast<CallBase>(u)) {
        auto *f = c->getCalledFunction();
        if (!f || f->isDeclaration() || f->isVarArg() || depth >= 3 || c->getFunctionType() != f->getFunctionType()) return false;
        for (unsigned i = 0; i < c->arg_size(); ++i)
          if (c->getArgOperand(i) == v) {
            if (f->getArg(i)->hasByValAttr()) continue;
            if (!contained(f->getArg(i), depth + 1, seen)) return false;
          }
        if (c->getCalledOperand() == v) return false;
        continue;
      }
      if (isa<ICmpInst>(u)) continue;
      return false;
    }
    return true;
  }
  bool private_object(const Value *base) {
    auto it = escape_cache.find(base);
    if (it != escape_cache.end()) return it->second;
    bool ok = false;
    if (auto *g = dyn_cast<GlobalVariable>(base))
      ok = !g->isThreadLocal() && g->hasDefinitiveInitializer() && !g->isConstant() && (g->hasLocalLinkage() || (g->hasExternalLinkage() && closed_program));
    else ok = isa<AllocaInst>(base);
    if (ok) { std::set<const Value *> seen; ok = contained(base, 0, seen); }
    return escape_cache[base] = ok;
  }
  void writers(const Value *v, int64_t at, int64_t want, unsigned depth, std::set<std::pair<const Value *, int64_t>> &seen,
               std::vector<const StoreInst *> &out, bool &partial) {
    if (!seen.insert({v, at}).second) return;
    for (auto *u : v->users()) {
      if (auto *s = dyn_cast<StoreInst>(u)) {
        if (s->getPointerOperand() != v) continue;
        uint64_t width = dl.getTypeStoreSize(s->getValueOperand()->getType());
        if (at == want && s->getValueOperand()->getType()->isPointerTy()) out.push_back(s);
        else if (at < want + 8 && at + int64_t(width) > want) partial = true;
        continue;
      }
      if (auto *gep = dyn_cast<GEPOperator>(u)) {
        APInt step(dl.getIndexTypeSizeInBits(gep->getType()), 0);
        if (!gep->accumulateConstantOffset(dl, step)) { partial = true; continue; }
        writers(u, at + step.getSExtValue(), want, depth, seen, out, partial);
        continue;
      }
      if (isa<BitCastInst>(u) || isa<AddrSpaceCastInst>(u) ||
          (isa<ConstantExpr>(u) && cast<ConstantExpr>(u)->getOpcode() == Instruction::BitCast)) {
        writers(u, at, want, depth, seen, out, partial); continue;
      }
      if (auto *c = dyn_cast<CallBase>(u)) {
        auto *f = c->getCalledFunction();
        if (!f || f->isDeclaration() || depth >= 3) continue;
        for (unsigned i = 0; i < c->arg_size(); ++i)
          if (c->getArgOperand(i) == v && !f->getArg(i)->hasByValAttr()) writers(f->getArg(i), at, want, depth + 1, seen, out, partial);
      }
    }
  }
  void cell(const LoadInst *l, const Chain &chain, unsigned depth, std::set<const Value *> &open, Res &r) {
    int64_t off = 0;
    const Value *p = l->getPointerOperand();
    unsigned d = depth;
    for (;;) {
      unsigned bits = dl.getIndexTypeSizeInBits(p->getType());
      APInt step(bits ? bits : 64, 0);
      p = p->stripAndAccumulateConstantOffsets(dl, step, false);
      off += step.getSExtValue();
      if (auto *a = dyn_cast<Argument>(p)) {
        if (d >= chain.size() || a->getParent() != chain[d]->getCalledFunction() || a->hasByValAttr()) { r.origins.push_back({Origin::Unknown}); return; }
        p = chain[d]->getArgOperand(a->getArgNo()); ++d; continue;
      }
      break;
    }
    if ((!isa<AllocaInst>(p) && !isa<GlobalVariable>(p)) || l->isVolatile() || !l->getType()->isPointerTy() || !private_object(p)) {
      r.origins.push_back({Origin::Unknown}); return;
    }
    std::vector<const StoreInst *> stores; bool partial = false;
    std::set<std::pair<const Value *, int64_t>> seen;
    writers(p, 0, off, 0, seen, stores, partial);
    r.cells.push_back({p, off});
    if (partial) { r.origins.push_back({Origin::Unknown}); return; }
    if (auto *g = dyn_cast<GlobalVariable>(p)) {
      if (!g->getInitializer()->isNullValue()) { r.origins.push_back({Origin::Unknown}); return; }
      r.origins.push_back({Origin::Null});          // its initial value; a global never written stays null
    } else if (stores.empty()) { r.origins.push_back({Origin::Unknown}); return; }
    for (auto *s : stores) {
      Res one;
      resolve(s->getValueOperand(), s, Chain{}, 0, open, one);
      if (one.unknown()) {
        // A value that depends on its own function's parameters: resolve it in every direct caller.
        one = Res{};
        auto &qs = callers[s->getFunction()];
        if (qs.empty()) { r.origins.push_back({Origin::Unknown}); return; }
        for (auto *q : qs) resolve(s->getValueOperand(), s, Chain{q}, 0, open, one);
      }
      r.origins.insert(r.origins.end(), one.origins.begin(), one.origins.end());
      r.path.insert(r.path.end(), one.path.begin(), one.path.end());
      r.cells.insert(r.cells.end(), one.cells.begin(), one.cells.end());
    }
  }
};

// The same pointer under other names: the cast / GEP chain down to its base,
// and casts or zero-offset GEPs of the base (clang tests a cast of a call result).
static std::set<const Value *> aliases(const Value *v, const DataLayout &dl) {
  std::set<const Value *> out{v};
  const Value *base = v;
  for (unsigned k = 0; k < 16; ++k) {
    const Value *next = nullptr;
    if (auto *c = dyn_cast<CastInst>(base)) { if (c->getType()->isPointerTy() && c->getOperand(0)->getType()->isPointerTy()) next = c->getOperand(0); }
    else if (auto *g = dyn_cast<GEPOperator>(base)) next = g->getPointerOperand();
    else if (auto *ce = dyn_cast<ConstantExpr>(base)) { if (ce->getOpcode() == Instruction::BitCast) next = ce->getOperand(0); }
    if (!next) break;
    base = next; out.insert(base);
  }
  std::function<void(const Value *, unsigned)> up = [&](const Value *x, unsigned d) {
    if (d > 4) return;
    for (auto *u : x->users()) {
      if (isa<BitCastInst>(u) || isa<AddrSpaceCastInst>(u)) { if (out.insert(u).second) up(u, d + 1); continue; }
      if (auto *g = dyn_cast<GetElementPtrInst>(u)) if (g->hasAllZeroIndices()) { if (out.insert(u).second) up(u, d + 1); }
    }
  };
  up(base, 0);
  return out;
}
// Comparisons of any alias with null that feed a conditional branch: (cmp, branch, null successor).
struct NullTest { const ICmpInst *cmp; const BranchInst *br; unsigned null_succ; };
static std::vector<NullTest> null_tests(const std::set<const Value *> &names) {
  std::vector<NullTest> out;
  for (auto *v : names)
    for (auto *u : v->users())
      if (auto *cmp = dyn_cast<ICmpInst>(u))
        if (cmp->isEquality() && (isa<ConstantPointerNull>(cmp->getOperand(1)) || isa<ConstantPointerNull>(cmp->getOperand(0))))
          for (auto *cu : cmp->users())
            if (auto *br = dyn_cast<BranchInst>(cu))
              if (br->isConditional() && br->getSuccessor(0) != br->getSuccessor(1))
                out.push_back({cmp, br, cmp->getPredicate() == ICmpInst::ICMP_EQ ? 0u : 1u});
  return out;
}
static bool compared_with_null(const std::set<const Value *> &names) {
  for (auto *v : names)
    for (auto *u : v->users())
      if (auto *cmp = dyn_cast<ICmpInst>(u))
        if (isa<ConstantPointerNull>(cmp->getOperand(1)) || isa<ConstantPointerNull>(cmp->getOperand(0))) return true;
  return false;
}

// Is 'to' reachable from 'from' by at least one edge (or the same block)?
static bool block_reaches(const BasicBlock *from, const BasicBlock *to) {
  if (from == to) return true;
  std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> w(succ_begin(from), succ_end(from));
  while (!w.empty()) { auto *x = w.back(); w.pop_back(); if (x == to) return true; if (seen.insert(x).second) for (auto *y : successors(x)) w.push_back(y); }
  return false;
}
// The call whose result a branch condition is, when that result is a random / input value: rand / random, or a
// defined function every return of which is such a value, through comparisons and arithmetic with constants.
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
  auto *f = c ? dyn_cast<Function>(c->getCalledOperand()->stripPointerCasts()) : nullptr;   // also an unprototyped call
  if (!f) return nullptr;
  if (f->isDeclaration()) return (f->getName() == "rand" || f->getName() == "random") ? c : nullptr;
  bool any = false;
  for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
    if (!r->getReturnValue()) return nullptr;
    const Value *rv = r->getReturnValue();
    std::function<bool(const Value *, unsigned)> rnd = [&](const Value *x, unsigned k) -> bool {
      if (k > 6) return false;
      if (auto *cc = dyn_cast<CastInst>(x)) return rnd(cc->getOperand(0), k + 1);
      if (auto *bo = dyn_cast<BinaryOperator>(x)) return (isa<ConstantInt>(bo->getOperand(1)) && rnd(bo->getOperand(0), k + 1)) ||
                                                         (isa<ConstantInt>(bo->getOperand(0)) && rnd(bo->getOperand(1), k + 1));
      auto *q = dyn_cast<CallBase>(x); auto *qf = q ? dyn_cast<Function>(q->getCalledOperand()->stripPointerCasts()) : nullptr;
      return qf && qf->isDeclaration() && (qf->getName() == "rand" || qf->getName() == "random");
    };
    if (!rnd(rv, 0)) return nullptr;
    any = true;
  }
  return any ? c : nullptr;
}

// CWE 457 on the IR before mem2reg (mem2reg folds phi(undef, x) to x): a scalar local whose address is only
// loaded and stored is read on a path from the function's entry that stores nothing to it, and every conditional
// branch on that path tests the result of a different random / input call (each such branch can go either way,
// independently of the others), or is decided by constants. The read is then of an uninitialised value.
static void uninitialized_paths(Module &um, json::Array &out) {
  EdgeFolder fold;
  for (auto &f : um) {
    if (f.isDeclaration()) continue;
    for (auto &ib : f) for (auto &ii : ib) {
      auto *a = dyn_cast<AllocaInst>(&ii);
      if (!a || a->isArrayAllocation()) continue;
      Type *t = a->getAllocatedType();
      if (!(t->isIntegerTy() || t->isFloatingPointTy() || t->isPointerTy())) continue;
      bool ok = true, stored = false; std::vector<const LoadInst *> loads;
      for (auto *u : a->users()) {
        if (auto *l = dyn_cast<LoadInst>(u)) { loads.push_back(l); continue; }
        if (auto *st = dyn_cast<StoreInst>(u)) { if (st->getPointerOperand() != a) ok = false; else stored = true; continue; }
        if (auto *bc = dyn_cast<BitCastInst>(u)) {
          for (auto *bu : bc->users()) { auto *ii2 = dyn_cast<IntrinsicInst>(bu); if (!ii2 || !ii2->isLifetimeStartOrEnd()) ok = false; }
          continue;
        }
        ok = false;
      }
      if (!ok || !stored || loads.empty()) continue;
      for (auto *l : loads) {
        unsigned steps = 0; bool found = false;
        std::set<const BasicBlock *> onpath; std::set<const CallBase *> used;
        std::function<void(const BasicBlock *)> dfs = [&](const BasicBlock *b) {
          if (found || ++steps > 4000 || onpath.count(b)) return;
          for (auto &x : *b) {
            if (&x == l) { found = true; return; }
            if (auto *st = dyn_cast<StoreInst>(&x)) if (st->getPointerOperand() == a) return;      // initialised on this path
            if (auto *c = dyn_cast<CallBase>(&x)) if (auto *g = c->getCalledFunction())
              if (g->doesNotReturn() || g->getName() == "exit" || g->getName() == "abort") return;
          }
          auto *term = b->getTerminator();
          std::vector<const BasicBlock *> succ;
          for (auto *s2 : successors(b)) if (fold.taken(b, s2)) succ.push_back(s2);
          onpath.insert(b);
          if (succ.size() == 1) dfs(succ[0]);
          else if (succ.size() == 2) {
            auto *br = dyn_cast<BranchInst>(term);
            const CallBase *src = br && br->isConditional() ? input_call(br->getCondition()) : nullptr;
            if (src && !used.count(src)) {
              used.insert(src);
              for (auto *s2 : succ) if (!found) dfs(s2);
              used.erase(src);
            }
          }
          onpath.erase(b);
        };
        dfs(&f.getEntryBlock());
        if (!found) continue;
        auto w = pos(*l);
        if (w.empty()) continue;
        out.push_back(json::Object{{"kind", "uninitialized_on_some_path"}, {"where", std::move(w)}, {"variable", a->getName().str()}});
      }
    }
  }
}

int main(int argc, char **argv) {
  if (argc != 2 && argc != 3) return 2;
  LLVMContext ctx; SMDiagnostic err;
  auto m = parseIRFile(argv[1], err, ctx);
  if (!m) { err.print(argv[0], errs()); return 2; }
  std::unique_ptr<Module> unpromoted;
  if (argc == 3) { unpromoted = parseIRFile(argv[2], err, ctx); if (!unpromoted) { err.print(argv[0], errs()); return 2; } }
  const DataLayout &dl = m->getDataLayout();
  { auto *mf = m->getFunction("main"); closed_program = mf && !mf->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM"); }
  std::map<const Function *, std::vector<const CallBase *>> callers;
  for (auto &f : *m)
    for (auto &b : f)
      for (auto &i : b)
        if (auto *c = dyn_cast<CallBase>(&i))
          if (auto *dest = c->getCalledFunction())
            if (!dest->isDeclaration() && dest != &f && c->getFunctionType() == dest->getFunctionType() && !pos(i).empty())
              callers[dest].push_back(c);
  std::map<const Function *, std::unique_ptr<DominatorTree>> doms;
  auto dom = [&](const Function *f) -> DominatorTree & {
    auto &t = doms[f];
    if (!t) t.reset(new DominatorTree(*const_cast<Function *>(f)));
    return *t;
  };

  // ---- reachability with decided flags and null-test transparency (as typed_release.cpp)
  auto known_at = [&](const CallBase *q, const GlobalVariable *g) -> Optional<APInt> {
    if (!q || !g->hasLocalLinkage()) return None;
    for (auto *it = q->getPrevNode(); it; it = it->getPrevNode()) {
      if (auto *st = dyn_cast<StoreInst>(it)) {
        if (st->getPointerOperand()->stripPointerCasts() == g) {
          if (auto *ci = dyn_cast<ConstantInt>(st->getValueOperand())) return ci->getValue();
          return None;
        }
        continue;
      }
      if (auto *call = dyn_cast<CallBase>(it)) if (!isa<DbgInfoIntrinsic>(call)) return None;
    }
    return None;
  };
  auto address_taken = [&](const GlobalVariable *g) {
    for (auto *u : g->users()) {
      if (isa<LoadInst>(u)) continue;
      if (auto *st = dyn_cast<StoreInst>(u)) if (st->getPointerOperand() == g) continue;
      return true;
    }
    return false;
  };
  auto decided = [&](const BasicBlock *bb, const CallBase *q) -> int {
    auto *br = dyn_cast<BranchInst>(bb->getTerminator());
    if (!q || !br || !br->isConditional() || bb != &bb->getParent()->getEntryBlock()) return -1;
    auto *cmp = dyn_cast<ICmpInst>(br->getCondition());
    const Value *x = cmp ? cmp->getOperand(0) : br->getCondition();
    const CastInst *cast = dyn_cast<CastInst>(x);
    if (cast) x = cast->getOperand(0);
    auto *load = dyn_cast<LoadInst>(x);
    if (!load || load->isVolatile() || load->getParent() != bb) return -1;
    auto *g = dyn_cast<GlobalVariable>(load->getPointerOperand()->stripPointerCasts());
    if (!g || address_taken(g)) return -1;
    for (auto *it = load->getPrevNode(); it; it = it->getPrevNode())
      if ((isa<CallBase>(it) && !isa<DbgInfoIntrinsic>(it)) || isa<StoreInst>(it)) return -1;
    auto v = known_at(q, g);
    if (!v || v->getBitWidth() != load->getType()->getIntegerBitWidth()) return -1;
    APInt val = *v;
    if (cast) {
      unsigned w = cast->getType()->getIntegerBitWidth();
      if (isa<TruncInst>(cast)) val = val.trunc(w); else if (isa<ZExtInst>(cast)) val = val.zext(w);
      else if (isa<SExtInst>(cast)) val = val.sext(w); else return -1;
    }
    if (!cmp) return val.isNullValue() ? 1 : 0;
    auto *rhs = dyn_cast<ConstantInt>(cmp->getOperand(1));
    if (!rhs || rhs->getValue().getBitWidth() != val.getBitWidth()) return -1;
    const APInt &r2 = rhs->getValue(); bool t;
    switch (cmp->getPredicate()) {
    case ICmpInst::ICMP_EQ: t = val == r2; break; case ICmpInst::ICMP_NE: t = val != r2; break;
    case ICmpInst::ICMP_UGT: t = val.ugt(r2); break; case ICmpInst::ICMP_UGE: t = val.uge(r2); break;
    case ICmpInst::ICMP_ULT: t = val.ult(r2); break; case ICmpInst::ICMP_ULE: t = val.ule(r2); break;
    case ICmpInst::ICMP_SGT: t = val.sgt(r2); break; case ICmpInst::ICMP_SGE: t = val.sge(r2); break;
    case ICmpInst::ICMP_SLT: t = val.slt(r2); break; case ICmpInst::ICMP_SLE: t = val.sle(r2); break;
    default: return -1;
    }
    return t ? 0 : 1;
  };
  auto unavoidable = [&](const Instruction *i, const CallBase *q) {
    const BasicBlock *target = i->getParent();
    std::set<const BasicBlock *> seen;
    std::vector<const BasicBlock *> work{&i->getFunction()->getEntryBlock()};
    while (!work.empty()) {
      auto *bb = work.back(); work.pop_back();
      if (bb == target || !seen.insert(bb).second) continue;
      auto *t = bb->getTerminator();
      if (isa<ReturnInst>(t) || isa<ResumeInst>(t)) return false;
      int taken = decided(bb, q);
      if (taken >= 0) { work.push_back(cast<BranchInst>(t)->getSuccessor(taken)); continue; }
      for (auto *s : successors(bb)) work.push_back(s);
    }
    return true;
  };

  // ---- parameters dereferenced on every returning path of a defined function
  std::map<const Function *, std::set<unsigned>> must_deref;
  std::function<bool(const Value *, const Function *, int)> derefs_param;
  auto deref_operands = [&](const Instruction &i, std::vector<const Value *> &out) {
    if (auto *l = dyn_cast<LoadInst>(&i)) out.push_back(l->getPointerOperand());
    else if (auto *s = dyn_cast<StoreInst>(&i)) out.push_back(s->getPointerOperand());
    else if (auto *c = dyn_cast<CallBase>(&i)) {
      auto *f = c->getCalledFunction();
      if (!f) return;
      if (f->isDeclaration()) {
        auto it = deref_table().find(f->getName().str());
        if (it != deref_table().end())
          for (unsigned k : it->second) if (k < c->arg_size()) out.push_back(c->getArgOperand(k));
        if (auto *mt = dyn_cast<MemIntrinsic>(c)) if (auto *len = dyn_cast<ConstantInt>(mt->getLength())) if (!len->isZero()) {
          out.push_back(mt->getRawDest());
          if (auto *tr = dyn_cast<MemTransferInst>(mt)) out.push_back(tr->getRawSource());
        }
      } else {
        auto &ps = must_deref[f];
        for (unsigned k : ps) if (k < c->arg_size()) out.push_back(c->getArgOperand(k));
      }
    }
  };
  for (unsigned round = 0; round < 4; ++round) {
    bool changed = false;
    for (auto &f : *m) {
      if (f.isDeclaration()) continue;
      for (auto &a : f.args()) {
        if (!a.getType()->isPointerTy() || must_deref[&f].count(a.getArgNo())) continue;
        bool compared = false;
        for (auto *u : a.users()) if (auto *cmp = dyn_cast<ICmpInst>(u)) if (isa<ConstantPointerNull>(cmp->getOperand(1))) compared = true;
        if (compared) continue;
        bool found = false;
        for (auto &b : f) {
          for (auto &i : b) {
            std::vector<const Value *> ops; deref_operands(i, ops);
            for (auto *op : ops) {
              int64_t o = 0; bool ok = true;
              Resolver tmp{dl, callers};
              if (tmp.strip(op, o, ok) == &a && unavoidable(&i, nullptr)) { found = true; break; }
            }
            if (found) break;
          }
          if (found) break;
        }
        if (found) { must_deref[&f].insert(a.getArgNo()); changed = true; }
      }
    }
    if (!changed) break;
  }

  // Blocks reachable from the entry (clang keeps dead blocks after noreturn calls).
  std::map<const Function *, std::set<const BasicBlock *>> live;
  auto reachable = [&](const BasicBlock *bb) {
    auto *fn = bb->getParent();
    auto it = live.find(fn);
    if (it == live.end()) {
      std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work{&fn->getEntryBlock()};
      while (!work.empty()) { auto *x = work.back(); work.pop_back(); if (!seen.insert(x).second) continue; for (auto *s : successors(x)) work.push_back(s); }
      it = live.emplace(fn, std::move(seen)).first;
    }
    return it->second.count(bb) > 0;
  };
  Resolver r{dl, callers};
  json::Array out;
  auto emit = [&](const Instruction &i, const char *kind, json::Object detail) {
    auto where = pos(i);
    if (where.empty()) return;
    detail["where"] = std::move(where);
    detail["kind"] = kind;
    out.push_back(std::move(detail));
  };

  for (auto &f : *m) {
    if (f.isDeclaration()) continue;
    DominatorTree &dt = dom(&f);
    for (auto &b : f)
      if (reachable(&b))
      for (auto &i : b) {
        // ---------- reads of undefined values (mem2reg turned a never-stored local into undef)
        {
          bool skip = isa<PHINode>(i) || isa<DbgInfoIntrinsic>(i) || isa<InsertValueInst>(i) || isa<ShuffleVectorInst>(i) ||
                      isa<InsertElementInst>(i) || isa<ReturnInst>(i) || isa<IntrinsicInst>(i);
          if (!skip)
            for (unsigned k = 0; k < i.getNumOperands(); ++k) {
              const Value *v = i.getOperand(k);
              if (isa<UndefValue>(v) && !v->getType()->isLabelTy() && !v->getType()->isMetadataTy()) {
                emit(i, "undefined_operand", json::Object{{"operand", int64_t(k)}, {"context", json::Array{}}});
                break;
              }
              if (auto *phi = dyn_cast<PHINode>(v)) {
                bool und = false, other = false;
                for (auto &in : phi->incoming_values()) (isa<UndefValue>(in.get()) ? und : other) = true;
                if (und && other) { emit(i, "maybe_undefined_operand", json::Object{{"operand", int64_t(k)}, {"context", json::Array{}}}); break; }
              }
            }
        }
        // ---------- dereferences
        std::vector<const Value *> ops; deref_operands(i, ops);
        for (auto *op : ops) {
          // Dereference on the null edge of a test of the same value, in this frame; or
          // protected by the non-null edge of such a test (then nothing below is claimed).
          bool guarded = false; const Instruction *guard_at = nullptr;
          {
            auto names = aliases(op, dl);
            for (auto &t : null_tests(names)) {
              if (t.br->getFunction() != &f) continue;
              if (dt.dominates(BasicBlockEdge(t.br->getParent(), t.br->getSuccessor(t.null_succ)), i.getParent()))
                emit(i, "dereference_after_null_test", json::Object{{"test", pos(*t.br)}, {"context", json::Array{}}});
              if (dt.dominates(BasicBlockEdge(t.br->getParent(), t.br->getSuccessor(1 - t.null_succ)), i.getParent())) { guarded = true; guard_at = t.br; }
            }
          }
          // A null test of another read of the same cell protects this one too (no claim then).
          if (!guarded) {
            int64_t o2 = 0; bool ok2 = true;
            const Value *b2 = r.strip(op, o2, ok2);
            if (auto *ld = dyn_cast<LoadInst>(b2)) {
              const Value *cell = ld->getPointerOperand()->stripPointerCasts();
              if (isa<AllocaInst>(cell) || isa<GlobalVariable>(cell))
                for (auto *cu : cell->users()) if (auto *other = dyn_cast<LoadInst>(cu)) if (other->getFunction() == &f)
                  for (auto &t : null_tests(aliases(other, dl)))
                    if (t.br->getFunction() == &f &&
                        dt.dominates(BasicBlockEdge(t.br->getParent(), t.br->getSuccessor(1 - t.null_succ)), i.getParent())) { guarded = true; guard_at = t.br; }
            }
          }
          if (guarded) {
            emit(i, "null_checked", json::Object{{"tier", "sanitized"}, {"sanitizer", "the dereference is on the non-null edge of a null test"},
                                                 {"sanitizer_at", pos(*guard_at)}, {"context", json::Array{}}});
            continue;
          }
          std::vector<Chain> chains{{}};
          std::function<void(Chain &)> extend = [&](Chain &cur) {
            if (cur.size() >= 5 || chains.size() > 96) return;
            const Function *top = cur.empty() ? &f : cur.back()->getFunction();
            for (auto *q : callers[top]) {
              bool cycle = q->getFunction() == &f;
              for (auto *x : cur) cycle |= x->getFunction() == q->getFunction();
              if (cycle) continue;
              cur.push_back(q); chains.push_back(cur); extend(cur); cur.pop_back();
              if (chains.size() > 96) return;
            }
          };
          { Chain cur; extend(cur); }
          for (auto &chain : chains) {
            if (!chain.empty()) {
              bool ok = unavoidable(&i, chain[0]);
              for (size_t k = 0; ok && k + 1 < chain.size(); ++k) ok = unavoidable(chain[k], chain[k + 1]);
              if (!ok) continue;
            }
            Res res; std::set<const Value *> open; r.budget = 256;
            r.resolve(op, &i, chain, 0, open, res);
            if (res.unknown()) continue;
            json::Array context; for (auto *q : chain) context.push_back(pos(*q));
            if (res.all(Origin::Null)) {
              emit(i, "null_dereference", json::Object{{"context", std::move(context)}});
              continue;
            }
            bool api = false, other = false;
            for (auto &o : res.origins) { if (o.k == Origin::Api) api = true; else if (o.k != Origin::Null) other = true; }
            if (!api || other) continue;
            // Any comparison with null of a value on the path: in this frame it must dominate the
            // dereference to count; elsewhere any comparison counts as a check.
            bool checked = false; json::Array after; const Instruction *check_at = nullptr;
            // A later test counts as "after the dereference" only for the very value dereferenced.
            auto own = aliases(op, dl);
            for (auto &pv : res.path) {
              auto names = aliases(pv.first, dl);
              for (auto *nm : names)
              for (auto *u : nm->users()) {
                auto *cmp = dyn_cast<ICmpInst>(u);
                if (!cmp || !(isa<ConstantPointerNull>(cmp->getOperand(1)) || isa<ConstantPointerNull>(cmp->getOperand(0)))) continue;
                if (cmp->getFunction() != &f) { checked = true; if (!check_at) check_at = cmp; continue; }
                if (dt.dominates(cmp, &i)) { checked = true; check_at = cmp; }
                else if (dt.dominates(&i, cmp)) { if (own.count(nm)) after.push_back(pos(*cmp)); }
                else if (block_reaches(cmp->getParent(), i.getParent())) checked = true;   // a test on some paths before it: do not claim
                else if (!block_reaches(i.getParent(), cmp->getParent())) continue;        // a test on a disjoint branch cannot guard it
                else if (own.count(nm)) after.push_back(pos(*cmp));
              }
              // A value passed to a defined function that tests its parameter is also checked.
              for (auto *u : pv.first->users())
                if (auto *c = dyn_cast<CallBase>(u)) if (auto *g = c->getCalledFunction()) if (!g->isDeclaration())
                  if (c->getFunction() != &f || dt.dominates(c, &i))      // the helper runs before the dereference
                  for (unsigned k = 0; k < c->arg_size(); ++k) if (c->getArgOperand(k) == pv.first)
                    for (auto *au : g->getArg(k)->users()) if (isa<ICmpInst>(au)) checked = true;
            }
            // A cell the value went through counts as checked if any read of that cell is tested.
            for (auto &cl : res.cells) {
              if (checked) break;
              std::vector<const LoadInst *> loads; std::set<std::pair<const Value *, int64_t>> seen;
              r.readers(cl.first, 0, cl.second, 0, seen, loads);
              for (auto *ld : loads) if (compared_with_null(aliases(ld, dl))) { checked = true; break; }
            }
            if (checked) {
              json::Object d{{"tier", "sanitized"}, {"sanitizer", "the API result is compared with null before (or apart from) the dereference"},
                             {"context", std::move(context)}};
              if (check_at) d["sanitizer_at"] = pos(*check_at);
              emit(i, "null_checked", std::move(d));
              continue;
            }
            json::Array apis;
            for (auto &o : res.origins) if (o.k == Origin::Api) apis.push_back(json::Array{cast<CallBase>(o.at)->getCalledOperand()->stripPointerCasts()->getName().str(), pos(*o.at)});
            emit(i, "unchecked_api_result", json::Object{{"context", std::move(context)}, {"apis", std::move(apis)}, {"check_after", std::move(after)}});
          }
        }
      }
  }

  // ---------- never-written reads of private objects (constant offsets and counted loops)
  // Per-function analyses for SCEV, built on demand.
  struct FA {
    std::unique_ptr<DominatorTree> dt; std::unique_ptr<LoopInfo> li; std::unique_ptr<AssumptionCache> ac;
    std::unique_ptr<TargetLibraryInfoImpl> tlii; std::unique_ptr<TargetLibraryInfo> tli; std::unique_ptr<ScalarEvolution> se;
  };
  std::map<const Function *, FA> fas;
  auto fa = [&](const Function *cf) -> FA & {
    auto &x = fas[cf];
    if (!x.se) {
      Function &f = *const_cast<Function *>(cf);
      x.dt.reset(new DominatorTree(f)); x.li.reset(new LoopInfo(*x.dt)); x.ac.reset(new AssumptionCache(f));
      x.tlii.reset(new TargetLibraryInfoImpl(Triple(m->getTargetTriple()))); x.tli.reset(new TargetLibraryInfo(*x.tlii));
      x.se.reset(new ScalarEvolution(f, *x.tli, *x.ac, *x.dt, *x.li));
    }
    return x;
  };
  struct Access { const Instruction *at; int64_t lo, hi; bool write; Type *type = nullptr; bool after_own_read = false; bool widened = false;
                  const Instruction *inner = nullptr; };   // the instruction inside a callee, when 'at' is the call
  // Scalar field type at a byte offset of an allocated type (nullptr if none starts there).
  std::function<Type *(Type *, int64_t)> field_at = [&](Type *t, int64_t off) -> Type * {
    if (off < 0) return nullptr;
    if (auto *st = dyn_cast<StructType>(t)) {
      if (st->isOpaque()) return nullptr;
      auto *sl = dl.getStructLayout(st);
      if (uint64_t(off) >= sl->getSizeInBytes()) return nullptr;
      unsigned k = sl->getElementContainingOffset(off);
      return field_at(st->getElementType(k), off - int64_t(sl->getElementOffset(k)));
    }
    if (auto *at = dyn_cast<ArrayType>(t)) {
      uint64_t es = dl.getTypeAllocSize(at->getElementType());
      if (!es) return nullptr;
      return field_at(at->getElementType(), off % int64_t(es));
    }
    if (auto *vt = dyn_cast<VectorType>(t)) return off == 0 ? vt : nullptr;
    return off == 0 ? t : nullptr;
  };
  // Accesses through pointer v (relative byte offsets), attributed to 'site' when
  // they happen inside a callee. Returns false when some use is not understood.
  std::set<const PHINode *> phi_seen;
  std::function<bool(const Value *, int64_t, const Instruction *, unsigned, std::vector<Access> &)> collect =
      [&](const Value *v, int64_t base, const Instruction *site, unsigned depth, std::vector<Access> &acc) -> bool {
    for (auto *u : v->users()) {
      auto *ui = dyn_cast<Instruction>(u);
      if (!ui) return false;
      const Instruction *at = site ? site : ui;
      if (isa<BitCastInst>(ui)) { if (!collect(ui, base, site, depth, acc)) return false; continue; }
      // A merge that is this pointer on every reachable incoming edge (or an undefined pointer): an alias.
      if (auto *phi = dyn_cast<PHINode>(ui)) {
        bool alias = true, any = false;
        for (unsigned k = 0; k < phi->getNumIncomingValues(); ++k) {
          if (!reachable(phi->getIncomingBlock(k)) || !edge_folder.taken(phi->getIncomingBlock(k), phi->getParent())) continue;
          const Value *in = phi->getIncomingValue(k);
          if (in == v) any = true; else if (!isa<UndefValue>(in)) alias = false;
        }
        if (!alias || !any || !phi_seen.insert(phi).second) return false;
        if (!collect(phi, base, site, depth, acc)) return false;
        continue;
      }
      if (isa<ICmpInst>(ui) || isa<DbgInfoIntrinsic>(ui)) continue;
      if (auto *ii = dyn_cast<IntrinsicInst>(ui)) {
        auto id = ii->getIntrinsicID();
        if (id == Intrinsic::lifetime_start || id == Intrinsic::lifetime_end) continue;
        if (auto *ms = dyn_cast<MemSetInst>(ii)) if (ms->getRawDest() == v) if (auto *len = dyn_cast<ConstantInt>(ms->getLength())) {
          acc.push_back({at, base, base + int64_t(len->getZExtValue()), true}); continue;
        }
        if (auto *mt = dyn_cast<MemTransferInst>(ii)) if (auto *len = dyn_cast<ConstantInt>(mt->getLength())) {
          // Copying bytes out is not a use of their value; copying in writes them.
          if (mt->getRawDest() == v) { acc.push_back({at, base, base + int64_t(len->getZExtValue()), true}); continue; }
          // Copied out into a private local object (whole, from offset 0 of it): a read of the copy's bytes
          // that nothing else writes reads the source's bytes; it is attributed to the copy.
          auto *d = dyn_cast<AllocaInst>(mt->getRawDest()->stripPointerCasts());
          if (d && mt->getRawSource() == v && depth < 3 && !site) {
            std::vector<Access> inner;
            if (collect(d, 0, nullptr, depth + 1, inner)) {
              int64_t n = int64_t(len->getZExtValue());
              std::vector<std::pair<int64_t, int64_t>> other;
              for (auto &a : inner) if (a.write && a.at != mt) other.push_back({a.lo, a.hi});
              for (auto &a : inner) {
                if (a.write || a.lo < 0 || a.hi > n) continue;
                bool covered = false;
                for (auto &w : other) if (w.first < a.hi && a.lo < w.second) covered = true;   // any overlap: no claim
                if (!covered) acc.push_back({mt, base + a.lo, base + a.hi, false, a.type});
              }
            }
          }
          continue;
        }
        return false;
      }
      if (auto *l = dyn_cast<LoadInst>(ui)) {
        if (l->isVolatile()) return false;
        // Only a read whose value is used counts as a use of the bytes.
        bool used = false;
        for (auto *lu : l->users()) if (!isa<DbgInfoIntrinsic>(lu)) used = true;
        // Whole-aggregate and coerced loads only copy bytes (padding included); they are judged by field type below.
        // A read inside a callee is attributed to the call only if it runs on every returning path.
        if (site && !unavoidable(l, nullptr)) used = false;
        if (used && (l->getType()->isIntegerTy() || l->getType()->isFloatingPointTy() || l->getType()->isPointerTy()))
          acc.push_back({at, base, base + int64_t(dl.getTypeStoreSize(l->getType())), false, l->getType(), false, false, site ? l : nullptr});
        continue;
      }
      if (auto *s = dyn_cast<StoreInst>(ui)) {
        if (s->getValueOperand() == v || s->isVolatile()) return false;
        acc.push_back({at, base, base + int64_t(dl.getTypeStoreSize(s->getValueOperand()->getType())), true, nullptr, false, false, site ? s : nullptr}); continue;
      }
      if (auto *gep = dyn_cast<GetElementPtrInst>(ui)) {
        APInt step(dl.getIndexTypeSizeInBits(gep->getType()), 0);
        if (gep->accumulateConstantOffset(dl, step)) { if (!collect(gep, base + step.getSExtValue(), site, depth, acc)) return false; continue; }
        // Loop-affine address {v + s0, +d} over a loop with a constant trip count.
        FA &x = fa(gep->getFunction());
        auto *ar = dyn_cast<SCEVAddRecExpr>(x.se->getSCEV(const_cast<GetElementPtrInst *>(gep)));
        if (!ar || !ar->isAffine()) return false;
        const Loop *loop = ar->getLoop();
        auto *trips = dyn_cast<SCEVConstant>(x.se->getBackedgeTakenCount(loop));
        auto *start = dyn_cast<SCEVConstant>(x.se->getMinusSCEV(ar->getStart(), x.se->getSCEV(const_cast<Value *>(v))));
        auto *stride = dyn_cast<SCEVConstant>(ar->getStepRecurrence(*x.se));
        if (!trips || !start || !stride || stride->getAPInt().isNegative() || trips->getAPInt().getActiveBits() > 30) return false;
        int64_t s0 = start->getAPInt().getSExtValue(), d = stride->getAPInt().getSExtValue();
        SmallVector<BasicBlock *, 4> exits; loop->getExitingBlocks(exits);
        auto *latch = loop->getLoopLatch();
        if (!latch) return false;
        // Accesses relative to the per-iteration pointer, then widened over the iterations.
        std::vector<Access> inner;
        if (!collect(gep, 0, site, depth, inner)) return false;
        for (auto &a : inner) {
          const BasicBlock *bb = (site ? gep : a.at)->getParent();
          if (site) bb = gep->getParent();
          bool every = x.dt->dominates(bb, latch);
          bool before_exit = true;
          for (auto *e : exits) before_exit &= x.dt->dominates(bb, e);
          int64_t n = trips->getAPInt().getSExtValue() + (before_exit ? 1 : 0);
          if (n <= 0) continue;
          // A write counts only if it happens in every iteration; a read claims only the
          // iterations that execute it (its range is an over-approximation otherwise).
          if (a.write && !every) return false;
          // Keep the element-relative offset in lo's residue so the field type can be checked.
          Access w{a.at, base + s0 + a.lo, base + s0 + d * (n - 1) + a.hi, a.write, a.type, false, true};
          acc.push_back(w);
        }
        continue;
      }
      if (auto *c = dyn_cast<CallBase>(ui)) {
        auto *g = c->getCalledFunction();
        StringRef n = g ? g->getName() : "";
        if (n == "free" || n == "_ZdlPv" || n == "_ZdaPv" || n == "_ZdlPvm" || n == "_ZdaPvm") continue;
        // String routines: they read a string from its first element on, and some write an extent
        // that depends on the string (modelled as the whole rest of the object).
        if (g && g->isDeclaration()) {
          bool wide = n.startswith("wcs") || n.startswith("fw") || n.startswith("w") || n == "fputws";
          Type *et = wide ? Type::getInt32Ty(m->getContext()) : Type::getInt8Ty(m->getContext());
          int64_t es = wide ? 4 : 1;
          static const std::map<std::string, std::pair<std::vector<unsigned>, std::vector<unsigned>>> roles = {
              {"strcat", {{0, 1}, {0}}}, {"strncat", {{0, 1}, {0}}}, {"wcscat", {{0, 1}, {0}}}, {"wcsncat", {{0, 1}, {0}}},
              {"strcpy", {{1}, {0}}}, {"wcscpy", {{1}, {0}}}, {"strncpy", {{1}, {0}}}, {"wcsncpy", {{1}, {0}}},
              {"strlen", {{0}, {}}}, {"wcslen", {{0}, {}}}, {"strcmp", {{0, 1}, {}}}, {"wcscmp", {{0, 1}, {}}},
              {"strncmp", {{0, 1}, {}}}, {"strchr", {{0}, {}}}, {"strrchr", {{0}, {}}}, {"wcschr", {{0}, {}}},
              {"strstr", {{0, 1}, {}}}, {"puts", {{0}, {}}}, {"fputs", {{0}, {}}}, {"fputws", {{0}, {}}}, {"atoi", {{0}, {}}},
              {"atol", {{0}, {}}}, {"strtol", {{0}, {}}}, {"strtoul", {{0}, {}}}, {"atof", {{0}, {}}}, {"strdup", {{0}, {}}}};
          auto it = roles.find(n.str());
          bool handled = false;
          if (it != roles.end()) {
            handled = true;
            for (unsigned k = 0; k < c->arg_size(); ++k) if (c->getArgOperand(k) == v) {
              bool rd = std::count(it->second.first.begin(), it->second.first.end(), k), wr = std::count(it->second.second.begin(), it->second.second.end(), k);
              if (!rd && !wr) { handled = false; break; }
              if (rd) acc.push_back({at, base, base + es, false, et});
              if (wr) acc.push_back({at, base, int64_t(1) << 40, true, nullptr, !site && rd});
            }
          }
          // printf family with a literal format: the %s arguments are read as strings; v elsewhere: not understood.
          static const std::map<std::string, unsigned> fmt = {{"printf", 0}, {"fprintf", 1}, {"sprintf", 1}, {"snprintf", 2},
                                                              {"wprintf", 0}, {"fwprintf", 1}};
          auto ft = fmt.find(n.str());
          if (!handled && ft != fmt.end() && literal_format(c, ft->second)) {
            auto sa = string_args(c, ft->second);
            handled = true;
            for (unsigned k = 0; k < c->arg_size(); ++k) if (c->getArgOperand(k) == v) {
              if (k == ft->second || std::count(sa.begin(), sa.end(), k)) acc.push_back({at, base, base + es, false, et});
              else if ((n == "sprintf" || n == "snprintf") && k == 0) acc.push_back({at, base, int64_t(1) << 40, true});
              else { handled = false; break; }
            }
          }
          if (handled) continue;
        }
        if (!g || g->isDeclaration() || g->isVarArg() || depth >= 3 || c->getFunctionType() != g->getFunctionType()) return false;
        for (unsigned k = 0; k < c->arg_size(); ++k)
          if (c->getArgOperand(k) == v) {
            if (g->getArg(k)->hasByValAttr()) continue;
            if (!collect(g->getArg(k), base, site ? site : c, depth + 1, acc)) return false;
          }
        if (c->getCalledOperand() == v) return false;
        continue;
      }
      return false;       // any other use: the object may be written or read elsewhere
    }
    return true;
  };
  for (auto &f : *m) {
    if (f.isDeclaration()) continue;
    for (auto &b : f)
      if (reachable(&b))
      for (auto &i : b) {
        const Value *obj = nullptr; uint64_t size = 0; Type *layout = nullptr;
        if (auto *a = dyn_cast<AllocaInst>(&i)) {
          layout = a->getAllocatedType();
          // alloca() storage: untyped bytes, judged like a heap object.
          if (a->isArrayAllocation() && layout->isIntegerTy(8)) layout = nullptr;
          auto *count = dyn_cast<ConstantInt>(a->getArraySize());
          if (!count || count->getValue().getActiveBits() > 31) continue;
          // Scalars mem2reg could not promote are kept too (their address is taken).
          obj = a; size = dl.getTypeAllocSize(a->getAllocatedType()) * count->getZExtValue();
        } else if (auto *c = dyn_cast<CallBase>(&i)) {
          auto *g = c->getCalledFunction();
          if (!g || !g->isDeclaration() || c->arg_size() < 1) continue;
          StringRef n = g->getName();
          if (n != "malloc" && n != "_Znam" && n != "_Znaj" && n != "_Znwm" && n != "_Znwj") continue;
          auto *len = dyn_cast<ConstantInt>(c->getArgOperand(0));
          if (!len || len->getValue().getActiveBits() > 31) continue;
          obj = c; size = len->getZExtValue();
        } else continue;
        std::vector<Access> acc;
        phi_seen.clear();
        if (!collect(obj, 0, nullptr, 0, acc)) continue;
        std::vector<std::pair<int64_t, int64_t>> written;
        for (auto &a : acc) if (a.write) written.push_back({a.lo, a.hi});
        std::sort(written.begin(), written.end());
        // A routine that reads a string and then appends to it: its own write does not precede its read.
        auto written_except = [&](const Instruction *self) {
          std::vector<std::pair<int64_t, int64_t>> w;
          for (auto &a : acc) if (a.write && !(a.at == self && a.after_own_read)) w.push_back({a.lo, a.hi});
          std::sort(w.begin(), w.end());
          return w;
        };
        std::set<std::pair<const Instruction *, int64_t>> done;
        std::set<const Instruction *> beyond_done;
        for (auto &a : acc) {
          // A scalar access at exact offsets that reaches past the object: it reads or writes bytes of
          // something else (a scalar viewed through a wider type, a non-structure viewed as a structure).
          if (!a.widened && a.lo >= 0 && a.hi > int64_t(size) && a.hi - a.lo <= 64 && reachable(a.at->getParent()) &&
              !beyond_done.count(a.at)) {
            beyond_done.insert(a.at);
            emit(*a.at, "access_beyond_object", json::Object{{"object", pos(*cast<Instruction>(obj))}, {"object_bytes", int64_t(size)},
                                                             {"access_lo", a.lo}, {"access_hi", a.hi}, {"write", a.write}, {"context", json::Array{}}});
            // and inside the callee, in the context of that call
            if (a.inner) emit(*a.inner, "access_beyond_object", json::Object{{"object", pos(*cast<Instruction>(obj))}, {"object_bytes", int64_t(size)},
                                                             {"access_lo", a.lo}, {"access_hi", a.hi}, {"write", a.write}, {"context", [&] { json::Array cx; cx.push_back(pos(*a.at)); return cx; }()}});
          }
          if (a.write || a.lo < 0 || a.hi > int64_t(size) || !reachable(a.at->getParent())) continue;
          // The read must be of the scalar the object declares at that offset (not a reinterpreting
          // copy); for heap objects without a declared layout, any scalar read counts.
          if (layout) {
            Type *ft = field_at(layout, a.lo);
            if (!ft || !a.type || dl.getTypeStoreSize(ft) < dl.getTypeStoreSize(a.type) ||
                (ft->isIntegerTy() != a.type->isIntegerTy() && !(ft->isStructTy()))) {
              // unions are laid out as their largest member; a narrower member store then a full read is kept
              if (!ft || !a.type || ft != a.type) continue;
            }
            if (ft != a.type && !(ft->isIntegerTy() && a.type->isIntegerTy() && ft->getIntegerBitWidth() >= a.type->getIntegerBitWidth())) continue;
          }
          int64_t cur = a.lo;
          bool self_writes = false;
          for (auto &x : acc) if (x.write && x.at == a.at && x.after_own_read) self_writes = true;
          for (auto &w : self_writes ? written_except(a.at) : written) {
            if (w.second <= cur) continue;
            if (w.first > cur) break;
            cur = w.second;
            if (cur >= a.hi) break;
          }
          if (cur >= a.hi || !done.insert({a.at, cur}).second) continue;
          emit(*a.at, "never_written_read", json::Object{{"object", pos(*cast<Instruction>(obj))}, {"first_unwritten_byte", cur},
                                                         {"read_lo", a.lo}, {"read_hi", a.hi}, {"object_bytes", int64_t(size)},
                                                         {"written_ranges", int64_t(written.size())}, {"context", json::Array{}}});
        }
      }
  }
  if (unpromoted) uninitialized_paths(*unpromoted, out);
  outs() << json::Value(std::move(out)) << "\n";
}
