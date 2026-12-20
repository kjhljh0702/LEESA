// Origin of the pointer handed to a release routine, in LLVM 10 IR.
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_release.cpp -o build/typed-release \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// For each direct call of free / realloc(arg 0) / operator delete / delete[]
// and each calling context of up to three direct callers, the argument is
// resolved to an origin: a stack object, a static object, or the result of a
// C allocation, operator new or operator new[], with its offset. Resolution
// follows constant offsets, casts, PHI / select (every non-null incoming value
// must give the same origin), arguments bound by the context, returns of
// defined callees, and loads from memory cells whose every writer is visible
// (non-escaping globals and locals). Anything else abstains.
//
// Output: JSON array of {file,line,column,release,origin,offset,advanced,
// loop_line,context,via}. The caller decides which origin/release pairs are
// defects. "advanced" means the pointer is the loop-advanced value of the
// origin (offset grows by a positive constant per iteration).
#include "llvm/IR/CFG.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DebugInfoMetadata.h"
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

// True when the module defines main: then it is taken to be the whole program, and the
// writers of an external global are all visible. Otherwise only internal globals are.
static bool closed_program = false;
enum Kind { Unknown, Null, Stack, Static, CAlloc, New, NewArray };
static const char *name(Kind k) {
  switch (k) {
  case Stack: return "stack"; case Static: return "static"; case CAlloc: return "c_allocation";
  case New: return "operator_new"; case NewArray: return "operator_new_array"; default: return "unknown";
  }
}
struct Fact {
  Kind kind = Unknown;
  bool exact = true;      // offset is the single known value below
  int64_t offset = 0;
  bool advanced = false;  // loop-advanced by a positive constant per iteration
  int loop_line = 0;
  std::string advance_file;
  std::string via;        // "return", "memory", ...
  const Function *frame = nullptr;   // owner of a stack object
  unsigned mixed = 0;                // bit set of kinds when incoming origins disagree (kind == Unknown)
  bool input_split = false;          // ... and the branch choosing among them tests an input value (both ways feasible)
};

// A value produced by a random / input routine, directly, through arithmetic, or as the result of a
// defined function every return of which is such a value. Branches on it can go either way.
static bool input_value(const Value *v, unsigned d = 0) {
  if (d > 6) return false;
  if (auto *c = dyn_cast<CastInst>(v)) return input_value(c->getOperand(0), d + 1);
  if (auto *b = dyn_cast<BinaryOperator>(v))
    return (input_value(b->getOperand(0), d + 1) && isa<ConstantInt>(b->getOperand(1))) ||
           (input_value(b->getOperand(1), d + 1) && isa<ConstantInt>(b->getOperand(0)));
  if (auto *cmp = dyn_cast<ICmpInst>(v))
    return (input_value(cmp->getOperand(0), d + 1) && isa<ConstantInt>(cmp->getOperand(1))) ||
           (input_value(cmp->getOperand(1), d + 1) && isa<ConstantInt>(cmp->getOperand(0)));
  if (auto *c = dyn_cast<CallBase>(v)) {
    auto *f = c->getCalledFunction();
    if (!f) return false;
    if (f->isDeclaration()) return f->getName() == "rand" || f->getName() == "random";
    bool any = false;
    for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
      if (!r->getReturnValue() || !input_value(r->getReturnValue(), d + 1)) return false;
      any = true;
    }
    return any;
  }
  return false;
}
// Do the incoming edges of phi come from both outcomes of a branch that tests an input value?
static bool input_split(const PHINode *phi) {
  const BasicBlock *b = phi->getParent();
  DominatorTree dt(*const_cast<Function *>(b->getParent()));
  auto *node = dt.getNode(const_cast<BasicBlock *>(b));
  if (!node || !node->getIDom()) return false;
  auto *br = dyn_cast<BranchInst>(node->getIDom()->getBlock()->getTerminator());
  if (!br || !br->isConditional() || !input_value(br->getCondition())) return false;
  // each incoming block lies under exactly one of the two outcomes
  bool side[2] = {false, false};
  for (auto *in : phi->blocks())
    for (unsigned s = 0; s < 2; ++s)
      if (dt.dominates(BasicBlockEdge(br->getParent(), br->getSuccessor(s)), in) || (in == br->getParent() && br->getSuccessor(s) == b)) side[s] = true;
  return side[0] && side[1];
}

static Kind allocation(const CallBase &c) {
  auto *f = c.getCalledFunction();
  if (!f || !f->isDeclaration()) return Unknown;
  StringRef n = f->getName();
  static const std::set<std::string> calloc_family = {"malloc", "calloc", "realloc", "strdup", "strndup", "wcsdup",
                                                      "_strdup", "_wcsdup", "aligned_alloc", "reallocarray"};
  if (calloc_family.count(n.str())) return CAlloc;
  if (n == "_Znwm" || n == "_Znwj" || n == "_ZnwmRKSt9nothrow_t" || n == "_ZnwjRKSt9nothrow_t") return New;
  if (n == "_Znam" || n == "_Znaj" || n == "_ZnamRKSt9nothrow_t" || n == "_ZnajRKSt9nothrow_t") return NewArray;
  return Unknown;
}
static StringRef release(const CallBase &c) {
  auto *f = c.getCalledFunction();
  if (!f || !f->isDeclaration() || c.arg_size() == 0 || !c.getArgOperand(0)->getType()->isPointerTy()) return {};
  StringRef n = f->getName();
  if (n == "free" || n == "realloc") return n;
  if (n == "_ZdlPv" || n == "_ZdlPvm" || n == "_ZdlPvj" || n == "_ZdlPvRKSt9nothrow_t") return "delete";
  if (n == "_ZdaPv" || n == "_ZdaPvm" || n == "_ZdaPvj" || n == "_ZdaPvRKSt9nothrow_t") return "delete_array";
  return {};
}

struct Resolver {
  const DataLayout &dl;
  std::map<const Function *, std::vector<const CallBase *>> callers;
  unsigned budget = 0;

  const Value *strip(const Value *p, int64_t &off, bool &ok) {
    unsigned bits = dl.getIndexTypeSizeInBits(p->getType());
    APInt step(bits ? bits : 64, 0);
    p = p->stripAndAccumulateConstantOffsets(dl, step, false);
    if (step.getMinSignedBits() > 48) ok = false;
    else off += step.getSExtValue();
    return p;
  }

  // Combine incoming facts; null/undef incoming values were already skipped.
  static Fact merge(const std::vector<Fact> &in) {
    Fact out;
    bool seen = false;
    unsigned kinds = 0; bool unknown = false;
    for (auto &f : in) {
      if (f.kind == Unknown && f.mixed) { kinds |= f.mixed; continue; }
      if (f.kind == Unknown) unknown = true;
      else if (f.kind != Null) kinds |= 1u << f.kind;
    }
    // Every incoming value resolved, but to different origins: record them.
    if (!unknown && (kinds & (kinds - 1))) { Fact m; m.mixed = kinds; return m; }
    for (auto &f : in) {
      if (f.kind == Null) continue;
      if (f.kind == Unknown) return Fact{};
      if (!seen) { out = f; seen = true; continue; }
      if (f.kind != out.kind || f.frame != out.frame) return Fact{};
      if (!f.exact || !out.exact || f.offset != out.offset) out.exact = false;
      out.advanced = out.advanced && f.advanced;
      if (f.via != out.via) out.via = out.via.empty() ? f.via : out.via;
    }
    if (!seen) { Fact n; n.kind = Null; return n; }
    return out;
  }

  Fact resolve(const Value *p, const Chain &chain, unsigned depth, int64_t off, std::set<const Value *> &open) {
    for (;;) {
      bool ok = true;
      p = strip(p, off, ok);
      if (!ok) return Fact{};
      if (isa<ConstantPointerNull>(p) || isa<UndefValue>(p)) { Fact f; f.kind = Null; return f; }
      if (auto *a = dyn_cast<Argument>(p)) {
        if (depth >= chain.size() || a->getParent() != chain[depth]->getCalledFunction() || a->hasByValAttr()) return Fact{};
        p = chain[depth]->getArgOperand(a->getArgNo());
        ++depth;
        continue;
      }
      if (!budget || !open.insert(p).second) return Fact{};
      --budget;
      Fact r = node(p, chain, depth, off, open);
      open.erase(p);
      return r;
    }
  }

  Fact node(const Value *p, const Chain &chain, unsigned depth, int64_t off, std::set<const Value *> &open) {
    if (auto *a = dyn_cast<AllocaInst>(p)) { Fact f; f.kind = Stack; f.offset = off; f.frame = a->getFunction(); return f; }
    if (auto *g = dyn_cast<GlobalVariable>(p)) {
      if (g->isThreadLocal()) return Fact{};
      Fact f; f.kind = Static; f.offset = off; return f;
    }
    if (auto *s = dyn_cast<SelectInst>(p)) {
      return merge({resolve(s->getTrueValue(), chain, depth, off, open), resolve(s->getFalseValue(), chain, depth, off, open)});
    }
    if (auto *phi = dyn_cast<PHINode>(p)) {
      std::vector<Fact> in;
      bool advances = false;
      int advance_line = 0; std::string advance_file;
      for (auto &u : phi->incoming_values()) {
        int64_t step = 0; bool ok = true;
        const Value *base = strip(u.get(), step, ok);
        if (!ok) return Fact{};
        if (base == phi) {                 // value carried around a loop
          if (step > 0) {
            advances = true;
            if (auto *ui = dyn_cast<Instruction>(u.get())) {
              auto where = pos(*ui);
              if (!where.empty()) { advance_line = int(*where[1].getAsInteger()); advance_file = where[0].getAsString()->str(); }
            }
          }
          else if (step < 0) return Fact{};
          continue;
        }
        in.push_back(resolve(u.get(), chain, depth, off, open));
      }
      Fact f = merge(in);
      if (f.mixed && input_split(phi)) f.input_split = true;
      if (advances && f.kind != Unknown && f.kind != Null) {
        f.advanced = true; f.exact = false;
        f.loop_line = advance_line; f.advance_file = advance_file;
      }
      return f;
    }
    if (auto *c = dyn_cast<CallBase>(p)) {
      Kind k = allocation(*c);
      if (k != Unknown) { Fact f; f.kind = k; f.offset = off; return f; }
      auto *dest = c->getCalledFunction();
      if (!dest) return Fact{};
      // Placement new and similar: a defined callee whose returns all resolve.
      if (dest->isDeclaration() || dest->isVarArg() || !dest->hasExactDefinition() && !dest->hasLinkOnceODRLinkage() &&
          !dest->hasWeakODRLinkage()) return Fact{};
      if (dest->isInterposable() && !dest->hasLinkOnceODRLinkage() && !dest->hasWeakODRLinkage()) return Fact{};
      Chain inside{c};
      inside.insert(inside.end(), chain.begin() + std::min<size_t>(depth, chain.size()), chain.end());
      std::vector<Fact> in;
      for (auto &b : *dest)
        if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) {
          if (!r->getReturnValue()) return Fact{};
          Fact f = resolve(r->getReturnValue(), inside, 0, off, open);
          // A callee's own local is dead after the return; only a caller's object survives.
          if (f.kind == Stack && f.frame == dest) return Fact{};
          in.push_back(f);
        }
      Fact f = merge(in);
      if (f.kind != Unknown && f.kind != Null) f.via = f.via.empty() ? "return" : f.via;
      return f;
    }
    if (auto *l = dyn_cast<LoadInst>(p)) {
      if (l->isVolatile() || !l->getType()->isPointerTy()) return Fact{};
      Fact f = cell(l, chain, depth, open);
      if (f.kind != Unknown && f.kind != Null) {
        // The value read is a pointer; the read's own offset is not part of it.
        f.offset += off;
        if (!f.exact) f.exact = false;
        f.via = "memory";
      }
      return f;
    }
    return Fact{};
  }

  // ----- memory cells: (base object, constant offset), every writer visible.
  struct Cell { const Value *base = nullptr; int64_t off = 0; };
  std::map<const Value *, int> escape_cache;

  // Uses of v (an address inside the object) that are not loads/stores through it.
  bool contained(const Value *v, unsigned depth, std::set<const Value *> &seen) {
    if (!seen.insert(v).second) return true;
    for (auto *u : v->users()) {
      if (auto *l = dyn_cast<LoadInst>(u)) { if (l->isVolatile()) return false; continue; }
      if (auto *s = dyn_cast<StoreInst>(u)) {
        if (s->getValueOperand() == v || s->isVolatile()) return false;
        continue;
      }
      if (isa<BitCastInst>(u) || isa<GetElementPtrInst>(u) || isa<AddrSpaceCastInst>(u)) {
        if (!contained(u, depth, seen)) return false;
        continue;
      }
      if (auto *ce = dyn_cast<ConstantExpr>(u)) {
        if (ce->getOpcode() == Instruction::BitCast || ce->getOpcode() == Instruction::GetElementPtr) {
          if (!contained(ce, depth, seen)) return false;
          continue;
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
            if (f->getArg(i)->hasByValAttr()) continue;     // the callee gets a copy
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
    if (auto *g = dyn_cast<GlobalVariable>(base)) ok = !g->isThreadLocal() && g->hasDefinitiveInitializer() && !g->isConstant() &&
                                                       (g->hasLocalLinkage() || (g->hasExternalLinkage() && closed_program));
    else ok = isa<AllocaInst>(base);
    if (ok) { std::set<const Value *> seen; ok = contained(base, 0, seen); }
    escape_cache[base] = ok;
    return ok;
  }

  // Every store into (base, off): direct ones in the module, and stores through
  // parameters of defined callees that receive an address inside the object.
  void writers(const Value *v, int64_t at, int64_t want, unsigned depth, std::set<std::pair<const Value *, int64_t>> &seen,
               std::vector<const StoreInst *> &out, bool &partial) {
    if (!seen.insert({v, at}).second) return;
    for (auto *u : v->users()) {
      if (auto *s = dyn_cast<StoreInst>(u)) {
        if (s->getPointerOperand() != v) continue;
        uint64_t width = dl.getTypeStoreSize(s->getValueOperand()->getType());
        if (at == want && s->getValueOperand()->getType()->isPointerTy()) out.push_back(s);
        else if (at < want + 8 && at + int64_t(width) > want) partial = true;     // overlaps the cell differently
        continue;
      }
      if (auto *gep = dyn_cast<GEPOperator>(u)) {
        APInt step(dl.getIndexTypeSizeInBits(gep->getType()), 0);
        if (!gep->accumulateConstantOffset(dl, step)) { partial = true; continue; }
        writers(u, at + step.getSExtValue(), want, depth, seen, out, partial);
        continue;
      }
      if (isa<BitCastInst>(u) || isa<AddrSpaceCastInst>(u) || (isa<ConstantExpr>(u) && cast<ConstantExpr>(u)->getOpcode() == Instruction::BitCast)) {
        writers(u, at, want, depth, seen, out, partial);
        continue;
      }
      if (auto *c = dyn_cast<CallBase>(u)) {
        auto *f = c->getCalledFunction();
        if (!f || f->isDeclaration() || depth >= 3) continue;
        for (unsigned i = 0; i < c->arg_size(); ++i)
          if (c->getArgOperand(i) == v && !f->getArg(i)->hasByValAttr()) writers(f->getArg(i), at, want, depth + 1, seen, out, partial);
      }
    }
  }

  Fact cell(const LoadInst *l, const Chain &chain, unsigned depth, std::set<const Value *> &open) {
    int64_t off = 0;
    const Value *p = l->getPointerOperand();
    unsigned d = depth;
    for (;;) {
      bool ok = true;
      p = strip(p, off, ok);
      if (!ok) return Fact{};
      if (auto *a = dyn_cast<Argument>(p)) {
        if (d >= chain.size() || a->getParent() != chain[d]->getCalledFunction() || a->hasByValAttr()) return Fact{};
        p = chain[d]->getArgOperand(a->getArgNo()); ++d; continue;
      }
      break;
    }
    if (!isa<AllocaInst>(p) && !isa<GlobalVariable>(p)) return Fact{};
    if (!private_object(p)) return Fact{};
    std::vector<const StoreInst *> stores;
    bool partial = false;
    std::set<std::pair<const Value *, int64_t>> seen;
    writers(p, 0, off, 0, seen, stores, partial);
    if (partial) return Fact{};
    std::vector<Fact> in;
    if (auto *g = dyn_cast<GlobalVariable>(p)) {
      const Constant *init = g->getInitializer();
      if (!init->isNullValue()) return Fact{};          // a non-null initial pointer is not modelled
      Fact n; n.kind = Null; in.push_back(n);
    }
    if (stores.empty()) return Fact{};                   // never written: uninitialised
    // The stored values are resolved in the frame that stores them. A store
    // inside a callee binds that callee's parameters to the actual of the call
    // that passed the object, so only stores directly in the object's frame or
    // with context-free values are usable.
    bool advances = false; int advance_line = 0; std::string advance_file;
    for (auto *s : stores) {
      const Value *v = s->getValueOperand();
      {
        int64_t step = 0; bool ok = true;
        const Value *b = strip(v, step, ok);
        if (auto *again = dyn_cast<LoadInst>(b)) {
          int64_t o = 0; bool ok2 = true;
          const Value *q = strip(again->getPointerOperand(), o, ok2);
          if (ok && ok2 && q == p && o == off) {            // same cell, read and written back
            if (step < 0) return Fact{};
            if (step > 0) {
              advances = true;
              auto where = pos(*s);
              if (!where.empty()) { advance_line = int(*where[1].getAsInteger()); advance_file = where[0].getAsString()->str(); }
            }
            continue;
          }
        }
      }
      Chain none;
      // Stored values that depend on a parameter of their own function need that
      // function's caller; resolve them in every direct caller and merge.
      Fact f = resolve(v, none, 0, 0, open);
      if (f.kind == Unknown) {
        auto *fn = s->getFunction();
        std::vector<Fact> each;
        for (auto *q : callers[fn]) each.push_back(resolve(v, Chain{q}, 0, 0, open));
        if (each.empty()) return Fact{};
        f = merge(each);
      }
      if (f.kind == Unknown && !f.mixed) return Fact{};
      in.push_back(f);
    }
    Fact f = merge(in);
    if (advances && f.kind != Unknown && f.kind != Null) {
      f.advanced = true; f.exact = false; f.loop_line = advance_line; f.advance_file = advance_file;
    }
    return f;
  }
};

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  LLVMContext ctx; SMDiagnostic err;
  auto m = parseIRFile(argv[1], err, ctx);
  if (!m) { err.print(argv[0], errs()); return 2; }
  { auto *mf = m->getFunction("main"); closed_program = mf && !mf->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM"); }
  Resolver r{m->getDataLayout(), {}, 0};
  for (auto &f : *m)
    for (auto &b : f)
      for (auto &i : b)
        if (auto *c = dyn_cast<CallBase>(&i))
          if (auto *dest = c->getCalledFunction())
            if (!dest->isDeclaration() && dest != &f && c->getFunctionType() == dest->getFunctionType() && !pos(i).empty())
              r.callers[dest].push_back(c);
  // A fact taken from a caller is used only if, in every frame of the chain, the
  // call (or the release) is reached on every path from the function's entry
  // that returns. For the release itself, a test of its own argument against
  // null is transparent: on the null edge nothing is released and no claim is made.
  // Calls on the way are assumed to return; paths ending in 'unreachable' are ignored.
  // Value of an internal global just before call q: a store of a constant to it
  // earlier in q's block with no call or other store in between.
  auto known_at = [&](const CallBase *q, const GlobalVariable *g) -> Optional<APInt> {
    if (!q || !g->hasLocalLinkage()) return None;
    for (auto *it = q->getPrevNode(); it; it = it->getPrevNode()) {
      if (auto *st = dyn_cast<StoreInst>(it)) {
        if (st->getPointerOperand()->stripPointerCasts() == g) {
          if (auto *ci = dyn_cast<ConstantInt>(st->getValueOperand())) return ci->getValue();
          return None;
        }
        continue;     // a store elsewhere; only direct writers of g matter, and g is not address-taken below
      }
      if (auto *call = dyn_cast<CallBase>(it)) if (!isa<DbgInfoIntrinsic>(call)) return None;
    }
    return None;
  };
  auto address_taken = [&](const GlobalVariable *g) {
    for (auto *u : g->users()) {
      if (isa<LoadInst>(u)) continue;
      if (auto *st = dyn_cast<StoreInst>(u)) { if (st->getPointerOperand() == g) continue; }
      return true;
    }
    return false;
  };
  // Condition of the entry block's branch, decided by a global known at call q.
  auto decided = [&](const BasicBlock *bb, const CallBase *q) -> int {
    auto *br = dyn_cast<BranchInst>(bb->getTerminator());
    if (!q || !br || !br->isConditional() || bb != &bb->getParent()->getEntryBlock()) return -1;
    const Value *c = br->getCondition();
    const ICmpInst *cmp = dyn_cast<ICmpInst>(c);
    const Value *x = cmp ? cmp->getOperand(0) : c;
    if (auto *cast = dyn_cast<CastInst>(x)) x = cast->getOperand(0);
    auto *load = dyn_cast<LoadInst>(x);
    if (!load || load->isVolatile() || load->getParent() != bb) return -1;
    auto *g = dyn_cast<GlobalVariable>(load->getPointerOperand()->stripPointerCasts());
    if (!g || address_taken(g)) return -1;
    for (auto *it = load->getPrevNode(); it; it = it->getPrevNode())
      if ((isa<CallBase>(it) && !isa<DbgInfoIntrinsic>(it)) || isa<StoreInst>(it)) return -1;
    auto v = known_at(q, g);
    if (!v) return -1;
    APInt val = *v;
    if (val.getBitWidth() != load->getType()->getIntegerBitWidth()) return -1;
    if (auto *cast = dyn_cast<CastInst>(cmp ? cmp->getOperand(0) : c)) {
      if (isa<TruncInst>(cast)) val = val.trunc(cast->getType()->getIntegerBitWidth());
      else if (isa<ZExtInst>(cast)) val = val.zext(cast->getType()->getIntegerBitWidth());
      else if (isa<SExtInst>(cast)) val = val.sext(cast->getType()->getIntegerBitWidth());
      else return -1;
    }
    if (!cmp) return val.isNullValue() ? 1 : 0;              // br i1 %v: true -> successor 0
    auto *rhs = dyn_cast<ConstantInt>(cmp->getOperand(1));
    if (!rhs || rhs->getValue().getBitWidth() != val.getBitWidth()) return -1;
    const APInt &r2 = rhs->getValue();
    bool t;
    switch (cmp->getPredicate()) {
    case ICmpInst::ICMP_EQ: t = val == r2; break;   case ICmpInst::ICMP_NE: t = val != r2; break;
    case ICmpInst::ICMP_UGT: t = val.ugt(r2); break; case ICmpInst::ICMP_UGE: t = val.uge(r2); break;
    case ICmpInst::ICMP_ULT: t = val.ult(r2); break; case ICmpInst::ICMP_ULE: t = val.ule(r2); break;
    case ICmpInst::ICMP_SGT: t = val.sgt(r2); break; case ICmpInst::ICMP_SGE: t = val.sge(r2); break;
    case ICmpInst::ICMP_SLT: t = val.slt(r2); break; case ICmpInst::ICMP_SLE: t = val.sle(r2); break;
    default: return -1;
    }
    return t ? 0 : 1;
  };
  auto unavoidable = [&](const Instruction *i, const Value *released, const CallBase *q) {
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
      if (auto *br = dyn_cast<BranchInst>(t)) if (released && br->isConditional())
        if (auto *cmp = dyn_cast<ICmpInst>(br->getCondition()))
          if (cmp->isEquality() && isa<ConstantPointerNull>(cmp->getOperand(1))) {
            const Value *x = cmp->getOperand(0)->stripPointerCasts();
            if (x == released->stripPointerCasts()) {
              bool eq = cmp->getPredicate() == ICmpInst::ICMP_EQ;
              work.push_back(br->getSuccessor(eq ? 1 : 0));    // the non-null edge only
              continue;
            }
          }
      for (auto *succ : successors(bb)) work.push_back(succ);
    }
    return true;
  };
  json::Array out;
  for (auto &f : *m)
    for (auto &b : f)
      for (auto &i : b) {
        auto *c = dyn_cast<CallBase>(&i);
        if (!c) continue;
        StringRef rel = release(*c);
        if (rel.empty() || pos(i).empty()) continue;
        std::vector<Chain> chains{{}};
        std::function<void(Chain &)> extend = [&](Chain &cur) {
          if (cur.size() >= 5 || chains.size() > 96) return;
          const Function *top = cur.empty() ? &f : cur.back()->getFunction();
          for (auto *q : r.callers[top]) {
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
            bool ok = unavoidable(c, c->getArgOperand(0), chain[0]);
            for (size_t k = 0; ok && k + 1 < chain.size(); ++k) ok = unavoidable(chain[k], nullptr, chain[k + 1]);
            if (!ok) continue;
          }
          std::set<const Value *> open;
          r.budget = 256;
          Fact fact = r.resolve(c->getArgOperand(0), chain, 0, 0, open);
          if (fact.kind == Null || (fact.kind == Unknown && !fact.mixed)) continue;
          json::Array kinds;
          for (int k = Stack; k <= NewArray; ++k) if (fact.mixed & (1u << k)) kinds.push_back(name(Kind(k)));
          json::Array context;
          for (auto *q : chain) context.push_back(pos(*q));
          json::Object row{{"where", pos(i)}, {"release", rel.str()}, {"origin", name(fact.kind)},
                           {"offset_exact", fact.exact}, {"offset", fact.offset}, {"advanced", fact.advanced},
                           {"loop_line", int64_t(fact.loop_line)}, {"advance_file", fact.advance_file}, {"context", std::move(context)}, {"via", fact.via}, {"mixed_origins", std::move(kinds)}, {"input_split", fact.input_split}};
          out.push_back(std::move(row));
        }
      }
  outs() << json::Value(std::move(out)) << "\n";
}
