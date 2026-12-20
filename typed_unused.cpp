// Unused variables and values, in LLVM 10 IR at -O0 *before* mem2reg, compiled
// with full debug information (-g), so that source variables are known.
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_unused.cpp -o build/typed-unused \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// A source variable is an alloca described by llvm.dbg.declare (not artificial).
// Its accesses are loads, stores, memset / memcpy (destination: a write, source:
// a read) through casts and constant-offset GEPs; any other use of its address
// (a call argument, a stored pointer, ...) makes it opaque, and it is skipped.
//
// Records (JSON array):
//   unused_variable   a local variable that is never read (reported at its
//                     declaration, its stores and the returns of its function)
//   unused_parameter  a parameter that is never read (at the function and the
//                     parameter's declaration)
//   unused_value      a store none of whose bytes is read on any path before
//                     being overwritten or the function returning; reported at
//                     the store and at the stores overwriting it
//   unused_global     a global variable (internal, or any when the module is
//                     the whole program) that is never read and whose address
//                     is never taken
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/CFG.h"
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

static std::string file_of(const DIScope *s) {
  SmallString<256> path;
  if (!sys::path::is_absolute(s->getFilename())) path = s->getDirectory();
  sys::path::append(path, s->getFilename());
  sys::path::remove_dots(path, true);
  return path.str().str();
}
static json::Array pos(const Instruction &i) {
  auto d = i.getDebugLoc();
  if (!d || !d.getLine() || d->getFilename().empty()) return {};
  return json::Array{file_of(d->getScope()), int64_t(d.getLine()), int64_t(d.getCol())};
}

struct Acc { const Instruction *at; uint64_t mask; bool write; };

int main(int argc, char **argv) {
  if (argc < 2) { errs() << "usage: typed-unused module.bc (-O0 -g, before mem2reg)\n"; return 2; }
  LLVMContext ctx; SMDiagnostic err;
  auto m = parseIRFile(argv[1], err, ctx);
  if (!m) { err.print(argv[0], errs()); return 1; }
  const DataLayout &dl = m->getDataLayout();
  bool closed = false;
  if (auto *mf = m->getFunction("main")) closed = !mf->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM");
  json::Array out;
  auto emit = [&](json::Array where, const char *kind, const std::string &var, json::Object extra) {
    if (where.empty()) return;
    extra["kind"] = kind; extra["where"] = std::move(where); extra["variable"] = var;
    out.push_back(std::move(extra));
  };

  // A local object nothing ever writes (only loads and debug records use it).
  std::map<const AllocaInst *, bool> nw;
  std::function<bool(const AllocaInst *)> never_written = [&](const AllocaInst *a) {
    auto it = nw.find(a);
    if (it != nw.end()) return it->second;
    bool ok = true;
    std::function<void(const Value *)> walk = [&](const Value *p) {
      for (auto *u : p->users()) {
        if (!ok) return;
        if (isa<DbgInfoIntrinsic>(u)) continue;
        if (auto *l = dyn_cast<LoadInst>(u)) { if (l->isVolatile()) ok = false; continue; }
        if (isa<BitCastInst>(u) || isa<GetElementPtrInst>(u)) { walk(u); continue; }
        if (auto *mt = dyn_cast<MemTransferInst>(u)) { if (mt->getRawSource() == p && mt->getRawDest() != p) continue; }
        if (auto *ii = dyn_cast<IntrinsicInst>(u))
          if (ii->getIntrinsicID() == Intrinsic::lifetime_start || ii->getIntrinsicID() == Intrinsic::lifetime_end) continue;
        ok = false;
      }
    };
    walk(a);
    return nw[a] = ok;
  };
  // A value that was never defined: read from a never-written local, or an internal function's parameter
  // whose every caller passes such a value.
  std::function<bool(const Value *, unsigned)> undefined = [&](const Value *v, unsigned d) -> bool {
    if (d > 3) return false;
    v = v->stripPointerCasts();
    if (auto *c = dyn_cast<CastInst>(v)) return undefined(c->getOperand(0), d + 1);
    if (isa<UndefValue>(v)) return true;
    if (auto *l = dyn_cast<LoadInst>(v)) {
      auto *a = dyn_cast<AllocaInst>(GetUnderlyingObject(l->getPointerOperand(), dl));
      return a && never_written(a);
    }
    if (auto *arg = dyn_cast<Argument>(v)) {
      auto *g = arg->getParent();
      if (!g->hasLocalLinkage() || g->hasAddressTaken() || g->use_empty()) return false;
      for (auto *u : g->users()) {
        auto *cb = dyn_cast<CallBase>(u);
        if (!cb || cb->getCalledOperand() != g || cb->arg_size() <= arg->getArgNo()) return false;
        if (!undefined(cb->getArgOperand(arg->getArgNo()), d + 1)) return false;
      }
      return true;
    }
    return false;
  };
  // The local object a load reads, also through a reference / pointer local bound once to it.
  auto source_object = [&](const LoadInst *l) -> const AllocaInst * {
    auto *o = GetUnderlyingObject(l->getPointerOperand(), dl);
    if (auto *pl = dyn_cast<LoadInst>(o)) if (auto *ra = dyn_cast<AllocaInst>(GetUnderlyingObject(pl->getPointerOperand(), dl))) {
      const Value *bound = nullptr; bool once = true;
      for (auto *u : ra->users()) {
        if (isa<LoadInst>(u) || isa<DbgInfoIntrinsic>(u)) continue;
        auto *st = dyn_cast<StoreInst>(u);
        if (!st || st->getPointerOperand() != ra || bound) { once = false; break; }
        bound = GetUnderlyingObject(st->getValueOperand(), dl);
      }
      return once && bound ? dyn_cast<AllocaInst>(bound) : nullptr;
    }
    return dyn_cast<AllocaInst>(o);
  };
  // Is object o read other than by load 'except' (directly, through casts / GEPs, or by being passed away)?
  std::function<bool(const Value *, const Value *)> read_elsewhere = [&](const Value *p, const Value *except) -> bool {
    for (auto *w : p->users()) {
      if (w == except || isa<DbgInfoIntrinsic>(w)) continue;
      if (isa<LoadInst>(w)) return true;
      if (auto *mt = dyn_cast<MemTransferInst>(w)) { if (mt->getRawSource() == p) return true; continue; }
      if (isa<BitCastInst>(w) || isa<GetElementPtrInst>(w)) { if (read_elsewhere(w, except)) return true; continue; }
      if (auto *st = dyn_cast<StoreInst>(w)) { if (st->getValueOperand() == p) return true; continue; }   // address kept: may be read
      if (isa<MemIntrinsic>(w)) continue;
      if (isa<CallBase>(w)) return true;
    }
    return false;
  };
  // Positive evidence that a value was defined: constants, results of calls and arithmetic on defined
  // values, globals, locals all of whose writes store defined values, and parameters whose visible
  // callers all pass defined values. Anything else (memory behind pointers, ...) is unknown.
  std::function<bool(const Value *, unsigned)> defined = [&](const Value *v, unsigned d) -> bool {
    if (d > 4) return false;
    if (isa<UndefValue>(v)) return false;
    if (isa<Constant>(v)) return true;
    if (auto *c = dyn_cast<CastInst>(v)) return defined(c->getOperand(0), d + 1);
    if (auto *b = dyn_cast<BinaryOperator>(v)) return defined(b->getOperand(0), d + 1) && defined(b->getOperand(1), d + 1);
    if (auto *c = dyn_cast<CmpInst>(v)) return defined(c->getOperand(0), d + 1) && defined(c->getOperand(1), d + 1);
    if (auto *c = dyn_cast<CallBase>(v)) {
      auto *g = c->getCalledFunction();
      if (!g || g->isDeclaration()) return true;            // a library result
      for (auto &bb : *g) if (auto *r = dyn_cast<ReturnInst>(bb.getTerminator()))
        if (!r->getReturnValue() || !defined(r->getReturnValue(), d + 1)) return false;
      return true;
    }
    if (auto *l = dyn_cast<LoadInst>(v)) {
      auto *o = GetUnderlyingObject(l->getPointerOperand(), dl);
      const Value *ref_cell = nullptr;
      // Through a reference / pointer local bound once to a local object: T &r = x; ... r
      if (auto *pl = dyn_cast<LoadInst>(o)) if (auto *ra = dyn_cast<AllocaInst>(GetUnderlyingObject(pl->getPointerOperand(), dl))) {
        const Value *bound = nullptr; bool once = true;
        for (auto *u : ra->users()) {
          if (isa<LoadInst>(u) || isa<DbgInfoIntrinsic>(u)) continue;
          auto *st = dyn_cast<StoreInst>(u);
          if (!st || st->getPointerOperand() != ra || bound) { once = false; break; }
          bound = GetUnderlyingObject(st->getValueOperand(), dl);
        }
        if (once && bound && isa<AllocaInst>(bound)) { o = bound; ref_cell = ra; }
      }
      if (isa<GlobalVariable>(o)) return true;
      auto *a = dyn_cast<AllocaInst>(o);
      if (!a || never_written(a)) return false;
      bool any = false, ok = true;
      std::function<void(const Value *)> walk = [&](const Value *p) {
        for (auto *u : p->users()) {
          if (!ok) return;
          if (isa<BitCastInst>(u) || isa<GetElementPtrInst>(u)) { walk(u); continue; }
          if (auto *s = dyn_cast<StoreInst>(u)) {
            if (ref_cell && s->getValueOperand() == p && s->getPointerOperand() == ref_cell) continue;   // binding the reference
            if (s->getPointerOperand() != p) { ok = false; return; }
            any = true; if (!defined(s->getValueOperand(), d + 1)) ok = false; continue;
          }
          if (isa<LoadInst>(u) || isa<DbgInfoIntrinsic>(u)) continue;
          if (auto *ms = dyn_cast<MemSetInst>(u)) { any = true; continue; }
          ok = false;                                     // copied into, passed away, ...: unknown
        }
      };
      walk(a);
      return any && ok;
    }
    if (auto *arg = dyn_cast<Argument>(v)) {
      auto *g = arg->getParent();
      if ((!g->hasLocalLinkage() && !closed) || g->hasAddressTaken() || g->use_empty()) return false;
      for (auto *u : g->users()) {
        auto *cb = dyn_cast<CallBase>(u);
        if (!cb || cb->getCalledOperand() != g || cb->arg_size() <= arg->getArgNo()) return false;
        if (!defined(cb->getArgOperand(arg->getArgNo()), d + 1)) return false;
      }
      return true;
    }
    return false;
  };

  for (auto &f : *m) {
    if (f.isDeclaration()) continue;
    // Source variables of f.
    std::vector<std::pair<const AllocaInst *, const DILocalVariable *>> vars;
    for (auto &b : f) for (auto &i : b) if (auto *d = dyn_cast<DbgDeclareInst>(&i)) {
      auto *a = dyn_cast_or_null<AllocaInst>(d->getAddress());
      auto *v = d->getVariable();
      if (!a || !v || v->isArtificial() || v->getName().empty() || a->isArrayAllocation()) continue;
      // Reads of a const-qualified local may be folded to its initializer (no load in the IR): not judged.
      bool is_const = false;
      for (const DIType *t = v->getType(); t; ) {
        auto *dt = dyn_cast<DIDerivedType>(t);
        if (!dt) break;
        if (dt->getTag() == dwarf::DW_TAG_const_type) { is_const = true; break; }
        if (dt->getTag() != dwarf::DW_TAG_typedef && dt->getTag() != dwarf::DW_TAG_volatile_type) break;
        t = dt->getBaseType();
      }
      if (is_const) continue;
      vars.push_back({a, v});
    }
    std::vector<const Instruction *> rets;
    for (auto &b : f) if (isa<ReturnInst>(b.getTerminator())) rets.push_back(b.getTerminator());
    for (auto &[a, var] : vars) {
      uint64_t size = dl.getTypeAllocSize(a->getAllocatedType());
      if (size == 0 || size > 64) continue;
      std::vector<Acc> acc; bool opaque = false;
      auto range = [&](int64_t lo, int64_t n) -> uint64_t {
        if (lo < 0 || n <= 0 || lo + n > int64_t(size)) { opaque = true; return 0; }
        return (n >= 64 ? ~uint64_t(0) : ((uint64_t(1) << n) - 1)) << lo;
      };
      std::function<void(const Value *, int64_t)> walk = [&](const Value *p, int64_t off) {
        for (auto *u : p->users()) {
          if (opaque) return;
          auto *ui = dyn_cast<Instruction>(u);
          if (!ui) { opaque = true; return; }
          if (isa<DbgInfoIntrinsic>(ui)) continue;
          if (isa<BitCastInst>(ui)) { walk(ui, off); continue; }
          if (auto *g = dyn_cast<GetElementPtrInst>(ui)) {
            APInt o(dl.getIndexTypeSizeInBits(g->getType()), 0);
            if (!g->accumulateConstantOffset(dl, o)) { opaque = true; return; }
            walk(g, off + o.getSExtValue()); continue;
          }
          if (auto *l = dyn_cast<LoadInst>(ui)) {
            if (l->isVolatile()) { opaque = true; return; }
            acc.push_back({l, range(off, dl.getTypeStoreSize(l->getType())), false}); continue;
          }
          if (auto *s = dyn_cast<StoreInst>(ui)) {
            if (s->isVolatile() || s->getValueOperand() == p) { opaque = true; return; }
            acc.push_back({s, range(off, dl.getTypeStoreSize(s->getValueOperand()->getType())), true}); continue;
          }
          if (auto *ii = dyn_cast<IntrinsicInst>(ui)) {
            auto id = ii->getIntrinsicID();
            if (id == Intrinsic::lifetime_start || id == Intrinsic::lifetime_end) continue;
            if (auto *mi = dyn_cast<MemIntrinsic>(ii)) {
              auto *len = dyn_cast<ConstantInt>(mi->getLength());
              if (!len || mi->isVolatile()) { opaque = true; return; }
              if (mi->getRawDest() == p) acc.push_back({mi, range(off, len->getSExtValue()), true});
              if (auto *mt = dyn_cast<MemTransferInst>(mi)) if (mt->getRawSource() == p) acc.push_back({mi, range(off, len->getSExtValue()), false});
              continue;
            }
          }
          opaque = true; return;
        }
      };
      walk(a, 0);
      if (opaque) continue;
      std::string name = var->getName().str();
      bool any_read = false;
      for (auto &x : acc) if (!x.write && x.mask) any_read = true;
      if (!any_read) {
        if (var->getArg()) {
          // A signature fixed by its caller's contract: main, functions whose address is taken (callbacks), virtual methods.
          auto *sp = f.getSubprogram();
          if (f.getName() == "main" || f.hasAddressTaken() || (sp && sp->getVirtuality())) continue;
          // A pointer / reference parameter may be kept for a uniform interface (an out-parameter left alone).
          const char *tier = a->getAllocatedType()->isPointerTy() ? "potential" : "must";
          if (sp) emit(json::Array{file_of(sp), int64_t(sp->getLine()), 0}, "unused_parameter", name, json::Object{{"function", f.getName().str()}, {"tier", tier}});
          emit(json::Array{file_of(var->getScope()), int64_t(var->getLine()), 0}, "unused_parameter", name, json::Object{{"function", f.getName().str()}, {"tier", tier}});
          for (auto *r : rets) emit(pos(*r), "unused_parameter", name, json::Object{{"at", "function_end"}, {"tier", tier}});
        } else {
          emit(json::Array{file_of(var->getScope()), int64_t(var->getLine()), 0}, "unused_variable", name, json::Object{{"at", "declaration"}});
          for (auto &x : acc) if (x.write) emit(pos(*x.at), "unused_variable", name, json::Object{{"at", "store"}});
          for (auto *r : rets) emit(pos(*r), "unused_variable", name, json::Object{{"at", "function_end"}});
        }
        continue;
      }
      // Liveness of the variable's bytes (backward, over the whole CFG).
      std::map<const Instruction *, const Acc *> at;
      for (auto &x : acc) at[x.at] = &x;    // one access per instruction (memcpy within one variable: opaque enough to skip)
      if (at.size() != acc.size()) continue;
      std::map<const BasicBlock *, uint64_t> live_in;
      auto transfer = [&](const BasicBlock *b, uint64_t live) {
        for (auto it = b->rbegin(); it != b->rend(); ++it) {
          auto f = at.find(&*it);
          if (f == at.end()) continue;
          if (f->second->write) live &= ~f->second->mask; else live |= f->second->mask;
        }
        return live;
      };
      bool changed = true;
      while (changed) {
        changed = false;
        for (auto &b : f) {
          uint64_t lo = 0;
          for (auto *s : successors(&b)) lo |= live_in[s];
          uint64_t li = transfer(&b, lo);
          if (li != live_in[&b]) { live_in[&b] = li; changed = true; }
        }
      }
      for (auto &x : acc) {
        if (!x.write || !x.mask) continue;
        // Live bytes right after the store.
        const BasicBlock *b = x.at->getParent();
        uint64_t live = 0;
        for (auto *s : successors(b)) live |= live_in[s];
        for (auto it = b->rbegin(); &*it != x.at; ++it) {
          auto f = at.find(&*it);
          if (f == at.end()) continue;
          if (f->second->write) live &= ~f->second->mask; else live |= f->second->mask;
        }
        if (live & x.mask) continue;
        // Only a defined value is an unused value (not a copy of never-written storage); without positive
        // evidence that it was defined, the finding is potential.
        const char *tier = "potential";
        if (auto *st = dyn_cast<StoreInst>(x.at)) {
          if (undefined(st->getValueOperand(), 0)) continue;
          // A copy of a variable whose value is read elsewhere: dropping the copy leaves no value unused.
          if (auto *l = dyn_cast<LoadInst>(st->getValueOperand()->stripPointerCasts()))
            if (auto *o = source_object(l)) {
              bool other = read_elsewhere(o, l);
              // a reference cell's loads are reads of the object through it
              if (!other && o != GetUnderlyingObject(l->getPointerOperand(), dl))
                if (auto *pl = dyn_cast<LoadInst>(GetUnderlyingObject(l->getPointerOperand(), dl)))
                  for (auto *u : pl->getPointerOperand()->users()) if (auto *ol = dyn_cast<LoadInst>(u)) if (ol != pl) other = true;
              if (other) continue;
            }
          if (defined(st->getValueOperand(), 0)) tier = "must";
        } else if (auto *mt = dyn_cast<MemTransferInst>(x.at)) {
          auto *src = dyn_cast<AllocaInst>(GetUnderlyingObject(mt->getRawSource(), dl));
          if (src && never_written(src)) continue;
        } else if (isa<MemSetInst>(x.at)) tier = "must";
        // The stores that overwrite it first, on some path.
        std::set<const Instruction *> killers;
        std::set<const BasicBlock *> seen;
        std::function<void(const BasicBlock *, BasicBlock::const_iterator)> fwd = [&](const BasicBlock *bb, BasicBlock::const_iterator it) {
          for (; it != bb->end(); ++it) {
            auto f = at.find(&*it);
            if (f != at.end() && (f->second->mask & x.mask)) { if (f->second->write) killers.insert(&*it); return; }
          }
          for (auto *s : successors(bb)) if (seen.insert(s).second) fwd(s, s->begin());
        };
        fwd(b, std::next(x.at->getIterator()));
        json::Array kl;
        for (auto *k : killers) kl.push_back(pos(*k));
        bool param_value = var->getArg() && isa<StoreInst>(x.at) && isa<Argument>(cast<StoreInst>(x.at)->getValueOperand());
        // An incoming parameter value is a copy: it is unused only if the callers do not use it either.
        if (param_value) {
          auto *arg = cast<Argument>(cast<StoreInst>(x.at)->getValueOperand());
          bool visible = (f.hasLocalLinkage() || closed) && !f.hasAddressTaken() && !f.use_empty();
          bool all_const = visible, used_by_caller = false, all_defined = visible;
          if (visible) for (auto *u : f.users()) {
            auto *cb = dyn_cast<CallBase>(u);
            if (!cb || cb->getCalledOperand() != &f || cb->arg_size() <= arg->getArgNo()) { all_const = false; visible = false; break; }
            const Value *v = cb->getArgOperand(arg->getArgNo());
            if (isa<Constant>(v) && !isa<UndefValue>(v)) continue;
            all_const = false;
            if (!defined(v, 0)) all_defined = false;
            if (auto *l = dyn_cast<LoadInst>(v->stripPointerCasts()))
              if (auto *ca = dyn_cast<AllocaInst>(GetUnderlyingObject(l->getPointerOperand(), dl))) {
                std::function<bool(const Value *)> other_read = [&](const Value *p) {
                  for (auto *w : p->users()) {
                    if (w == l) continue;
                    if (isa<LoadInst>(w)) return true;
                    if (auto *mt = dyn_cast<MemTransferInst>(w)) if (mt->getRawSource() == p) return true;
                    if (isa<BitCastInst>(w) || isa<GetElementPtrInst>(w)) { if (other_read(w)) return true; continue; }
                    if (isa<CallBase>(w) && !isa<DbgInfoIntrinsic>(w) && !isa<MemIntrinsic>(w)) return true;   // passed away: may be read
                  }
                  return false;
                };
                if (other_read(ca)) used_by_caller = true;
              }
          }
          if (used_by_caller) continue;
          tier = all_const || all_defined ? "must" : "potential";
        }
        emit(pos(*x.at), "unused_value", name, json::Object{{"overwritten_at", std::move(kl)}, {"incoming_parameter_value", param_value}, {"tier", tier}});
        for (auto *k : killers) emit(pos(*k), "unused_value", name, json::Object{{"overwrites", pos(*x.at)}, {"incoming_parameter_value", param_value}, {"tier", tier}});
      }
    }
  }

  // Globals never read.
  for (auto &g : m->globals()) {
    if (g.isDeclaration() || g.getName().startswith("llvm.")) continue;
    if (!g.hasLocalLinkage() && !closed) continue;
    SmallVector<DIGlobalVariableExpression *, 1> dis; g.getDebugInfo(dis);
    if (dis.empty()) continue;
    auto *dv = dis[0]->getVariable();
    if (!dv || dv->getName().empty() || g.isConstant()) continue;
    {
      bool is_const = false;
      for (const DIType *t = dv->getType(); t; ) {
        auto *dt = dyn_cast<DIDerivedType>(t);
        if (!dt) break;
        if (dt->getTag() == dwarf::DW_TAG_const_type) { is_const = true; break; }
        if (dt->getTag() != dwarf::DW_TAG_typedef && dt->getTag() != dwarf::DW_TAG_volatile_type) break;
        t = dt->getBaseType();
      }
      if (is_const) continue;                      // reads may be folded to the initializer
    }
    bool read = false, opaque = false;
    std::function<void(const Value *)> walk = [&](const Value *p) {
      for (auto *u : p->users()) {
        if (read || opaque) return;
        if (isa<LoadInst>(u)) { if (cast<LoadInst>(u)->isVolatile()) opaque = true; read = true; continue; }
        if (auto *s = dyn_cast<StoreInst>(u)) { if (s->getValueOperand() == p || s->isVolatile()) opaque = true; continue; }
        if (auto *ce = dyn_cast<ConstantExpr>(u)) {
          if (ce->getOpcode() == Instruction::BitCast || ce->getOpcode() == Instruction::GetElementPtr) { walk(ce); continue; }
          opaque = true; continue;
        }
        if (isa<BitCastInst>(u) || isa<GetElementPtrInst>(u)) { walk(u); continue; }
        opaque = true;
      }
    };
    walk(&g);
    if (read || opaque) continue;
    emit(json::Array{file_of(dv->getScope() ? dv->getScope() : dv->getFile()), int64_t(dv->getLine()), 0}, "unused_global", dv->getName().str(),
         json::Object{{"internal", g.hasLocalLinkage()}});
  }
  outs() << json::Value(std::move(out)) << "\n";
  return 0;
}
