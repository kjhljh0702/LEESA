// Source-to-sink chop of an LLVM 10 module (after mem2reg), as a dependence graph.
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 leesa_slice.cpp -o build/leesa-slice \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// Usage: leesa-slice module.bc --sink FILE:LINE [--source FILE:LINE] [--backward] [--instructions]
//          [--forward-kinds data,mem,param,ret] [--backward-kinds data,mem,param,ret,ctrl]   (defaults shown)
//
// Dependences, whole module, context-insensitive:
//   data    an instruction uses a value (SSA operand);
//   mem     a read depends on the writes that may overlap it (stores, memcpy/strcpy-style and input calls).
//           A location is an object (alloca, global, allocation call; followed through pointer parameters and
//           returned pointers), a constant byte offset from its start (unknown for variable indices) and a size;
//           a pointer of unknown origin may touch any escaped object at the same offset; within one function a
//           write counts only if it can reach the read. Calls write and read whole objects;
//   param   a formal parameter depends on the actual argument of each call (direct, and indirect calls to
//           address-taken functions of the same type);
//   ret     a call's result depends on the callee's returned values;
//   ctrl    an instruction depends on the branch / switch it is control dependent on (post-dominance); the
//           instructions of a function that depend on no branch in it depend on its call sites.
// The criterion is every instruction on the sink line (the sink call, its arithmetic). With --source, the result is
// the chop: the backward slice from the sink intersected with the forward slice from the source line's
// instructions (all dependence kinds both ways). Branches and comparisons directly controlling a node of the
// result are added as role "guard" (sanitizer candidates), with the comparison's operands.
// Output (stdout, JSON): statements (function, file, line, roles, called routines, opcodes), statement edges
// (typed), functions, and with --instructions the instruction-level graph.
#include "llvm/Analysis/CFG.h"
#include "llvm/Analysis/PostDominators.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/CFG.h"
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
#include <deque>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <vector>

using namespace llvm;

static std::string path_of(const DILocation *d) {
  SmallString<256> p;
  StringRef f = d->getFilename();
  if (!sys::path::is_absolute(f)) p = d->getDirectory();
  sys::path::append(p, f);
  sys::path::remove_dots(p, true);
  return p.str().str();
}
static const Function *direct_callee(const CallBase *c) {
  if (auto *f = c->getCalledFunction()) return f;
  return dyn_cast<Function>(c->getCalledOperand()->stripPointerCasts());
}

enum Kind { DATA, MEM, PARAM, RET, CTRL };
static const char *kind_name[] = {"data", "mem", "param", "ret", "ctrl"};

struct Graph {
  Module &m;
  const DataLayout &dl;
  // deps[x] = values x depends on, with the kind
  std::map<const Value *, std::vector<std::pair<const Value *, Kind>>> deps;
  std::map<const Value *, std::vector<std::pair<const Value *, Kind>>> users;
  void add(const Value *x, const Value *on, Kind k) {
    if (!x || !on || x == on) return;
    if (!isa<Instruction>(on) && !isa<Argument>(on)) return;
    deps[x].push_back({on, k}); users[on].push_back({x, k});
  }

  // ---- calls
  std::map<const Function *, std::vector<const CallBase *>> callers;
  std::vector<const Function *> address_taken;
  std::vector<const Function *> targets(const CallBase *c) {
    if (auto *f = direct_callee(c)) return {f};
    std::vector<const Function *> out;
    for (auto *f : address_taken) if (f->getFunctionType() == c->getFunctionType()) out.push_back(f);
    return out;
  }

  // ---- abstract memory objects
  const Value *UNKNOWN = reinterpret_cast<const Value *>(1);
  std::map<const Value *, std::set<const Value *>> argobj, retobj;   // pointer parameter / function -> objects
  std::set<const Value *> escaped;
  static bool alloc_call(const Value *v) {
    auto *c = dyn_cast<CallBase>(v);
    if (!c) return false;
    auto *f = direct_callee(c);
    if (!f) return false;
    static const std::set<std::string> a = {"malloc", "calloc", "realloc", "_Znwm", "_Znam", "_Znwj", "_Znaj", "strdup", "strndup",
                                            "wcsdup", "_strdup", "_wcsdup", "aligned_alloc", "valloc", "memalign"};
    return a.count(f->getName().str()) > 0;
  }
  std::set<const Value *> objects(const Value *p) {
    std::set<const Value *> out;
    if (!p->getType()->isPointerTy()) return out;
    SmallVector<const Value *, 4> under;
    GetUnderlyingObjects(p, under, dl, nullptr, 12);
    for (auto *u : under) {
      if (isa<AllocaInst>(u) || isa<GlobalVariable>(u) || alloc_call(u)) out.insert(u);
      else if (auto *a = dyn_cast<Argument>(u)) {
        auto it = argobj.find(a);
        if (it == argobj.end() || it->second.empty()) out.insert(UNKNOWN); else out.insert(it->second.begin(), it->second.end());
      } else if (auto *c = dyn_cast<CallBase>(u)) {
        bool any = false;
        for (auto *f : targets(c)) { auto it = retobj.find(f); if (it != retobj.end() && !it->second.empty()) { out.insert(it->second.begin(), it->second.end()); any = true; } }
        if (!any) out.insert(UNKNOWN);
      } else if (isa<ConstantPointerNull>(u) || isa<UndefValue>(u)) {
      } else out.insert(UNKNOWN);
    }
    return out;
  }
  void points_to() {
    // pointer parameters take the objects of the actual arguments; pointer results those of the returned values
    for (int iter = 0; iter < 8; ++iter) {
      bool ch = false;
      for (auto &f : m) {
        if (f.isDeclaration()) continue;
        for (auto &a : f.args()) if (a.getType()->isPointerTy()) {
          std::set<const Value *> s;
          for (auto *q : callers[&f]) if (a.getArgNo() < q->arg_size()) { auto o = objects(q->getArgOperand(a.getArgNo())); s.insert(o.begin(), o.end()); }
          if (f.hasAddressTaken() || callers[&f].empty()) s.insert(UNKNOWN);
          auto &cur = argobj[&a];
          size_t n = cur.size(); cur.insert(s.begin(), s.end()); ch |= cur.size() != n;
        }
        if (f.getReturnType()->isPointerTy()) {
          auto &cur = retobj[&f]; size_t n = cur.size();
          for (auto &b : f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) if (r->getReturnValue()) { auto o = objects(r->getReturnValue()); cur.insert(o.begin(), o.end()); }
          ch |= cur.size() != n;
        }
      }
      if (!ch) break;
    }
    // escaped: an object whose address is stored as a value, converted to an integer, or handed to an unknown routine
    for (auto &f : m) for (auto &b : f) for (auto &i : b) {
      if (auto *s = dyn_cast<StoreInst>(&i)) if (s->getValueOperand()->getType()->isPointerTy()) for (auto *o : objects(s->getValueOperand())) escaped.insert(o);
      if (auto *pi = dyn_cast<PtrToIntInst>(&i)) for (auto *o : objects(pi->getOperand(0))) escaped.insert(o);
      if (auto *c = dyn_cast<CallBase>(&i)) {
        auto *g = direct_callee(c);
        if (g && !g->isDeclaration()) continue;
        if (g && known_routine(g->getName())) continue;
        for (auto &a : c->args()) if (a->getType()->isPointerTy()) for (auto *o : objects(a)) escaped.insert(o);
      }
    }
  }
  static bool known_routine(StringRef n) {
    static const std::set<std::string> k = {
        "strcpy", "strncpy", "strcat", "strncat", "wcscpy", "wcsncpy", "wcscat", "wcsncat", "memcpy", "memmove", "memset", "strlen", "wcslen",
        "strcmp", "strncmp", "strchr", "strrchr", "strstr", "printf", "fprintf", "sprintf", "snprintf", "vsprintf", "vsnprintf", "puts", "fputs",
        "fgets", "fgetws", "fread", "fwrite", "read", "recv", "recvfrom", "scanf", "fscanf", "sscanf", "__isoc99_scanf", "__isoc99_fscanf",
        "__isoc99_sscanf", "atoi", "atol", "atoll", "strtol", "strtoul", "strtoll", "strtoull", "atof", "strtod", "system", "popen", "free",
        "fopen", "fclose", "getenv", "swprintf", "wprintf", "fwprintf", "putchar", "fputc", "fflush"};
    return k.count(n.str()) > 0;
  }
  // What a call writes (pointer arguments whose objects it writes) and where the written bytes come from.
  struct Effect { std::vector<unsigned> writes; std::vector<unsigned> from; bool from_all_after = false; unsigned after = 0; };
  static Optional<Effect> effect(const CallBase *c) {
    if (auto *mi = dyn_cast<MemIntrinsic>(c)) {
      Effect e; e.writes = {0};
      if (isa<MemTransferInst>(mi)) e.from = {1};
      return e;
    }
    auto *g = direct_callee(c);
    if (!g || !g->isDeclaration()) return None;
    StringRef n = g->getName();
    if (n.startswith("__isoc99_")) n = n.drop_front(9);
    if (n.endswith("_chk")) n = n.drop_back(4).ltrim('_');
    Effect e;
    if (n == "strcpy" || n == "strncpy" || n == "strcat" || n == "strncat" || n == "wcscpy" || n == "wcsncpy" || n == "wcscat" ||
        n == "wcsncat" || n == "memcpy" || n == "memmove" || n == "stpcpy") { e.writes = {0}; e.from = {1}; return e; }
    if (n == "memset" || n == "wmemset" || n == "bzero") { e.writes = {0}; return e; }
    if (n == "sprintf" || n == "vsprintf" || n == "swprintf" || n == "vswprintf") { e.writes = {0}; e.from_all_after = true; e.after = 1; return e; }
    if (n == "snprintf" || n == "vsnprintf") { e.writes = {0}; e.from_all_after = true; e.after = 2; return e; }
    if (n == "fgets" || n == "fgetws" || n == "gets" || n == "fread") { e.writes = {0}; return e; }
    if (n == "read" || n == "recv" || n == "recvfrom" || n == "pread") { e.writes = {1}; return e; }
    if (n == "scanf" || n == "wscanf") { for (unsigned k = 1; k < c->arg_size(); ++k) e.writes.push_back(k); return e; }
    if (n == "fscanf" || n == "fwscanf") { for (unsigned k = 2; k < c->arg_size(); ++k) e.writes.push_back(k); return e; }
    if (n == "sscanf" || n == "swscanf") { for (unsigned k = 2; k < c->arg_size(); ++k) e.writes.push_back(k); e.from = {0}; return e; }
    if (n == "realloc") { return e; }
    return None;
  }

  // ---- field-sensitive locations: an object, a byte offset from its start (ANY: not a constant) and a size
  static constexpr int64_t ANY = INT64_MIN;
  // ty/field: the declared struct field the access goes through (the last struct step of its GEP chain; field -1: the
  // whole struct), used to tell accesses through pointers of unknown origin apart
  struct Loc { const Value *obj; int64_t off; int64_t size; const StructType *ty = nullptr; int field = -1; };
  static std::pair<const StructType *, int> field_of(const Value *p) {
    const StructType *ty = nullptr; int field = -1;
    const Value *x = p->stripPointerCasts();
    // the pointer's own pointee type, for a whole-struct access through a struct pointer
    if (auto *pt = dyn_cast<PointerType>(p->getType())) if (auto *st = dyn_cast<StructType>(pt->getElementType())) { ty = st; field = -1; }
    if (auto *pt = dyn_cast<PointerType>(x->getType())) if (auto *st = dyn_cast<StructType>(pt->getElementType())) if (!ty) { ty = st; field = -1; }
    if (auto *g = dyn_cast<GEPOperator>(x)) {
      const StructType *last = nullptr; int lf = -1;
      gep_type_iterator it = gep_type_begin(g);
      for (unsigned k = 1; k < g->getNumOperands(); ++k, ++it)
        if (StructType *st = it.getStructTypeOrNull()) if (auto *ci = dyn_cast<ConstantInt>(g->getOperand(k))) { last = st; lf = int(ci->getZExtValue()); }
      if (last) { ty = last; field = lf; }
    }
    return {ty, field};
  }
  std::vector<Loc> locs(const Value *p, int64_t size) {
    std::vector<Loc> out;
    if (!p->getType()->isPointerTy()) return out;
    APInt o(dl.getIndexTypeSizeInBits(p->getType()), 0);
    const Value *b = p->stripAndAccumulateConstantOffsets(dl, o, true);
    int64_t off = o.getMinSignedBits() <= 63 ? o.getSExtValue() : ANY;
    // the remaining base: an object or a pointer of known objects at that offset; anything else (a variable GEP,
    // a PHI, a select) is followed to its underlying objects at an unknown offset
    bool direct = isa<AllocaInst>(b) || isa<GlobalVariable>(b) || isa<Argument>(b) || isa<CallBase>(b) || isa<LoadInst>(b);
    auto tf = field_of(p);
    for (auto *x : objects(direct ? b : p)) out.push_back(Loc{x, direct ? off : ANY, size, tf.first, tf.second});
    return out;
  }
  static bool overlap(const Loc &a, const Loc &b, bool typed) {
    // through a pointer of unknown origin: accesses to declared fields of different structs, or different fields of
    // one struct, are apart
    if (typed && a.ty && b.ty) {
      if (a.ty != b.ty) return false;
      if (a.field >= 0 && b.field >= 0 && a.field != b.field) return false;
      return true;
    }
    if (a.off == ANY || b.off == ANY || a.size <= 0 || b.size <= 0) return true;
    return a.off < b.off + b.size && b.off < a.off + a.size;
  }
  int64_t size_of(Type *t) { return t->isSized() ? int64_t(dl.getTypeStoreSize(t)) : -1; }

  // ---- control dependence
  std::map<const Function *, std::unique_ptr<DominatorTree>> dts;
  void control(const Function &cf) {
    Function &f = const_cast<Function &>(cf);
    PostDominatorTree pdt(f);
    std::set<const BasicBlock *> dependent;
    for (auto &a : f) {
      auto *t = a.getTerminator();
      if (!isa<BranchInst>(t) && !isa<SwitchInst>(t) && !isa<InvokeInst>(t)) continue;
      if (succ_size(&a) < 2) continue;
      auto *an = pdt.getNode(&a);
      const DomTreeNodeBase<BasicBlock> *stop = an ? an->getIDom() : nullptr;
      for (auto *b : successors(&a)) {
        for (auto *n = pdt.getNode(b); n && n != stop; n = n->getIDom()) {
          if (!n->getBlock()) break;
          dependent.insert(n->getBlock());
          for (auto &i : *n->getBlock()) add(&i, t, CTRL);
          if (n->getBlock() == &a) break;
        }
      }
    }
    // instructions that depend on no branch of the function depend on the function's call sites
    for (auto &b : f) if (!dependent.count(&b)) for (auto &i : b) for (auto *q : callers[&f]) add(&i, q, CTRL);
  }

  void build() {
    for (auto &f : m) {
      if (f.isDeclaration()) continue;
      for (auto *u : f.users()) {
        auto *c = dyn_cast<CallBase>(u);
        if (!c || c->getCalledOperand()->stripPointerCasts() != &f) { address_taken.push_back(&f); break; }
      }
    }
    for (auto &f : m) for (auto &b : f) for (auto &i : b) if (auto *c = dyn_cast<CallBase>(&i)) for (auto *g : targets(c)) if (!g->isDeclaration()) callers[g].push_back(c);
    points_to();
    // writers per object
    struct W { const Instruction *at; Loc loc; std::vector<const Value *> src; };
    std::map<const Value *, std::vector<W>> writers;   // object -> writes
    for (auto &f : m) for (auto &b : f) for (auto &i : b) {
      // SSA
      for (auto &op : i.operands()) if (!isa<BasicBlock>(op.get()) && !isa<Function>(op.get())) add(&i, op.get(), DATA);
      if (auto *s = dyn_cast<StoreInst>(&i)) {
        for (auto &l : locs(s->getPointerOperand(), size_of(s->getValueOperand()->getType()))) writers[l.obj].push_back(W{&i, l, {s->getValueOperand()}});
      } else if (auto *c = dyn_cast<CallBase>(&i)) {
        if (isa<DbgInfoIntrinsic>(c)) continue;
        if (auto e = effect(c)) {
          std::vector<const Value *> src;
          for (auto k : e->from) if (k < c->arg_size()) src.push_back(c->getArgOperand(k));
          if (e->from_all_after) for (unsigned k = e->after; k < c->arg_size(); ++k) src.push_back(c->getArgOperand(k));
          for (auto k : e->writes) if (k < c->arg_size()) for (auto &l : locs(c->getArgOperand(k), -1)) { Loc w = l; w.off = w.off == ANY ? ANY : w.off; w.size = -1; writers[l.obj].push_back(W{&i, w, src}); }
        }
        // interprocedural: parameters and returns
        for (auto *g : targets(c)) {
          if (g->isDeclaration()) continue;
          for (unsigned k = 0; k < c->arg_size() && k < g->arg_size(); ++k) add(g->getArg(k), c->getArgOperand(k), PARAM);
          for (auto &gb : *g) if (auto *r = dyn_cast<ReturnInst>(gb.getTerminator())) if (r->getReturnValue()) add(c, r->getReturnValue(), RET);
        }
      }
    }
    // the bytes a writer puts come from its sources (and their objects' contents)
    for (auto &kv : writers) for (auto &w : kv.second) for (auto *s : w.src) add(w.at, s, DATA);
    // readers depend on the writers of the objects they read
    auto reachable = [&](const Instruction *w, const Instruction *r) {
      if (w->getFunction() != r->getFunction()) return true;
      auto &dt = dts[w->getFunction()];
      if (!dt) dt.reset(new DominatorTree(const_cast<Function &>(*w->getFunction())));
      return isPotentiallyReachable(w, r, nullptr, dt.get(), nullptr);
    };
    auto read = [&](const Instruction *r, const Value *ptr, int64_t size) {
      std::vector<Loc> ls = locs(ptr, size);
      std::vector<Loc> all = ls;
      // a pointer of unknown origin may point at any escaped object (at the same offset)
      for (auto &l : ls) if (l.obj == UNKNOWN) for (auto *e : escaped) all.push_back(Loc{e, l.off, l.size});
      std::set<const Instruction *> seen;
      for (auto &l : all) {
        std::vector<const Value *> also{l.obj};
        if (l.obj != UNKNOWN && escaped.count(l.obj)) also.push_back(UNKNOWN);
        for (auto *oo : also) {
          auto it = writers.find(oo);
          if (it == writers.end()) continue;
          bool typed = oo == UNKNOWN || l.obj == UNKNOWN || ls.empty() || std::any_of(ls.begin(), ls.end(), [&](const Loc &q) { return q.obj == UNKNOWN; });
          for (auto &w : it->second) if (overlap(w.loc, l, typed || w.loc.obj == UNKNOWN) && !seen.count(w.at) && reachable(w.at, r)) { seen.insert(w.at); add(r, w.at, MEM); }
        }
      }
    };
    for (auto &f : m) for (auto &b : f) for (auto &i : b) {
      if (auto *l = dyn_cast<LoadInst>(&i)) read(l, l->getPointerOperand(), size_of(l->getType()));
      else if (auto *c = dyn_cast<CallBase>(&i)) {
        if (isa<DbgInfoIntrinsic>(c)) continue;
        if (auto *ii = dyn_cast<IntrinsicInst>(c)) if (ii->getIntrinsicID() == Intrinsic::lifetime_start || ii->getIntrinsicID() == Intrinsic::lifetime_end) continue;
        auto *g = direct_callee(c);
        if (g && !g->isDeclaration()) continue;               // a defined callee reads through its own loads
        for (auto &a : c->args()) if (a->getType()->isPointerTy()) read(c, a.get(), -1);
      }
    }
    for (auto &f : m) if (!f.isDeclaration()) control(f);
  }
};

struct Pos { std::string file; unsigned line = 0; };
static bool at_line(const Instruction &i, const Pos &p) {
  auto &d = i.getDebugLoc();
  if (!d || d.getLine() != p.line) return false;
  std::string f = path_of(d.get());
  if (f == p.file) return true;
  return sys::path::filename(f) == sys::path::filename(p.file) && p.file.find('/') == std::string::npos;
}
static Optional<Pos> parse_pos(const std::string &s) {
  auto k = s.rfind(':');
  if (k == std::string::npos) return None;
  Pos p; p.file = s.substr(0, k); p.line = unsigned(std::stoul(s.substr(k + 1)));
  SmallString<256> q(p.file); sys::path::remove_dots(q, true); p.file = q.str().str();
  return p;
}

int main(int argc, char **argv) {
  if (argc < 4) { errs() << "usage: leesa-slice module.bc --sink FILE:LINE [--source FILE:LINE] [--backward] [--instructions]\n"; return 2; }
  Optional<Pos> sink, source; bool backward = false, instructions = false;
  // dependence kinds followed in each direction (bit per Kind); default: the forward closure from the source follows
  // values (data, mem, param, ret) but not implicit flows (ctrl); the backward closure from the sink follows all
  unsigned fwd = (1u << DATA) | (1u << MEM) | (1u << PARAM) | (1u << RET), bwd = 0x1f;
  auto kinds = [](const std::string &l) { unsigned m = 0; for (unsigned k = 0; k < 5; ++k) if (l.find(kind_name[k]) != std::string::npos) m |= 1u << k; return m; };
  for (int k = 2; k < argc; ++k) {
    std::string a = argv[k];
    if (a == "--sink" && k + 1 < argc) sink = parse_pos(argv[++k]);
    else if (a == "--source" && k + 1 < argc) source = parse_pos(argv[++k]);
    else if (a == "--backward") backward = true;
    else if (a == "--instructions") instructions = true;
    else if (a == "--forward-kinds" && k + 1 < argc) fwd = kinds(argv[++k]);
    else if (a == "--backward-kinds" && k + 1 < argc) bwd = kinds(argv[++k]);
  }
  if (!sink) { errs() << "no sink\n"; return 2; }
  LLVMContext ctx; SMDiagnostic err;
  auto mod = parseIRFile(argv[1], err, ctx);
  if (!mod) { err.print(argv[0], errs()); return 2; }
  Graph G{*mod, mod->getDataLayout()};
  G.build();
  std::vector<const Instruction *> sinks, sources;
  for (auto &f : *mod) for (auto &b : f) for (auto &i : b) {
    if (isa<DbgInfoIntrinsic>(&i)) continue;
    if (at_line(i, *sink)) sinks.push_back(&i);
    if (source && at_line(i, *source)) sources.push_back(&i);
  }
  json::Object out;
  { json::Array f, b; for (unsigned k = 0; k < 5; ++k) { if ((fwd >> k) & 1u) f.push_back(kind_name[k]); if ((bwd >> k) & 1u) b.push_back(kind_name[k]); }
    out["forward_kinds"] = std::move(f); out["backward_kinds"] = std::move(b); }
  out["sink_instructions"] = int64_t(sinks.size());
  out["source_instructions"] = int64_t(sources.size());
  if (sinks.empty() || (source && sources.empty() && !backward)) {
    out["status"] = sinks.empty() ? "no_sink_instruction" : "no_source_instruction";
    outs() << json::Value(std::move(out)) << "\n";
    return 0;
  }
  const size_t LIMIT = 400000;
  auto closure = [&](const std::vector<const Instruction *> &start, bool back, bool &cut) {
    std::set<const Value *> seen; std::deque<const Value *> w;
    for (auto *s : start) if (seen.insert(s).second) w.push_back(s);
    while (!w.empty()) {
      auto *x = w.front(); w.pop_front();
      auto &adj = back ? G.deps[x] : G.users[x];
      unsigned mask = back ? bwd : fwd;
      for (auto &e : adj) if ((mask >> e.second) & 1u) if (seen.insert(e.first).second) {
        if (seen.size() > LIMIT) { cut = true; return seen; }
        w.push_back(e.first);
      }
    }
    return seen;
  };
  bool cut = false;
  std::set<const Value *> B = closure(sinks, true, cut), keep;
  if (source && !backward) {
    std::set<const Value *> F = closure(sources, false, cut);
    for (auto *x : B) if (F.count(x)) keep.insert(x);
    out["mode"] = "chop";
    out["backward_size"] = int64_t(B.size()); out["forward_size"] = int64_t(F.size());
    bool reached = false; for (auto *s : sources) reached |= keep.count(s) > 0;
    out["status"] = reached ? "chop" : "source_not_in_backward_slice";
  } else { keep = B; out["mode"] = "backward"; out["status"] = "backward"; }
  out["truncated"] = cut;
  for (auto *s : sinks) keep.insert(s);
  // guards: branches and comparisons that directly control a kept node
  std::set<const Value *> guards;
  for (auto *x : std::set<const Value *>(keep)) for (auto &e : G.deps[x]) if (e.second == CTRL && isa<Instruction>(e.first) && cast<Instruction>(e.first)->isTerminator()) {
    auto *t = cast<Instruction>(e.first);
    guards.insert(t);
    if (auto *br = dyn_cast<BranchInst>(t)) if (br->isConditional()) if (auto *c = dyn_cast<Instruction>(br->getCondition())) {
      guards.insert(c);
      for (auto &op : c->operands()) if (auto *oi = dyn_cast<Instruction>(op.get())) guards.insert(oi);
    }
    if (auto *sw = dyn_cast<SwitchInst>(t)) if (auto *c = dyn_cast<Instruction>(sw->getCondition())) guards.insert(c);
  }
  std::set<const Value *> all(keep); all.insert(guards.begin(), guards.end());
  // statements
  struct Stmt { std::string fn, file; unsigned line; std::set<std::string> roles, apis, ops; };
  std::map<std::tuple<std::string, std::string, unsigned>, unsigned> sid; std::vector<Stmt> stmts;
  std::map<const Value *, int> of;
  auto stmt_of = [&](const Value *v) -> int {
    const Instruction *i = dyn_cast<Instruction>(v);
    std::string fn, file; unsigned line = 0;
    if (i) {
      fn = i->getFunction()->getName().str();
      if (auto &d = i->getDebugLoc()) { file = path_of(d.get()); line = d.getLine(); }
    } else if (auto *a = dyn_cast<Argument>(v)) {
      fn = a->getParent()->getName().str();
      if (auto *sp = a->getParent()->getSubprogram()) { SmallString<256> p; StringRef ff = sp->getFilename(); if (!sys::path::is_absolute(ff)) p = sp->getDirectory(); sys::path::append(p, ff); sys::path::remove_dots(p, true); file = p.str().str(); line = sp->getLine(); }
    }
    if (line == 0) return -1;
    auto key = std::make_tuple(fn, file, line);
    auto it = sid.find(key);
    if (it != sid.end()) return int(it->second);
    sid[key] = unsigned(stmts.size()); stmts.push_back(Stmt{fn, file, line, {}, {}, {}});
    return int(stmts.size() - 1);
  };
  std::set<const Value *> srcset(sources.begin(), sources.end()), snkset(sinks.begin(), sinks.end());
  for (auto *v : all) {
    int s = stmt_of(v); of[v] = s;
    if (s < 0) continue;
    auto &st = stmts[s];
    if (auto *i = dyn_cast<Instruction>(v)) {
      st.ops.insert(i->getOpcodeName());
      if (auto *c = dyn_cast<CallBase>(i)) { if (auto *g = direct_callee(c)) { if (!isa<DbgInfoIntrinsic>(c)) st.apis.insert(g->getName().str()); } else st.apis.insert("(indirect)"); st.roles.insert("call"); }
      if (isa<StoreInst>(i)) st.roles.insert("store");
      if (isa<LoadInst>(i)) st.roles.insert("load");
      if (isa<ReturnInst>(i)) st.roles.insert("return");
      if (isa<BinaryOperator>(i)) st.roles.insert("arith");
    } else st.roles.insert("param");
    if (srcset.count(v)) st.roles.insert("source");
    if (snkset.count(v)) st.roles.insert("sink");
    if (guards.count(v) && !keep.count(v)) st.roles.insert("guard");
    if (auto *i = dyn_cast<Instruction>(v)) if ((i->isTerminator() && (isa<BranchInst>(i) || isa<SwitchInst>(i)) && succ_size(i->getParent()) > 1) || isa<ICmpInst>(i)) {
      if (guards.count(v)) st.roles.insert("guard");
      st.roles.insert("branch");
    }
  }
  std::set<std::tuple<int, int, int>> sedges;
  json::Array iedges, inodes;
  std::map<const Value *, int> iid;
  if (instructions) { int n = 0; for (auto *v : all) iid[v] = n++; }
  for (auto *v : all) for (auto &e : G.deps[v]) {
    if (!all.count(e.first)) continue;
    int a = of[e.first], b = of[v];
    if (a >= 0 && b >= 0 && a != b) sedges.insert(std::make_tuple(a, b, int(e.second)));
    if (instructions) iedges.push_back(json::Object{{"from", iid[e.first]}, {"to", iid[v]}, {"kind", kind_name[e.second]}});
  }
  json::Array js;
  for (size_t k = 0; k < stmts.size(); ++k) {
    auto &s = stmts[k];
    json::Array roles, apis, ops;
    for (auto &x : s.roles) roles.push_back(x);
    for (auto &x : s.apis) apis.push_back(x);
    for (auto &x : s.ops) ops.push_back(x);
    js.push_back(json::Object{{"id", int64_t(k)}, {"function", s.fn}, {"file", s.file}, {"line", int64_t(s.line)}, {"roles", std::move(roles)}, {"calls", std::move(apis)}, {"ops", std::move(ops)}});
  }
  json::Array je;
  for (auto &e : sedges) je.push_back(json::Object{{"from", std::get<0>(e)}, {"to", std::get<1>(e)}, {"kind", kind_name[std::get<2>(e)]}});
  std::set<std::string> fns; for (auto &s : stmts) fns.insert(s.fn);
  json::Array jf; for (auto &f : fns) jf.push_back(f);
  out["statements"] = std::move(js); out["edges"] = std::move(je); out["functions"] = std::move(jf);
  out["instruction_count"] = int64_t(all.size()); out["guard_instructions"] = int64_t(guards.size());
  if (instructions) {
    for (auto *v : all) {
      std::string s; raw_string_ostream os(s); v->print(os); os.flush();
      inodes.push_back(json::Object{{"id", iid[v]}, {"statement", of[v]}, {"ir", s.substr(0, 200)}});
    }
    out["instructions"] = std::move(inodes); out["instruction_edges"] = std::move(iedges);
  }
  outs() << json::Value(std::move(out)) << "\n";
  return 0;
}
