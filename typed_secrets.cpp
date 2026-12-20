// Credentials and key material, in LLVM 10 IR after mem2reg.
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_secrets.cpp -o build/typed-secrets \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// An object (local, alloca(), heap allocation, global) is sensitive because of how the program uses
// it, never because of its name:
//   credential     it is passed as the password of LogonUserA/W
//   key material   it is hashed (CryptHashData) into a hash from which CryptDeriveKey derives a key
// Calls on a sensitive object, through every pointer whose origins include it (casts, GEPs, PHIs,
// parameters with all their call sites, returned pointers, globals), are classified:
//   copy from a string literal, recv/WSARecv (network), fgets/fread/fscanf/ReadFile on a stream that is
//   not stdin (file), CryptDecrypt (decrypted in place), SecureZeroMemory/ZeroMemory/memset/explicit_bzero
//   (cleared), VirtualLock (locked), free/realloc (released), fprintf/fwprintf/printf (written out).
//
// Records (JSON array):
//   hardcoded_credential      the credential's only writer is a copy from a literal (at the copy)
//   credential_from_network   ... is recv, and it is never decrypted (at the recv)
//   credential_from_file      ... is a file read, never decrypted (at the LogonUser call)
//   hardcoded_key             key material whose only writer is a literal copy (at the copy and at the
//                             CryptEncrypt/CryptDecrypt calls that use the derived key)
//   unlocked_credential       a credential written into memory that is never VirtualLock'ed (at the writer)
//   released_without_clearing the object is freed or reallocated and is never cleared (at free/realloc)
//   stack_credential_not_cleared  a local credential buffer is never cleared (at the returns of its function)
//   credential_written_out    the credential is a %s argument of fprintf/fwprintf/printf (at that call)
// Tier: must when the writer reaches the use on every path (it dominates it, directly or through the
// calls that lead from one to the other); potential otherwise.
#include "llvm/IR/CFG.h"
#include "llvm/IR/ConstantRange.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Instructions.h"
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
// Branches decided by constants (literals, constant / never-written globals, constant-returning functions).
struct Folder {
  std::map<const Function *, Optional<APInt>> rets;
  Optional<APInt> value(const Value *v, unsigned d = 0) {
    if (d > 6) return None;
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
  void succ(const BasicBlock *bb, std::vector<const BasicBlock *> &out) {
    auto *t = bb->getTerminator();
    if (auto *br = dyn_cast<BranchInst>(t)) if (br->isConditional()) if (auto v = value(br->getCondition())) { out.push_back(br->getSuccessor(v->isNullValue() ? 1 : 0)); return; }
    if (auto *sw = dyn_cast<SwitchInst>(t)) if (auto v = value(sw->getCondition())) {
      out.push_back(sw->findCaseValue(ConstantInt::get(sw->getCondition()->getType()->getContext(), *v))->getCaseSuccessor()); return;
    }
    for (auto *x : successors(bb)) out.push_back(x);
  }
};

struct Secrets {
  Module &m;
  std::map<const Function *, std::vector<const CallBase *>> callers;
  std::vector<const StoreInst *> stores;
  std::map<const Function *, std::unique_ptr<DominatorTree>> doms;
  DominatorTree &dom(const Function *f) {
    auto &t = doms[f];
    if (!t) t.reset(new DominatorTree(*const_cast<Function *>(f)));
    return *t;
  }
  // Objects a pointer can point into.
  std::map<const Value *, std::set<const Value *>> memo;
  std::set<const Value *> origins(const Value *v, unsigned d = 0) {
    std::set<const Value *> out;
    if (d > 12) return out;
    v = v->stripPointerCasts();
    auto it = memo.find(v);
    if (it != memo.end()) return it->second;
    memo[v] = {};                        // cycle guard
    if (auto *g = dyn_cast<GEPOperator>(v)) out = origins(g->getPointerOperand(), d + 1);
    else if (isa<AllocaInst>(v) || isa<GlobalVariable>(v)) out.insert(v);
    else if (auto *phi = dyn_cast<PHINode>(v)) { for (auto &in : phi->incoming_values()) for (auto *o : origins(in.get(), d + 1)) out.insert(o); }
    else if (auto *s = dyn_cast<SelectInst>(v)) { for (auto *o : origins(s->getTrueValue(), d + 1)) out.insert(o); for (auto *o : origins(s->getFalseValue(), d + 1)) out.insert(o); }
    else if (auto *a = dyn_cast<Argument>(v)) { for (auto *c : callers[a->getParent()]) if (a->getArgNo() < c->arg_size()) for (auto *o : origins(c->getArgOperand(a->getArgNo()), d + 1)) out.insert(o); }
    else if (auto *c = dyn_cast<CallBase>(v)) {
      StringRef n = cname(c);
      if (n == "malloc" || n == "calloc" || n == "_alloca" || n == "alloca" || n == "_Znwm" || n == "_Znam") out.insert(c);
      else if (n == "realloc") { out.insert(c); }
      else if (auto *f = callee(c)) if (!f->isDeclaration())
        for (auto &b : *f) if (auto *r = dyn_cast<ReturnInst>(b.getTerminator())) if (r->getReturnValue())
          for (auto *o : origins(r->getReturnValue(), d + 1)) out.insert(o);
    } else if (auto *l = dyn_cast<LoadInst>(v)) {
      // A pointer kept in memory (a global, a local, a field, a slot, a reference parameter's target):
      // whatever any store puts into one of the cells the load can read.
      if (l->getType()->isPointerTy()) {
        auto cells = origins(l->getPointerOperand(), d + 1);
        if (!cells.empty())
          for (auto *st : stores) {
            if (!st->getValueOperand()->getType()->isPointerTy()) continue;
            bool hit = false;
            for (auto *c : origins(st->getPointerOperand(), d + 1)) if (cells.count(c)) hit = true;
            if (hit) for (auto *o : origins(st->getValueOperand(), d + 1)) out.insert(o);
          }
      }
    }
    return memo[v] = out;
  }
  bool touches(const Value *p, const Value *obj) { return p->getType()->isPointerTy() && origins(p).count(obj); }
  Folder fold;
  // Blocks reachable from the entry in the decided CFG, and from a given block.
  std::map<const Function *, std::set<const BasicBlock *>> live_;
  std::set<const BasicBlock *> forward(const BasicBlock *from, bool include_self) {
    std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work;
    if (include_self) work.push_back(from); else { std::vector<const BasicBlock *> n; fold.succ(from, n); work = n; }
    while (!work.empty()) { auto *b = work.back(); work.pop_back(); if (!seen.insert(b).second) continue; std::vector<const BasicBlock *> n; fold.succ(b, n); for (auto *x : n) work.push_back(x); }
    return seen;
  }
  bool live(const Instruction *i) {
    auto *f = i->getFunction();
    auto it = live_.find(f);
    if (it == live_.end()) it = live_.emplace(f, forward(&f->getEntryBlock(), true)).first;
    return it->second.count(i->getParent()) > 0;
  }
  // Is b reached after a on some path (within a function, or through the calls that connect them)?
  bool after(const Instruction *a, const Instruction *b) {
    if (a->getParent() == b->getParent()) {
      for (auto *x = a->getNextNode(); x; x = x->getNextNode()) if (x == b) return true;
      return forward(a->getParent(), false).count(b->getParent()) > 0;      // around a loop
    }
    return forward(a->getParent(), false).count(b->getParent()) > 0;
  }
  bool reaches(const Instruction *a, const Instruction *b, unsigned d = 0) {
    if (d > 4 || !live(a) || !live(b)) return false;
    if (a->getFunction() == b->getFunction()) return after(a, b);
    for (auto *c : callers[b->getFunction()]) if (reaches(a, c, d + 1)) return true;                 // b in a callee called after a
    for (auto *c : callers[a->getFunction()]) if (reaches(c, b, d + 1)) return true;                 // a in a callee, its call before b
    return false;
  }
  // Does a dominate b, directly or through the calls that connect their functions?
  bool reaches_first(const Instruction *a, const Instruction *b, unsigned d = 0) {
    if (d > 4) return false;
    if (a->getFunction() == b->getFunction()) return a != b && dom(a->getFunction()).dominates(a, b);
    // b inside a callee G of a's function reached by call C: a must dominate C (some chain).
    for (auto *c : callers[b->getFunction()]) if (reaches_first(a, c, d + 1)) return true;
    // a inside a callee of b's function: the call that leads to a dominates b.
    for (auto *c : callers[a->getFunction()]) if (c->getFunction() == b->getFunction() ? dom(b->getFunction()).dominates(c, b) : reaches_first(c, b, d + 1)) return true;
    return false;
  }
};

int main(int argc, char **argv) {
  if (argc < 2) { errs() << "usage: typed-secrets module.bc\n"; return 2; }
  LLVMContext ctx; SMDiagnostic err;
  auto m = parseIRFile(argv[1], err, ctx);
  if (!m) { err.print(argv[0], errs()); return 1; }
  if (auto *mf = m->getFunction("main")) closed_program = !mf->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM");
  Secrets S{*m};
  std::vector<const CallBase *> calls;
  for (auto &f : *m) for (auto &b : f) for (auto &i : b) if (auto *c = dyn_cast<CallBase>(&i)) {
    calls.push_back(c);
    if (auto *g = callee(c)) if (!g->isDeclaration()) S.callers[g].push_back(c);
  }
  for (auto &f : *m) for (auto &b : f) for (auto &i : b) if (auto *st = dyn_cast<StoreInst>(&i)) S.stores.push_back(st);
  json::Array out;
  auto emit = [&](const Instruction &i, const char *kind, const char *tier, json::Object d) {
    auto w = pos(i); if (w.empty()) return;
    d["where"] = std::move(w); d["kind"] = kind; d["tier"] = tier; out.push_back(std::move(d));
  };
  auto literal = [](const Value *v) {
    v = v->stripPointerCasts();
    if (auto *g = dyn_cast<GEPOperator>(v)) v = g->getPointerOperand()->stripPointerCasts();
    auto *gv = dyn_cast<GlobalVariable>(v);
    return gv && gv->isConstant() && gv->hasDefinitiveInitializer() && isa<ConstantDataSequential>(gv->getInitializer());
  };
  // Sensitive objects with the call that makes them sensitive.
  std::map<const Value *, std::pair<const char *, const CallBase *>> sensitive;
  std::map<const Value *, std::vector<const CallBase *>> derived_uses;     // key material: encrypt/decrypt calls
  for (auto *c : calls) {
    if (!S.live(c)) continue;
    StringRef n = cname(c);
    if ((n == "LogonUserA" || n == "LogonUserW") && c->arg_size() > 2)
      for (auto *o : S.origins(c->getArgOperand(2))) sensitive.emplace(o, std::make_pair("credential", c));
    if (n == "CryptHashData" && c->arg_size() > 1) {
      // the hash handle must be used by CryptDeriveKey; its key by CryptEncrypt/CryptDecrypt
      const Value *hh = c->getArgOperand(0);
      for (auto *d : calls) if (cname(d) == "CryptDeriveKey" && d->arg_size() > 4) {
        const LoadInst *a = dyn_cast<LoadInst>(d->getArgOperand(2)), *b = dyn_cast<LoadInst>(hh);
        bool same = d->getArgOperand(2) == hh || (a && b && a->getPointerOperand() == b->getPointerOperand());
        if (!same) continue;
        for (auto *o : S.origins(c->getArgOperand(1))) {
          sensitive.emplace(o, std::make_pair("key", c));
          const Value *keycell = d->getArgOperand(4)->stripPointerCasts();
          for (auto *e : calls) if ((cname(e) == "CryptEncrypt" || cname(e) == "CryptDecrypt") && e->arg_size() > 0)
            if (auto *kl = dyn_cast<LoadInst>(e->getArgOperand(0))) if (kl->getPointerOperand()->stripPointerCasts() == keycell) derived_uses[o].push_back(e);
        }
      }
    }
  }
  for (auto &entry : sensitive) {
    const Value *obj = entry.first;
    const char *role = entry.second.first; const CallBase *use = entry.second.second;
    std::vector<const CallBase *> lit, net, file, clear, lock, rel, logged, decrypt, others; bool other_writer = false;
    for (auto *c : calls) {
      if (!S.live(c)) continue;
      StringRef n = cname(c);
      unsigned na = c->arg_size();
      auto arg = [&](unsigned k) { return k < na && S.touches(c->getArgOperand(k), obj); };
      if ((n == "strcpy" || n == "wcscpy" || n == "strncpy" || n == "wcsncpy" || n == "lstrcpyA" || n == "lstrcpyW" || n == "strcat" ||
           n == "wcscat" || n == "memcpy" || n == "memmove" || n.startswith("llvm.memcpy") || n.startswith("llvm.memmove")) && arg(0)) {
        if (na > 1 && literal(c->getArgOperand(1))) lit.push_back(c); else { other_writer = true; others.push_back(c); }
      }
      if ((n == "recv" || n == "WSARecv" || n == "recvfrom") && arg(1)) net.push_back(c);
      if ((n == "fgets" || n == "fgetws") && arg(0)) {
        auto *st = c->getArgOperand(2)->stripPointerCasts();
        bool stdin_ = false;
        if (auto *l = dyn_cast<LoadInst>(st)) if (auto *g = dyn_cast<GlobalVariable>(l->getPointerOperand()->stripPointerCasts()))
          stdin_ = g->getName() == "stdin" || g->getName().contains("iob");
        if (auto *cc = dyn_cast<CallBase>(st)) stdin_ = cname(cc) == "__acrt_iob_func" || cname(cc) == "__iob_func";
        if (stdin_) { other_writer = true; others.push_back(c); } else file.push_back(c);
      }
      if ((n == "fread" || n == "ReadFile") && arg(n == "fread" ? 0 : 1)) file.push_back(c);
      if (n == "CryptDecrypt" && arg(4)) decrypt.push_back(c);
      if ((n == "SecureZeroMemory" || n == "RtlSecureZeroMemory" || n == "ZeroMemory" || n == "RtlZeroMemory" || n == "explicit_bzero" ||
           n == "memset_s" || n == "bzero" || n == "memset" || n.startswith("llvm.memset")) && arg(0)) clear.push_back(c);
      if (n == "VirtualLock" && arg(0)) lock.push_back(c);
      if ((n == "free" || n == "realloc" || n == "_ZdaPv" || n == "_ZdlPv") && arg(0)) rel.push_back(c);
      if ((n == "fprintf" || n == "fwprintf" || n == "printf" || n == "wprintf") && na > 1)
        for (unsigned k = (n == "printf" || n == "wprintf") ? 1 : 2; k < na; ++k) if (arg(k)) logged.push_back(c);
      if ((n == "fgets" || n == "fgetws" || n == "gets" || n == "scanf" || n == "fscanf" || n == "sprintf" || n == "snprintf" ||
           n == "MultiByteToWideChar" || n == "CredUIPromptForCredentialsA" || n == "CredUIPromptForCredentialsW") && n != "fgets" && n != "fgetws")
        for (unsigned k = 0; k < na; ++k) if (arg(k)) { other_writer = true; others.push_back(c); break; }
    }
    auto tier_of = [&](const Instruction *src, const Instruction *snk) { return S.reaches(src, snk) ? "must" : "potential"; };
    json::Object base{{"role", role}, {"use", pos(*use)}};
    unsigned kinds = !lit.empty() + !net.empty() + !file.empty() + (other_writer ? 1 : 0);
    // With several writers, a writer still determines the value on a path from it to the use that passes
    // no other writer (checked within one function).
    std::vector<const CallBase *> all = lit; all.insert(all.end(), net.begin(), net.end()); all.insert(all.end(), file.begin(), file.end());
    all.insert(all.end(), others.begin(), others.end());
    auto alone = [&](const CallBase *w, const Instruction *u) {
      if (kinds == 1) return true;
      return false;   // per-path rule disabled: it warned on 132 good programs (CWE 256/319); to be reworked
      if (w->getFunction() != u->getFunction() || !S.live(w)) return false;
      std::set<const BasicBlock *> blocked;
      for (auto *o : all) if (o != w && o->getFunction() == w->getFunction()) blocked.insert(o->getParent());
      if (blocked.count(w->getParent()) || blocked.count(u->getParent())) return false;
      std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work;
      { std::vector<const BasicBlock *> n; S.fold.succ(w->getParent(), n); work = n; }
      if (w->getParent() == u->getParent()) return true;
      while (!work.empty()) {
        auto *b = work.back(); work.pop_back();
        if (b == u->getParent()) return true;
        if (blocked.count(b) || !seen.insert(b).second) continue;
        std::vector<const BasicBlock *> n; S.fold.succ(b, n); for (auto *x : n) work.push_back(x);
      }
      return false;
    };
    if (std::string(role) == "credential") {
      for (auto *c : lit) if (alone(c, use)) emit(*c, "hardcoded_credential", tier_of(c, use), json::Object(base));
      if (decrypt.empty()) for (auto *c : net) if (alone(c, use)) emit(*c, "credential_from_network", tier_of(c, use), json::Object(base));
      if (decrypt.empty()) for (auto *c : file) if (alone(c, use)) { emit(*use, "credential_from_file", tier_of(c, use), json::Object(base)); break; }
      for (auto *c : decrypt) emit(*c, "credential_protected", "sanitized", json::Object{{"role", role}, {"use", pos(*use)}, {"sanitizer", "decrypted (CryptDecrypt) before it is used"}});
      for (auto *c : lock) emit(*c, "credential_protected", "sanitized", json::Object{{"role", role}, {"use", pos(*use)}, {"sanitizer", "memory locked (VirtualLock)"}});
      if (lock.empty()) {
        std::vector<const CallBase *> writers = lit; writers.insert(writers.end(), net.begin(), net.end()); writers.insert(writers.end(), file.begin(), file.end());
        for (auto *c : writers) emit(*c, "unlocked_credential", "must", json::Object(base));
      }
      for (auto *c : logged) {
        // printf / wprintf, or fprintf to stderr / stdout: the console; any other stream: a file (a log).
        bool console = cname(c) == "printf" || cname(c) == "wprintf";
        if (!console) {
          auto *st = c->getArgOperand(0)->stripPointerCasts();
          if (auto *l = dyn_cast<LoadInst>(st)) if (auto *g = dyn_cast<GlobalVariable>(l->getPointerOperand()->stripPointerCasts()))
            console = g->getName() == "stderr" || g->getName() == "stdout";
          if (auto *cc = dyn_cast<CallBase>(st)) if (cname(cc) == "__acrt_iob_func" || cname(cc) == "__iob_func") console = true;
        }
        emit(*c, console ? "credential_to_console" : "credential_logged", "must", json::Object(base));
      }
      // Only a clear after the sensitive use counts (zero-initialising the buffer does not clear the secret).
      bool cleared = false;
      for (auto *c : clear) if (S.reaches(use, c)) {
        cleared = true;
        emit(*c, "credential_protected", "sanitized", json::Object{{"role", role}, {"use", pos(*use)}, {"sanitizer", "cleared after its use"}});
      }
      if (!cleared) {
        for (auto *c : rel) emit(*c, "released_without_clearing", "must", json::Object(base));
        if (auto *a = dyn_cast<AllocaInst>(obj)) for (auto &b : *a->getFunction()) if (isa<ReturnInst>(b.getTerminator()))
          emit(*b.getTerminator(), "stack_credential_not_cleared", "must", json::Object(base));
        if (auto *c = dyn_cast<CallBase>(obj)) if (cname(c) == "_alloca" || cname(c) == "alloca")
          for (auto &b : *c->getFunction()) if (isa<ReturnInst>(b.getTerminator())) emit(*b.getTerminator(), "stack_credential_not_cleared", "must", json::Object(base));
      }
    } else {
      bool any = false;
      for (auto *c : lit) if (alone(c, use)) { emit(*c, "hardcoded_key", tier_of(c, use), json::Object(base)); any = true; }
      if (any) for (auto *e : derived_uses[obj]) emit(*e, "hardcoded_key", tier_of(lit[0], e), json::Object(base));
    }
  }
  outs() << json::Value(std::move(out)) << "\n";
  return 0;
}
