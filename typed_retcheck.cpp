// Return values of library routines that report failure only through their
// result, in LLVM 10 IR after mem2reg.
// Build: clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_retcheck.cpp -o build/typed-retcheck \
//          $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// Each routine of the table has a documented failure set E and success set S
// of result values (C11 / POSIX). For fread/fwrite they depend on a constant
// element count, for the scanf family on the conversions of a literal format.
//
// Records (JSON array), only for calls in blocks reachable in the decided CFG:
//   unchecked_return_value  the result has no use at all
//   incorrect_return_check  every use of the result (through sign/zero
//                           extension) is one comparison with a constant, and
//                           neither outcome of that comparison isolates the
//                           failure values: one side holds both a failure and
//                           a success value, or (for the comparison never true
//                           on E ∪ S) all of them
#include "llvm/IR/CFG.h"
#include "llvm/IR/ConstantRange.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
#include <functional>
#include <cerrno>
#include <cstdlib>
#include <map>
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

// ---------------- decided branches (constant globals, never-written globals, constant-returning functions)
static bool closed_program = false;
struct Folder {
  std::map<const Function *, Optional<APInt>> rets;
  Optional<APInt> value(const Value *v, unsigned depth = 0) {
    if (depth > 6) return None;
    if (auto *c = dyn_cast<ConstantInt>(v)) return c->getValue();
    if (auto *l = dyn_cast<LoadInst>(v)) {
      auto *g = dyn_cast<GlobalVariable>(l->getPointerOperand()->stripPointerCasts());
      if (!g || l->isVolatile() || !g->hasDefinitiveInitializer() || !l->getType()->isIntegerTy()) return None;
      if (!g->isConstant()) {
        if (!g->hasLocalLinkage() && !closed_program) return None;
        for (auto *u : g->users()) { if (isa<LoadInst>(u)) continue; return None; }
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
      return APInt(1, ConstantRange::makeExactICmpRegion(cmp->getPredicate(), *b).contains(*a));
    }
    return None;
  }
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

// ---------------- error contracts
using Set = std::vector<ConstantRange>;
struct Contract { Set fail, ok; std::string why; std::string fam; unsigned n = 0; };

static ConstantRange iv(unsigned w, int64_t lo, int64_t hi_incl) {
  return ConstantRange::getNonEmpty(APInt(w, lo, true), APInt(w, hi_incl, true) + 1);
}
// Literal string (narrow or wide) behind a pointer operand.
static Optional<std::vector<uint64_t>> literal(const Value *v) {
  v = v->stripPointerCasts();
  if (auto *g = dyn_cast<GEPOperator>(v)) if (g->hasAllZeroIndices()) v = g->getPointerOperand()->stripPointerCasts();
  auto *gv = dyn_cast<GlobalVariable>(v);
  if (!gv || !gv->isConstant() || !gv->hasDefinitiveInitializer()) return None;
  auto *cda = dyn_cast<ConstantDataSequential>(gv->getInitializer());
  if (!cda) return None;
  std::vector<uint64_t> ch;
  for (unsigned k = 0; k < cda->getNumElements(); ++k) { uint64_t c = cda->getElementAsInteger(k); if (!c) break; ch.push_back(c); }
  return ch;
}
// A constant count: literal, or strlen/wcslen of a literal.
static Optional<uint64_t> count_of(const Value *v) {
  if (auto *c = dyn_cast<ConstantInt>(v)) return c->getZExtValue();
  if (auto *c = dyn_cast<CallBase>(v)) if (auto *f = callee(c)) if (f->isDeclaration() && c->arg_size() == 1 &&
      (f->getName() == "strlen" || f->getName() == "wcslen")) if (auto s = literal(c->getArgOperand(0))) return s->size();
  return None;
}
// scanf family: the results a literal format can return on failure. n conversions assign;
// EOF before the first; a short count i in [1, n-1] on input failure later; i at a matching
// failure, possible at a literal character or a numeric / scanset conversion.
static Optional<Contract> scanf_contract(const std::vector<uint64_t> &f, unsigned w) {
  unsigned n = 0; std::set<unsigned> can_fail; bool literal_pending = false;
  auto ws = [](uint64_t c) { return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f'; };
  for (size_t k = 0; k < f.size(); ++k) {
    if (f[k] != '%') { if (!ws(f[k])) literal_pending = true; continue; }
    ++k;
    if (k >= f.size()) return None;
    if (f[k] == '%') { literal_pending = true; continue; }
    bool suppress = false;
    if (f[k] == '*') { suppress = true; ++k; }
    while (k < f.size() && f[k] >= '0' && f[k] <= '9') ++k;
    while (k < f.size() && std::string("hljztLqm").find(char(f[k])) != std::string::npos) ++k;
    if (k >= f.size()) return None;
    char conv = char(f[k]);
    if (literal_pending) { can_fail.insert(n); literal_pending = false; }
    if (conv == 'n') continue;
    if (conv == '[') {
      ++k; if (k < f.size() && f[k] == '^') ++k; if (k < f.size() && f[k] == ']') ++k;
      while (k < f.size() && f[k] != ']') ++k;
      if (k >= f.size()) return None;
      can_fail.insert(n);
    } else if (std::string("diouxXaAeEfFgGp").find(conv) != std::string::npos) can_fail.insert(n);
    else if (std::string("scSC").find(conv) == std::string::npos) return None;   // unknown conversion
    if (!suppress) ++n;
  }
  if (n == 0) return None;
  Contract c; c.fail.push_back(iv(w, -1, -1));
  if (n >= 2) c.fail.push_back(iv(w, 1, n - 1));
  if (can_fail.count(0)) c.fail.push_back(iv(w, 0, 0));
  c.ok.push_back(iv(w, n, n));
  c.why = "scanf family: " + std::to_string(n) + " assigning conversion(s)"; c.fam = "scanf"; c.n = n;
  return c;
}

static Optional<Contract> contract(const CallBase *c) {
  auto *f = callee(c);
  if (!f || !f->isDeclaration()) return None;
  StringRef name = f->getName();
  if (name.startswith("__isoc99_")) name = name.drop_front(9);
  Type *t = c->getType();
  if (t->isPointerTy()) {
    if (name == "fgets" || name == "fgetws") {
      Contract k; k.fail.push_back(ConstantRange(APInt(64, 0))); k.ok.push_back(ConstantRange::getNonEmpty(APInt(64, 1), APInt(64, 0)));
      k.why = "returns NULL on failure, the buffer otherwise"; return k;
    }
    if (name == "CreateMutexA" || name == "CreateMutexW" || name == "CreateEventA" || name == "CreateEventW" ||
        name == "CreateSemaphoreA" || name == "CreateSemaphoreW" || name == "OpenProcess" || name == "OpenMutexA" || name == "OpenMutexW") {
      Contract k; k.fail.push_back(ConstantRange(APInt(64, 0))); k.ok.push_back(ConstantRange::getNonEmpty(APInt(64, 1), APInt(64, 0)));
      k.why = "Win32: NULL on failure, a handle otherwise"; return k;
    }
    if (name == "CreateNamedPipeA" || name == "CreateNamedPipeW" || name == "CreateFileA" || name == "CreateFileW") {
      Contract k; k.fail.push_back(ConstantRange(APInt::getAllOnesValue(64)));
      k.ok.push_back(ConstantRange::getNonEmpty(APInt(64, 0), APInt::getAllOnesValue(64)));
      k.why = "Win32: INVALID_HANDLE_VALUE on failure, a handle otherwise"; return k;
    }
    return None;
  }
  if (!t->isIntegerTy()) return None;
  unsigned w = t->getIntegerBitWidth();
  APInt max = APInt::getSignedMaxValue(w);
  Contract k;
  if (name == "fputs" || name == "puts" || name == "fputws") {
    k.fail.push_back(iv(w, -1, -1)); k.ok.push_back(ConstantRange::getNonEmpty(APInt(w, 0), max + 1));
    k.why = "EOF on failure, a non-negative value on success"; return k;
  }
  if (name == "fputwc" || name == "putwc" || name == "putwchar") {
    k.fail.push_back(iv(w, -1, -1)); k.ok.push_back(ConstantRange::getNonEmpty(APInt(w, 0), APInt::getAllOnesValue(w)));
    k.why = "WEOF on failure, the wide character written on success"; return k;
  }
  if (name == "RpcImpersonateClient" || name == "RpcRevertToSelf") {
    k.fail.push_back(ConstantRange::getNonEmpty(APInt(w, 1), APInt(w, 0))); k.ok.push_back(ConstantRange(APInt(w, 0)));
    k.why = "RPC_STATUS: RPC_S_OK (0) on success, an error code otherwise"; return k;
  }
  if (name == "ImpersonateSelf" || name == "ImpersonateNamedPipeClient" || name == "RevertToSelf" || name == "SetCurrentDirectoryA" ||
      name == "SetCurrentDirectoryW" || name == "ConnectNamedPipe") {
    k.fail.push_back(ConstantRange(APInt(w, 0))); k.ok.push_back(ConstantRange::getNonEmpty(APInt(w, 1), APInt(w, 0)));
    k.why = "Win32 BOOL: zero on failure, non-zero on success"; return k;
  }
  if (name == "fputc" || name == "putc" || name == "putchar") {
    k.fail.push_back(iv(w, -1, -1)); k.ok.push_back(iv(w, 0, 255));
    k.why = "EOF on failure, the character written (as unsigned char) on success"; return k;
  }
  if (name == "printf" || name == "fprintf" || name == "sprintf" || name == "snprintf" || name == "vprintf" ||
      name == "vfprintf" || name == "vsnprintf" || name == "wprintf" || name == "fwprintf" || name == "swprintf") {
    k.fail.push_back(ConstantRange::getNonEmpty(APInt::getSignedMinValue(w), APInt(w, 0)));
    k.ok.push_back(ConstantRange::getNonEmpty(APInt(w, 0), max + 1));
    k.why = "a negative value on failure, the (would-be) character count on success"; k.fam = "printf"; return k;
  }
  if ((name == "fread" || name == "fwrite") && c->arg_size() == 4) {
    auto n = count_of(c->getArgOperand(2)), sz = count_of(c->getArgOperand(1));
    if (!n || !sz || *n == 0 || *sz == 0) return None;
    k.fail.push_back(iv(w, 0, *n - 1)); k.ok.push_back(iv(w, *n, *n));
    k.why = "a count below nmemb on failure, nmemb on success"; return k;
  }
  int fmt = name == "scanf" || name == "wscanf" ? 0 : name == "fscanf" || name == "sscanf" || name == "fwscanf" || name == "swscanf" ? 1 : -1;
  if (fmt >= 0 && c->arg_size() > unsigned(fmt)) if (auto s = literal(c->getArgOperand(fmt))) return scanf_contract(*s, w);
  return None;
}

// Library routines that use a handle / value without reporting to the caller whether it was valid.
static bool consumer(const Function *g) {
  if (!g->isDeclaration()) return false;
  static const std::set<std::string> t = {
      "CloseHandle", "ConnectNamedPipe", "DisconnectNamedPipe", "WaitForSingleObject", "ReleaseMutex", "SetEvent", "ResetEvent",
      "ReadFile", "WriteFile", "FlushFileBuffers", "ImpersonateNamedPipeClient", "fclose", "fputs", "fputc", "fprintf", "fwrite",
      "fread", "fgets", "fflush"};
  return t.count(g->getName().str()) > 0;
}
static bool meets(const Set &s, const ConstantRange &r) {
  for (auto &x : s) if (!x.intersectWith(r).isEmptySet()) return true;
  return false;
}
static Set cast_set(const Set &s, Instruction::CastOps op, unsigned w) {
  Set out; for (auto &x : s) out.push_back(x.castOp(op, w)); return out;
}

// Routines that report an error condition through errno (C11 7.22.1.3-4, 7.12.1, 7.22.8; POSIX): a range error
// of the strto* conversions (ERANGE; the returned extreme is also a valid result), a domain / range / pole error of
// the math routines (EDOM / ERANGE with math_errhandling & MATH_ERRNO, glibc's default), an invalid multibyte
// sequence of wcstombs / mbstowcs (EILSEQ; the result is then (size_t)-1, which also tells the failure).
static int errno_family(const Function *g) {
  if (!g || !g->isDeclaration()) return 0;
  static const std::set<std::string> conv = {"strtol", "strtoul", "strtoll", "strtoull", "strtod", "strtof", "strtold", "wcstol",
                                             "wcstoul", "wcstoll", "wcstoull", "wcstod", "strtoimax", "strtoumax"};
  static const std::set<std::string> math = {"sqrt", "sqrtf", "log", "logf", "log10", "log2", "pow", "powf", "acos", "asin",
                                             "acosf", "asinf", "exp", "expf", "cosh", "sinh", "lgamma", "tgamma", "fmod"};
  static const std::set<std::string> mb = {"wcstombs", "mbstowcs"};
  std::string n = g->getName().str();
  if (n.rfind("__isoc23_", 0) == 0) n = n.substr(9);
  return conv.count(n) ? 1 : math.count(n) ? 2 : mb.count(n) ? 3 : 0;
}
// Does v reach a read of errno: a load through __errno_location / _errno / __errno, perror, or a defined
// function that (within three calls) does either?
static bool errno_pointer(const Value *p) {
  p = p->stripPointerCasts();
  while (auto *g = dyn_cast<GEPOperator>(p)) p = g->getPointerOperand()->stripPointerCasts();
  auto *c = dyn_cast<CallBase>(p);
  auto *f = c ? callee(c) : nullptr;
  return f && (f->getName() == "__errno_location" || f->getName() == "_errno" || f->getName() == "__errno");
}
static bool reads_errno(const Instruction &i, unsigned depth = 0) {
  if (auto *l = dyn_cast<LoadInst>(&i)) return errno_pointer(l->getPointerOperand());
  auto *c = dyn_cast<CallBase>(&i);
  auto *g = c ? callee(c) : nullptr;
  if (!c) return false;
  if (!g) return true;                                     // an unknown callee may read it
  if (g->getName() == "perror" || g->getName() == "_wperror") return true;
  if (g->isDeclaration() || depth >= 3) return !g->isDeclaration();
  for (auto &b : *g) for (auto &x : b) if (reads_errno(x, depth + 1)) return true;
  return false;
}
// A read of errno reachable from the call (later in its block, or in a block reachable from it).
static const Instruction *errno_read_after(const Instruction *from) {
  for (auto *x = from->getNextNode(); x; x = x->getNextNode()) if (reads_errno(*x)) return x;
  std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work(succ_begin(from->getParent()), succ_end(from->getParent()));
  while (!work.empty()) {
    auto *b = work.back(); work.pop_back();
    if (!seen.insert(b).second) continue;
    for (auto &x : *b) if (reads_errno(x)) return &x;
    for (auto *s : successors(b)) work.push_back(s);
  }
  return nullptr;
}
// Constant arguments for which the routine cannot report an error: no error condition to check. Evaluated for
// the analysed target (the width of long from the call's result type).
static bool cannot_fail(const CallBase *c, int fam, const Module &m) {
  std::string n = callee(c)->getName().str();
  if (fam == 2) {
    std::vector<double> a;
    for (auto &x : c->args()) { auto *k = dyn_cast<ConstantFP>(x.get()); if (!k) return false; a.push_back(k->getValueAPF().convertToDouble()); }
    if (a.empty()) return false;
    double x = a[0];
    if (n.rfind("sqrt", 0) == 0) return x >= 0;
    if (n.rfind("log", 0) == 0) return x > 0;
    if (n.rfind("acos", 0) == 0 || n.rfind("asin", 0) == 0) return x >= -1 && x <= 1;
    if (n.rfind("exp", 0) == 0) return x < 709 && x > -745;
    if (n == "cosh" || n == "sinh") return x > -709 && x < 709;
    if (n == "fmod" && a.size() == 2) return a[1] != 0;
    return false;
  }
  auto str = [&](const Value *v, unsigned &unit) -> Optional<std::vector<uint64_t>> {
    auto *g = dyn_cast<GlobalVariable>(v->stripPointerCasts());
    if (!g) if (auto *ge = dyn_cast<GEPOperator>(v->stripPointerCasts())) if (ge->hasAllZeroIndices()) g = dyn_cast<GlobalVariable>(ge->getPointerOperand()->stripPointerCasts());
    if (!g || !g->isConstant() || !g->hasDefinitiveInitializer()) return None;
    auto *d = dyn_cast<ConstantDataSequential>(g->getInitializer());
    if (!d) return None;
    unit = d->getElementByteSize();
    std::vector<uint64_t> out;
    for (unsigned i = 0; i < d->getNumElements(); ++i) { uint64_t e = d->getElementAsInteger(i); if (!e) return out; out.push_back(e); }
    return None;
  };
  unsigned unit = 0;
  if (fam == 1 && c->arg_size() >= 1 && (n.rfind("strto", 0) == 0) && n != "strtod" && n != "strtof" && n != "strtold") {
    auto s = str(c->getArgOperand(0), unit);
    if (!s || unit != 1 || !c->getType()->isIntegerTy()) return false;
    std::string t(s->begin(), s->end());
    int base = 10;
    if (c->arg_size() >= 3) { auto *k = dyn_cast<ConstantInt>(c->getArgOperand(2)); if (!k) return false; base = int(k->getSExtValue()); }
    unsigned w = c->getType()->getIntegerBitWidth();
    errno = 0;
    bool uns = n == "strtoul" || n == "strtoull" || n == "strtoumax";
    if (uns) { unsigned long long v = strtoull(t.c_str(), nullptr, base); if (errno) return false; if (w < 64 && v > ((1ull << w) - 1) && t.find('-') == std::string::npos) return false; }
    else { long long v = strtoll(t.c_str(), nullptr, base); if (errno) return false; if (w < 64 && (v > (1ll << (w - 1)) - 1 || v < -(1ll << (w - 1)))) return false; }
    return true;
  }
  if (fam == 3 && c->arg_size() >= 2) {          // wcstombs(dst, src, n) / mbstowcs(dst, src, n): plain ASCII cannot fail
    auto s = str(c->getArgOperand(1), unit);
    if (!s) return false;
    for (auto e : *s) if (e > 0x7f) return false;
    return true;
  }
  return false;
}
static bool before(const Instruction *a, const Instruction *b) {     // same block: a precedes b
  for (auto *x = a->getNextNode(); x; x = x->getNextNode()) if (x == b) return true;
  return false;
}
// A read of errno on some path from 'from' (exclusive) to 'to' (exclusive), within one function.
static const Instruction *errno_read_between(const Instruction *from, const Instruction *to) {
  const BasicBlock *fb = from->getParent(), *tb = to->getParent();
  // the rest of from's block
  bool same = fb == tb && before(from, to);
  for (auto *x = from->getNextNode(); x; x = x->getNextNode()) {
    if (same && x == to) return nullptr;
    if (reads_errno(*x)) return x;
  }
  std::set<const BasicBlock *> seen; std::vector<const BasicBlock *> work(succ_begin(fb), succ_end(fb));
  // blocks reachable from from's block that can reach to's block
  while (!work.empty()) {
    auto *b = work.back(); work.pop_back();
    if (!seen.insert(b).second) continue;
    for (auto &x : *b) {
      if (b == tb && &x == to) break;
      if (reads_errno(x)) {
        // only a read that can still reach 'to'
        std::set<const BasicBlock *> s2; std::vector<const BasicBlock *> w2{b}; bool reach = false;
        if (b == tb && before(&x, to)) reach = true;
        while (!w2.empty() && !reach) { auto *y = w2.back(); w2.pop_back(); for (auto *z : successors(y)) { if (z == tb) reach = true; if (s2.insert(z).second) w2.push_back(z); } }
        if (reach) return &x;
      }
    }
    if (b == tb) continue;
    for (auto *s : successors(b)) work.push_back(s);
  }
  return nullptr;
}

int main(int argc, char **argv) {
  if (argc < 2) { errs() << "usage: typed-retcheck module.bc\n"; return 2; }
  LLVMContext ctx; SMDiagnostic err;
  auto m = parseIRFile(argv[1], err, ctx);
  if (!m) { err.print(argv[0], errs()); return 1; }
  if (auto *mf = m->getFunction("main")) closed_program = !mf->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM");
  Folder fold;
  json::Array out;
  for (auto &f : *m) {
    if (f.isDeclaration()) continue;
    std::set<const BasicBlock *> live;
    std::vector<const BasicBlock *> work{&f.getEntryBlock()};
    while (!work.empty()) {
      auto *bb = work.back(); work.pop_back();
      if (!live.insert(bb).second) continue;
      std::vector<const BasicBlock *> next; fold.successors_of(bb, next);
      for (auto *s : next) work.push_back(s);
    }
    // stdio also records failure in the stream's error indicator: a function that tests it is not judged.
    bool tests_indicator = false;
    for (auto &bb : f) for (auto &i : bb) if (auto *cb = dyn_cast<CallBase>(&i)) if (auto *g = callee(cb))
      if (g->getName() == "ferror" || g->getName() == "feof" || g->getName() == "ferror_unlocked" || g->getName() == "feof_unlocked")
        tests_indicator = true;
    for (auto &bb : f) {
      if (!live.count(&bb)) continue;
      for (auto &i : bb) {
        auto *c = dyn_cast<CallBase>(&i);
        if (!c) continue;
        int fam = errno_family(callee(c));
        if (fam && !cannot_fail(c, fam, *m)) {
          // Uses of the result, through casts and stores to locals that are loaded again are not followed: an
          // SSA use only. A comparison of the result itself (with the failure value or a range extreme) is a
          // check of a kind: not judged.
          std::string routine = callee(c)->getName().str();
          std::vector<const Instruction *> uses; bool compared = false;
          std::function<void(const Value *, unsigned)> walk = [&](const Value *v, unsigned d) {
            for (auto *u : v->users()) {
              auto *ui = dyn_cast<Instruction>(u);
              if (!ui) continue;
              if (isa<CastInst>(ui) && d < 4) { walk(ui, d + 1); continue; }
              if (isa<ICmpInst>(ui) || isa<FCmpInst>(ui) || isa<SwitchInst>(ui)) { compared = true; continue; }
              if (auto *cb = dyn_cast<CallBase>(ui)) if (auto *g = callee(cb)) if (g->getName().startswith("isnan") || g->getName() == "__isnan" || g->getName().startswith("isinf") || g->getName().startswith("__fpclassify")) { compared = true; continue; }
              uses.push_back(ui);
            }
          };
          walk(c, 0);
          if (compared || uses.empty()) continue;
          // handed back to the caller (returned, or stored outside the frame): the caller may test errno
          bool handed = false;
          for (auto *u : uses) {
            if (isa<ReturnInst>(u)) handed = true;
            if (auto *st = dyn_cast<StoreInst>(u)) if (!isa<AllocaInst>(st->getPointerOperand()->stripPointerCasts())) handed = true;
          }
          if (handed) continue;
          // errno read anywhere after the call (a test after the result was stored still checks it)
          const Instruction *checked = errno_read_after(c);
          if (checked) {
            out.push_back(json::Object{{"kind", "errno_checked"}, {"tier", "sanitized"}, {"where", pos(*c)}, {"routine", routine},
                                       {"sanitizer", "errno is read after the call, before its result is used"}, {"sanitizer_at", pos(*checked)}});
            continue;
          }
          const char *why = fam == 1 ? "a range error is reported only through errno (ERANGE)"
                          : fam == 2 ? "a domain or range error is reported through errno (EDOM / ERANGE)"
                                     : "an invalid multibyte sequence is reported through errno (EILSEQ) and a result of (size_t)-1";
          // A math routine fails only for arguments outside its domain / range: must only when the arguments are
          // constants that fail (cannot_fail evaluated them); otherwise whether such an argument reaches the call is
          // not established.
          bool constant_args = true;
          for (auto &x : c->args()) if (!isa<Constant>(x.get())) constant_args = false;
          std::string tier = fam == 2 && !constant_args ? "potential" : "must";
          out.push_back(json::Object{{"kind", "errno_unchecked"}, {"tier", tier}, {"where", pos(*c)}, {"routine", routine}, {"contract", why},
                                     {"uses", int64_t(uses.size())}});
          for (auto *u : uses)
            out.push_back(json::Object{{"kind", "errno_unchecked"}, {"tier", tier}, {"where", pos(*u)}, {"routine", routine}, {"contract", why}, {"call", pos(*c)}});
          continue;
        }
        auto k = contract(c);
        if (!k) continue;
        std::string routine = callee(c)->getName().str();
        // Never tested: no use, or every use (through casts) is an argument of an external routine.
        std::function<bool(const Value *, unsigned)> untested = [&](const Value *v, unsigned d) {
          if (d > 4) return false;
          for (auto *u : v->users()) {
            if (auto *x = dyn_cast<CastInst>(u)) { if (!untested(x, d + 1)) return false; continue; }
            auto *uc = dyn_cast<CallBase>(u);
            auto *g = uc ? callee(uc) : nullptr;
            if (!g || !consumer(g) || uc->getCalledOperand() == v) return false;
            continue;
          }
          return true;
        };
        bool stdio = k->fam == "scanf" || k->fam == "printf" || k->why.find("EOF") != std::string::npos ||
                     routine == "fgets" || routine == "fgetws" || routine == "fread" || routine == "fwrite";
        if (stdio && tests_indicator) {
          out.push_back(json::Object{{"kind", "return_value_checked"}, {"tier", "sanitized"}, {"where", pos(*c)}, {"routine", routine},
                                     {"sanitizer", "the function tests the stream's error indicator (ferror/feof)"}});
          continue;
        }
        if (untested(c, 0)) {
          out.push_back(json::Object{{"kind", "unchecked_return_value"}, {"where", pos(*c)}, {"routine", routine}, {"contract", k->why},
                                     {"uses", int64_t(c->getNumUses())}});
          // Also where the untested value is consumed.
          std::function<void(const Value *)> sites = [&](const Value *v) {
            for (auto *u : v->users()) {
              if (isa<CastInst>(u)) { sites(u); continue; }
              if (auto *ui = dyn_cast<Instruction>(u))
                out.push_back(json::Object{{"kind", "unchecked_return_value"}, {"where", pos(*ui)}, {"routine", routine},
                                           {"contract", k->why}, {"consumed_by", callee(cast<CallBase>(ui))->getName().str()}, {"call", pos(*c)}});
            }
          };
          sites(c);
          continue;
        }
        // Every use, through extensions, must be the single comparison with a constant; for a pointer result,
        // uses as arguments of routines that do not report its validity may come besides it.
        const Value *v = c; Set fail = k->fail, ok = k->ok; bool clean = true;
        if (c->getType()->isPointerTy()) {
          const ICmpInst *only = nullptr; unsigned cmps = 0; bool rest = true;
          for (auto *u : c->users()) {
            if (auto *x = dyn_cast<ICmpInst>(u)) { only = x; ++cmps; continue; }
            auto *uc = dyn_cast<CallBase>(u);
            if (!uc || !callee(uc) || !consumer(callee(uc)) || uc->getCalledOperand() == c) rest = false;
          }
          if (cmps != 1 || !rest) continue;
          (void)only;
        }
        while (clean && v->hasOneUse()) {
          auto *u = *v->user_begin();
          if (auto *x = dyn_cast<SExtInst>(u)) { fail = cast_set(fail, Instruction::SExt, x->getType()->getIntegerBitWidth()); ok = cast_set(ok, Instruction::SExt, x->getType()->getIntegerBitWidth()); v = x; continue; }
          if (auto *x = dyn_cast<ZExtInst>(u)) { fail = cast_set(fail, Instruction::ZExt, x->getType()->getIntegerBitWidth()); ok = cast_set(ok, Instruction::ZExt, x->getType()->getIntegerBitWidth()); v = x; continue; }
          break;
        }
        const ICmpInst *cmp = nullptr;
        if (c->getType()->isPointerTy()) { for (auto *u : c->users()) if (auto *x = dyn_cast<ICmpInst>(u)) cmp = x; }
        else if (v->hasOneUse()) cmp = dyn_cast<ICmpInst>(*v->user_begin());
        if (!cmp) continue;
        bool lhs = cmp->getOperand(0) == v;
        const Value *other = cmp->getOperand(lhs ? 1 : 0);
        auto pred = lhs ? cmp->getPredicate() : cmp->getSwappedPredicate();
        APInt cv;
        if (auto *ci = dyn_cast<ConstantInt>(other)) cv = ci->getValue();
        else if (isa<ConstantPointerNull>(other) && v->getType()->isPointerTy()) cv = APInt(64, 0);
        else if (auto *ce = dyn_cast<ConstantExpr>(other); ce && ce->getOpcode() == Instruction::IntToPtr && v->getType()->isPointerTy())
          { auto *ci = dyn_cast<ConstantInt>(ce->getOperand(0)); if (!ci) continue; cv = ci->getValue().sextOrTrunc(64); }
        else continue;
        if (cv.getBitWidth() != fail[0].getBitWidth()) continue;
        ConstantRange p = ConstantRange::makeExactICmpRegion(pred, cv), q = p.inverse();
        bool as_failure = !meets(ok, p) && !meets(fail, q);       // true exactly on failure
        bool as_success = !meets(fail, p) && !meets(ok, q);       // true exactly on success
        if (as_failure || as_success) {
          out.push_back(json::Object{{"kind", "return_value_checked"}, {"tier", "sanitized"}, {"where", pos(*c)}, {"routine", routine},
                                     {"sanitizer", std::string("the result is compared with ") + std::to_string(cv.getSExtValue()) +
                                                   " (" + CmpInst::getPredicateName(pred).str() + "), which isolates the failure values"},
                                     {"sanitizer_at", pos(*cmp)}, {"contract", k->why}});
          continue;
        }
        // A relational threshold inside the success counts is a deliberate requirement, not a failure test:
        // at least k of n scanf items (1 <= k <= n-1), or a printf length / truncation bound (c > 0).
        // It still lets the failure values through, but whether that is a defect the code does not tell.
        std::string tier = "must";
        if (!cmp->isEquality()) {
          if (k->fam == "scanf") {
            int64_t lo = -1, hi = k->n; std::vector<bool> t;
            for (int64_t x = lo; x <= hi; ++x) t.push_back(p.contains(APInt(cv.getBitWidth(), x, true)));
            for (int64_t kk = 1; kk + 1 <= int64_t(k->n); ++kk) {
              bool up = true, down = true;
              for (int64_t x = lo; x <= hi; ++x) { bool in = t[x - lo]; up &= in == (x >= kk); down &= in == (x < kk); }
              if (up || down) tier = "potential";
            }
          } else if (k->fam == "printf" && cv.isStrictlyPositive()) tier = "potential";
        }
        json::Array fv, sv;
        for (auto &x : fail) { std::string s; raw_string_ostream os(s); x.print(os); fv.push_back(os.str()); }
        for (auto &x : ok) { std::string s; raw_string_ostream os(s); x.print(os); sv.push_back(os.str()); }
        out.push_back(json::Object{{"kind", "incorrect_return_check"}, {"where", pos(*cmp)}, {"routine", routine}, {"tier", tier},
                                   {"contract", k->why}, {"predicate", CmpInst::getPredicateName(pred).str()},
                                   {"constant", cv.getSExtValue()}, {"failure_values", std::move(fv)}, {"success_values", std::move(sv)},
                                   {"call", pos(*c)}});
      }
    }
  }
  outs() << json::Value(std::move(out)) << "\n";
  return 0;
}
