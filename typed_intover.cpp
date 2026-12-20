// typed_intover.cpp -- LEESA typed checker for integer overflow / wraparound
// (CWE-190, CWE-191; CWE-680 is analysed but its size computation is not a wrap on LP64).  LLVM 10, bitcode only.
//
// build (run from .):
//   g++ $(llvm-config-10 --cxxflags) -O2 typed_intover.cpp -o build/typed-intover \
//       $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// usage: build/typed-intover <module.bc> [--steps N] [--seconds S] [--root-seconds S] [--trace] [--root <substring>] [--loose-const]
// environment: LEESA_OPEN_PROGRAM (set by the harness for single translation units of larger programs): the module
// is not the whole program, so external globals are never treated as constants.
// Budgets: --steps (default 400000 work units per root: one per instruction plus the size of every state that is
// merged or forked) is the deterministic cut; --root-seconds (120) and --seconds (900, whole module) are wall-clock
// safety nets, reported on stderr as roots_cut_by_time / roots_skipped when they fire (the adapter then fails).
// output: one JSON object per line {file,line,kind,tier,detail}
//
// Engine: a path-merging abstract executor.  Every defined function is a root
// (parameters and memory unknown), except internal functions whose address is
// not taken and that have callers (analysed in their callers' contexts only);
// calls to defined functions are executed in the caller's state (bounded depth).
// An abstract integer is
//   CONST c            the value is c on every execution covered by the state
//   SYM (s, view)      a piecewise translation (sext/zext/trunc/add-const) of
//                      symbol s; state.syms[s] holds an UNDER-approximation of
//                      the values s can take: each of them is produced by some
//                      environment behaviour allowed by the contract of the
//                      modelled input API, on the same control path
//   CMP                an integer comparison of a view with a constant
//   PTR (object, off)  address of a tracked object
//   TOP (deps)         unknown; deps = symbols the value may be correlated with
// A conditional branch on CMP refines the symbol exactly on both edges ("free
// fork": both outcomes are chosen by the environment).  Any other branch whose
// condition depends on a symbol, any escape of a symbol-dependent value into
// code or memory that is not modelled, erases the symbol (no claim afterwards).
// States that meet are merged: sibling worlds of one free fork by set union
// (with control dependencies recorded), everything else by agreement
// (differing values become TOP).  Loops are unrolled 4 times, then widened.
//
// Repair round 1 (rules added after independent verification):
//  * A call whose body is not analysed may not return.  A world that executed one on a decision of a free fork
//    (State::stop) contributes no values at the union join of that fork (join2: side).  Code that follows such a
//    call on the same path is still analysed (the call is assumed able to return).  Defined variadic functions
//    are executed inline.
//  * A pointer with an unknown offset carries the symbols of its index (AV::deps on PTR): loads, stores, pointer
//    comparisons and differences through it depend on them.  A store at an unknown offset into an input buffer
//    keeps the buffer's contract only for buf[n] = 0 with n the return value of the read (AV::ixSym).
//  * strtol's end pointer is stored as a value depending on the text and on the converted value.
//  * A wrapped unsigned result or a narrow signed result of input stays pending (Pend) and becomes a must finding
//    only at a use (consume): argument of a call not analysed inline, memory-intrinsic operand, operand of
//    overflow-checked arithmetic, GEP index.  Comparisons are checks; masks, shifts, remainders and truncations
//    are reductions (the pending mark is dropped); stores are not uses.  Wraps that later arithmetic may cancel
//    (n - 8 + 8, a - 1 + b, c++ then c--) are judged on the mathematical value or not promoted.
//  * An allocation that the program continues after succeeded only for sizes <= PTRDIFF_MAX (refineView).
//  * Reads after ungetc/rewind/backward seeks are not independent input; fgets buffers yield single bytes only;
//    %n is not counted in the return value of scanf; volatile loads are unknown.
//
// Repair round 2:
//  * Values that differ between the worlds of a free fork carry the fork's symbols whatever their type (pairAV:
//    pointers, unknown values, one-sided memory cells); unknown values have an identity (AV::tid), so "the same
//    unknown" and "two unknowns" are not confused.  Memory changed under a fork without a trace in the state
//    (State::dirty) makes every later unknown load or memory-reading call result depend on the fork (State::hid).
//  * closed program: not with LEESA_OPEN_PROGRAM, not with indirect calls.
//  * Internal functions are not roots (run(): inlineOnly); *_const findings are must only without open undecided
//    branches (State::P empty).
//  * Library models require the prototype (ApiDef::sig); a mismatch is an unknown function.
//  * A pending unsigned wrap computed by add/sub/mul from two inputs (SymInfo::mixed) is promoted only at size and
//    offset sinks (consume(sizeSink)).
//  * A read after a reposition, or from a stream the program fed itself, is not input and ends the claims on what was
//    read before (State::wrote, selfFed).
//
// Sanitizer records (tier "sanitized", never a warning): State::ref remembers, per symbol, the guards that
// narrowed its recorded set on the current path (exact branch refinements, the allocation-success bound).  An
// add/sub/mul on input that cannot overflow with the refined set but would with the unrefined one (SymState::c0)
// emits kind "guarded" naming those guards (sanitizer_at); a pending wrap whose wrapping values a later check
// excluded before a use emits kind "wrap_checked".  detail.would_be is the suppressed kind.
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/PostOrderIterator.h"
#include "llvm/Analysis/ConstantFolding.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/raw_ostream.h"
#include <algorithm>
#include <chrono>
#include <map>
#include <tuple>
#include <set>
#include <string>
#include <vector>

using namespace llvm;

namespace {

typedef __int128 I;

// ---------------------------------------------------------------- intervals
struct Iv { I lo, hi; bool operator==(const Iv &o) const { return lo == o.lo && hi == o.hi; } };
typedef std::vector<Iv> IL;

static I P2(unsigned w) { return ((I)1) << w; }
static I sminW(unsigned w) { return w == 1 ? 0 : -P2(w - 1); }
static I smaxW(unsigned w) { return w == 1 ? 1 : P2(w - 1) - 1; }
static I fdiv(I a, I b) { I q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) --q; return q; }
static I wrapW(I v, unsigned w) {
  I m = P2(w); I r = v % m; if (r < 0) r += m;
  if (w > 1 && r >= P2(w - 1)) r -= m;
  return r;
}
static I mulSat(I a, I b) {
  I r; if (__builtin_mul_overflow(a, b, &r)) return ((a < 0) != (b < 0)) ? -P2(126) : P2(126);
  return r;
}
static std::string str(I v) {
  if (v == 0) return "0";
  bool neg = v < 0; std::string s;
  unsigned __int128 u = neg ? (unsigned __int128)(-(v + 1)) + 1 : (unsigned __int128)v;
  while (u) { s.push_back('0' + (int)(u % 10)); u /= 10; }
  if (neg) s.push_back('-');
  std::reverse(s.begin(), s.end()); return s;
}
static IL norm(IL v) {
  IL r; std::sort(v.begin(), v.end(), [](const Iv &a, const Iv &b) { return a.lo < b.lo; });
  for (const Iv &i : v) {
    if (i.lo > i.hi) continue;
    if (!r.empty() && i.lo <= r.back().hi + 1) { if (i.hi > r.back().hi) r.back().hi = i.hi; }
    else r.push_back(i);
  }
  while (r.size() > 12) {  // keep an under-approximation: drop the smallest piece
    size_t k = 0; for (size_t i = 1; i < r.size(); ++i) if (r[i].hi - r[i].lo < r[k].hi - r[k].lo) k = i;
    r.erase(r.begin() + k);
  }
  return r;
}
static IL ilUnion(const IL &a, const IL &b) { IL v = a; v.insert(v.end(), b.begin(), b.end()); return norm(v); }
static IL ilInter(const IL &a, const IL &b) {
  IL r; for (const Iv &x : a) for (const Iv &y : b) { I lo = std::max(x.lo, y.lo), hi = std::min(x.hi, y.hi); if (lo <= hi) r.push_back({lo, hi}); }
  return norm(r);
}
static IL ilCompl(const IL &a, I lo, I hi) {
  IL r; I cur = lo;
  for (const Iv &x : a) { if (x.lo > cur) r.push_back({cur, x.lo - 1}); if (x.hi + 1 > cur) cur = x.hi + 1; }
  if (cur <= hi) r.push_back({cur, hi});
  return norm(r);
}
static IL unsignedToSigned(I a, I b, unsigned w) {  // unsigned interval -> signed-interpretation list
  IL r; if (a > b) return r; I h = P2(w - 1), m = P2(w);
  if (w == 1) { r.push_back({a, b}); return r; }
  if (b < h) r.push_back({a, b}); else if (a >= h) r.push_back({a - m, b - m}); else { r.push_back({a, h - 1}); r.push_back({-h, b - m}); }
  return norm(r);
}
static bool cmpI(CmpInst::Predicate p, I a, I b, unsigned w) {
  I ua = a < 0 ? a + P2(w) : a, ub = b < 0 ? b + P2(w) : b;
  switch (p) {
  case CmpInst::ICMP_EQ: return a == b; case CmpInst::ICMP_NE: return a != b;
  case CmpInst::ICMP_SLT: return a < b; case CmpInst::ICMP_SLE: return a <= b; case CmpInst::ICMP_SGT: return a > b; case CmpInst::ICMP_SGE: return a >= b;
  case CmpInst::ICMP_ULT: return ua < ub; case CmpInst::ICMP_ULE: return ua <= ub; case CmpInst::ICMP_UGT: return ua > ub; case CmpInst::ICMP_UGE: return ua >= ub;
  default: return false;
  }
}
static IL predSet(CmpInst::Predicate p, I c, unsigned w) {
  I lo = sminW(w), hi = smaxW(w), cu = c < 0 ? c + P2(w) : c, um = P2(w) - 1;
  switch (p) {
  case CmpInst::ICMP_EQ: return IL{{c, c}};
  case CmpInst::ICMP_NE: return ilCompl(IL{{c, c}}, lo, hi);
  case CmpInst::ICMP_SLT: return norm(IL{{lo, c - 1}});
  case CmpInst::ICMP_SLE: return norm(IL{{lo, c}});
  case CmpInst::ICMP_SGT: return norm(IL{{c + 1, hi}});
  case CmpInst::ICMP_SGE: return norm(IL{{c, hi}});
  case CmpInst::ICMP_ULT: return unsignedToSigned(0, cu - 1, w);
  case CmpInst::ICMP_ULE: return unsignedToSigned(0, cu, w);
  case CmpInst::ICMP_UGT: return unsignedToSigned(cu + 1, um, w);
  case CmpInst::ICMP_UGE: return unsignedToSigned(cu, um, w);
  default: return IL();
  }
}

// ---------------------------------------------------------------- domain
struct Content {
  bool bits = false; IL il; uint64_t M = 0, KM = 0, KV = 0;  // bits: free mask, known mask, known value
  bool operator==(const Content &o) const { return bits == o.bits && (bits ? (M == o.M && KM == o.KM && KV == o.KV) : il == o.il); }
};
static uint64_t maskW(unsigned w) { return w >= 64 ? ~0ULL : ((1ULL << w) - 1); }
static bool contentIL(const Content &c, unsigned w, IL &out) {
  if (!c.bits) { out = c.il; return true; }
  uint64_t mask = maskW(w);
  if ((c.M | c.KM) != mask) return false;
  if (c.M & (c.M + 1)) return false;
  I base = (I)(c.KV & ~c.M & mask), top = base + (I)c.M;
  out = unsignedToSigned(base, top, w); return true;
}
enum { D_PARENT, D_CTRL, D_NEEDS };
struct Dep {
  int sym; int kind; Content snap; IL range;
  bool operator==(const Dep &o) const { return sym == o.sym && kind == o.kind && snap == o.snap && range == o.range; }
};
struct SymState {
  Content c, c0; std::vector<Dep> deps;
  // sanitizer records only (not compared, never used for a claim): the values without the guards of the path, for a
  // symbol created at a join from guarded operands (a clamp 'if (n > L) n = L;'); otherwise c0
  bool hasRelax = false; Content relax;
  bool operator==(const SymState &o) const { return c == o.c && c0 == o.c0 && deps == o.deps; }
};
enum { OP_SEXT, OP_ZEXT, OP_TRUNC, OP_ADD };
struct Op { int k; unsigned w; I c; int tag = 0;  // tag: id of the wrapping unsigned operation that produced this step
  bool operator==(const Op &o) const { return k == o.k && w == o.w && c == o.c && tag == o.tag; } };
static int gTid = 0;  // identity of unknown values: two TOPs (or unknown-offset pointers) are the same value only if they were created by the same event
struct AV {
  enum K { TOP, CONST, SYM, PTR, CMP } k = TOP;
  int tid = 0;  // TOP / PTR with unknown offset: value identity (0: none, equal to nothing)
  unsigned w = 0;  // integer width (64 for pointers)
  I c = 0;
  int sym = -1; std::vector<Op> ops; unsigned vw = 0; IL g;  // CMP: view width, set of view values giving true
  int obj = -1; int64_t off = 0; bool offKnown = true;
  int ixSym = -1;  // PTR, !offKnown: the unknown part of the offset is exactly a cast-only view of this symbol (in bytes)
  bool np = false; // SYM: symbol-level pending wraps were reduced away by a truncation of this view
  std::vector<int> deps;  // TOP: symbols the value may be correlated with; PTR with unknown offset: symbols in the index
  bool det = false;  // TOP: an unknown but fixed function of compile-time constants (possibly)
  bool operator==(const AV &o) const {
    if (k != o.k) return false;
    switch (k) {
    case TOP: return tid != 0 && tid == o.tid && deps == o.deps && det == o.det;
    case CONST: return w == o.w && c == o.c;
    case SYM: return w == o.w && sym == o.sym && ops == o.ops && np == o.np;
    case PTR: return obj == o.obj && offKnown == o.offKnown && (offKnown ? off == o.off : (tid != 0 && tid == o.tid && deps == o.deps && ixSym == o.ixSym && (ixSym < 0 || off == o.off)));
    case CMP: return w == o.w && sym == o.sym && ops == o.ops && vw == o.vw && g == o.g;
    }
    return false;
  }
};
struct Piece { I lo, hi, d; };  // symbol value s in [lo,hi]  ->  view value s + d

static bool applyOps(std::vector<Piece> &ps, const std::vector<Op> &ops, unsigned w) {
  for (const Op &op : ops) {
    if (op.k == OP_SEXT) { w = op.w; continue; }
    std::vector<Piece> out;
    if (op.k == OP_ZEXT) {
      I m = P2(w);
      for (const Piece &p : ps) {
        I vlo = p.lo + p.d, vhi = p.hi + p.d;
        if (vhi < 0) out.push_back({p.lo, p.hi, p.d + m});
        else if (vlo >= 0) out.push_back(p);
        else { out.push_back({p.lo, -p.d - 1, p.d + m}); out.push_back({-p.d, p.hi, p.d}); }
      }
      w = op.w;
    } else {
      unsigned nw = op.k == OP_TRUNC ? op.w : w; I add = op.k == OP_ADD ? op.c : 0, m = P2(nw), lo = sminW(nw);
      for (const Piece &p : ps) {
        I vlo = p.lo + p.d + add, vhi = p.hi + p.d + add;
        I qlo = fdiv(vlo - lo, m), qhi = fdiv(vhi - lo, m);
        if (qhi - qlo > 3) return false;
        for (I q = qlo; q <= qhi; ++q) {
          I a = std::max(vlo, lo + q * m), b = std::min(vhi, lo + (q + 1) * m - 1);
          if (a <= b) out.push_back({a - p.d - add, b - p.d - add, p.d + add - q * m});
        }
      }
      w = nw;
    }
    if (out.size() > 24) return false;
    ps.swap(out);
  }
  return true;
}

struct Cell { AV v; unsigned size; bool operator==(const Cell &o) const { return size == o.size && v == o.v; } };
struct ObjState {
  bool escaped = false; int beta = -1; int64_t cap = 0, boff = 0; int lenSym = -1; int64_t unit = 1;
  int conv = -1; std::string convBy;  // the buffer's text has been converted to this symbol by this function
  bool text = false;                  // filled by fgets: a line of text (a newline ends it), not arbitrary bytes
  bool operator==(const ObjState &o) const { return escaped == o.escaped && beta == o.beta && cap == o.cap && boff == o.boff && lenSym == o.lenSym && unit == o.unit && conv == o.conv && text == o.text; }
};
struct State {
  std::map<const Value *, AV> regs;
  std::map<std::pair<int, int64_t>, Cell> mem;
  std::map<int, ObjState> objs;
  std::map<int, SymState> syms;
  // Free-fork descriptor: the state covers the union of the "worlds" described by the leaves; a leaf is a
  // conjunction of decisions (fork key, outcome) of free forks.  The empty leaf is the unconstrained world.
  std::set<std::vector<std::pair<int, int>>> W{{}};
  std::set<std::pair<int, int>> P;        // open undecided forks: (key, outcome)
  std::set<std::pair<int, int>> U;        // subset of P: the condition was an undetermined function of constants
  int escFloor = 0;                       // objects below this id count as escaped
  // Free forks (keys) on whose decision a call that is not known to return was control dependent in this state:
  // the worlds of the state continue only if that call returns, so they contribute no values where that fork is
  // joined.  (A state whose W was forgotten is never united with another one, so nothing is lost with it.)
  std::set<int> stop;
  bool repos = false;  // an input stream was repositioned onto bytes that may have been read before: later reads may repeat earlier ones
  bool reads = false;  // a modelled input API has read from a stream or descriptor in this state
  bool wrote = false;  // a modelled output API has written to a stream or descriptor other than stdout/stderr in this state
  // Free forks (keys) under whose decision memory was changed in a way the state does not represent (contents made
  // unknown, writes through unknown pointers, calls that are not analysed).  Where such a fork is joined, whatever is
  // later read as unknown content may tell the worlds apart: the fork's symbols go to hid, and every unknown load or
  // memory-reading call result afterwards depends on them.
  std::set<int> dirty;
  std::set<int> hid;
  // Sanitizer provenance (reporting only, never consulted for a claim): symbol -> ids of the guards (Engine::sanTab)
  // that refined its recorded set on the paths of this state.
  std::map<int, std::set<int>> ref;
};
typedef std::vector<std::pair<int, int>> Leaf;
static bool reduceW(std::set<Leaf> &W) {  // true: the descriptor overflowed and was forgotten
  for (bool again = true; again;) {
    again = false;
    for (auto a = W.begin(); a != W.end() && !again; ++a) for (auto b = std::next(a); b != W.end() && !again; ++b) {
      if (a->size() != b->size()) continue;
      int diff = -1; bool ok = true;
      for (size_t i = 0; i < a->size() && ok; ++i) {
        if ((*a)[i] == (*b)[i]) continue;
        if ((*a)[i].first != (*b)[i].first || diff >= 0) ok = false; else diff = (int)i;
      }
      if (!ok || diff < 0) continue;
      Leaf m = *a; m.erase(m.begin() + diff);
      W.erase(b); W.erase(a); W.insert(m); again = true;
    }
  }
  if (W.size() > 24) { W.clear(); W.insert(Leaf()); return true; }
  return false;
}
// every world of a contradicts every world of b in some free decision; the keys of such contradictions are collected
static bool exclusiveW(const std::set<Leaf> &a, const std::set<Leaf> &b, std::set<int> &keys) {
  for (const Leaf &la : a) for (const Leaf &lb : b) {
    bool found = false;
    for (const auto &x : la) for (const auto &y : lb) if (x.first == y.first && x.second != y.second) { keys.insert(x.first); found = true; }
    if (!found) return false;
  }
  return true;
}

enum { S_RAW, S_SIGNED, S_UNSIGNED };
struct SymInfo { unsigned w; std::string origin; unsigned line; int sgn; std::vector<std::pair<int, int>> pends;  // pends: (pending id, symbol whose content decides)
                 bool mixed = false;  // computed by add/sub/mul from two different input symbols (directly or through an ancestor)
                 std::string file; unsigned col = 0; };  // source position of the input API call (report trace only)  // computed by add/sub/mul from two different input symbols (directly or through an ancestor)
// An unsigned operation that wraps for some input values; it becomes a must finding when the wrapped value is used.
struct Pend { const Instruction *I; std::string kind, detail; IL W; bool reported; bool view = true;
              int dir = 1;          // unsigned wrap above 2^N-1 (+1: add, mul) or below 0 (-1: sub)
              bool narrow = false;  // conversion to a narrow signed type (promoted only through casts)
};  // view: W is a set of values of the operand symbol (exact); otherwise sample values of the result symbol
enum { O_GLOBAL, O_FUNC, O_ALLOCA, O_HEAP };
struct ObjInfo { int kind; const Value *v; bool nonnull; };

enum ApiKind { A_PURE, A_NORET, A_ALLOC, A_ALLOCNN, A_FREE, A_WRITE0, A_WRITEALL, A_RAND, A_RANDL, A_FSCANF, A_SCANF, A_FGETS,
               A_RECV, A_FREAD, A_GETC, A_ATOI, A_ATOL, A_STRTOL, A_FDNEW, A_STATUS, A_ACCEPT, A_TIME, A_STREAMSTATE, A_LISTHOOK, A_ERR, A_ERROR, A_REPOS };

struct ApiDef { const char *names; ApiKind kind; const char *sig; bool inspect; };

struct FnInfo {
  std::vector<BasicBlock *> rpo; DenseMap<const BasicBlock *, unsigned> idx;
  std::unique_ptr<DominatorTree> DT; std::unique_ptr<LoopInfo> LI;
  DenseMap<const Loop *, bool> effects;
};

struct Engine {
  Module &M; const DataLayout &DL;
  std::vector<SymInfo> syminfo; std::vector<ObjInfo> objinfo;
  DenseMap<const GlobalValue *, int> gobj;
  DenseMap<const Constant *, int> constTid;
  DenseSet<const GlobalVariable *> stable;  // globals whose initializer is their value at every load
  std::map<std::string, const ApiDef *> apiTab;
  DenseMap<const Function *, std::pair<const ApiDef *, uint64_t>> apiCache;
  std::set<std::string> mismatched;   // declarations that carry a modelled name with another prototype (reported on stderr)
  std::set<std::string> reopen;       // functions that open a stream or descriptor
  std::set<std::string> selfFed;      // functions that create a stream or descriptor the program itself can write to
  unsigned longBits = 64;
  bool closed = false, trace = false; std::string onlyRoot;
 bool strictConst = true;               // *_const findings are must only on paths without open undecided branches
  bool demoteAll = false;                // the current root is an internal function analysed without a calling context
  DenseSet<const Function *> entered;    // functions executed inline in the context of a caller
  double rootSeconds = 120;  // wall-clock safety net per root; the deterministic budget is maxSteps
  std::map<const Function *, std::unique_ptr<FnInfo>> finfo;
  uint64_t steps = 0, maxSteps = 400000; bool aborted = false;
  std::vector<Pend> pendTab;
  int serial = 0; unsigned randMax = 31;
  std::map<int, int> forkSym;  // free fork key -> symbol tested
  std::vector<int> ioSyms;     // return-value symbols of stream/descriptor reading APIs (per root)
  const State *cur = nullptr;  // state of the instruction being executed (for the tier of findings)
  std::vector<const Function *> stack;
  std::set<std::string> seen;
  std::chrono::steady_clock::time_point deadline;
  unsigned curLine = 0; const Instruction *curIns = nullptr;
  bool useC0 = false;  // pieces()/mkOpndU() read the unrefined content SymState::c0 (sanitizer records only)
  struct SanLoc { std::string file; unsigned line, col; std::string why; };
  std::vector<SanLoc> sanTab; std::map<std::tuple<std::string, unsigned, unsigned, std::string>, int> sanIdx;

  Engine(Module &m) : M(m), DL(m.getDataLayout()) {}

  // ------------------------------------------------------------ symbols
  int newSym(State &st, unsigned w, const Content &c, std::vector<Dep> deps, const std::string &origin) {
    int id = syminfo.size(); syminfo.push_back({w, origin, curLine, S_RAW});
    { std::string f; unsigned l = 0, c = 0; if (srcLoc(curIns, f, l, c)) { syminfo[id].file = f; syminfo[id].col = c; } }
    SymState ss; ss.c = c; ss.c0 = c; ss.deps = std::move(deps); st.syms[id] = ss; return id;
  }
  static Content ivc(I lo, I hi) { Content c; c.il = IL{{lo, hi}}; return c; }
  static Content ilc(const IL &il) { Content c; c.il = il; return c; }
  AV symAV(int s) { AV a; a.k = AV::SYM; a.sym = s; a.w = syminfo[s].w; return a; }
  static AV cst(I c, unsigned w) { AV a; a.k = AV::CONST; a.w = w; a.c = (w == 1) ? (c & 1) : wrapW(c, w); return a; }
  static AV top() { AV a; a.tid = ++gTid; return a; }
  static AV topD(std::vector<int> d) { AV a; a.tid = ++gTid; std::sort(d.begin(), d.end()); d.erase(std::unique(d.begin(), d.end()), d.end()); a.deps = std::move(d); return a; }
  // unknown content of memory or of external state: it may be correlated with the decisions of free forks under
  // which something not represented in the state was written (State::hid)
  static AV hidTop(const State &st, std::vector<int> d) { d.insert(d.end(), st.hid.begin(), st.hid.end()); return topD(std::move(d)); }
  static void markDirty(State &st) { for (const Leaf &l : st.W) for (const auto &x : l) st.dirty.insert(x.first); }
  static void addDeps(std::vector<int> &d, const AV &v) {
    if (v.k == AV::SYM || v.k == AV::CMP) d.push_back(v.sym);
    else if (v.k == AV::TOP || v.k == AV::PTR) d.insert(d.end(), v.deps.begin(), v.deps.end());
  }
  static std::vector<int> depsOf(const AV &v) { std::vector<int> d; addDeps(d, v); return d; }

  void ancestors(const State &st, int s, std::set<int> &out, bool &ok, int depth = 0) const {
    auto it = st.syms.find(s); if (it == st.syms.end() || depth > 40) { ok = false; return; }
    for (const Dep &d : it->second.deps) {
      if (d.kind == D_NEEDS) continue;
      auto jt = st.syms.find(d.sym);
      if (jt == st.syms.end() || !(jt->second.c == d.snap)) { ok = false; return; }
      if (out.insert(d.sym).second) ancestors(st, d.sym, out, ok, depth + 1);
      if (!ok) return;
    }
  }
  void ancLoose(const State &st, int s, std::set<int> &out, int depth = 0) const {
    auto it = st.syms.find(s); if (it == st.syms.end() || depth > 40) return;
    for (const Dep &d : it->second.deps) if (d.kind != D_NEEDS && out.insert(d.sym).second) ancLoose(st, d.sym, out, depth + 1);
  }
  // A symbol may be used for a claim iff its recorded set is still an
  // under-approximation of its attainable values on the paths of the state.
  // exempt: symbols whose own refinement is the reason the caller looks at s (a refined symbol does not
  // invalidate the input-API outcome it needs).
  bool valid(const State &st, int s, int depth = 0, const std::set<int> *exempt = nullptr) const {
    if (depth > 8 || !st.syms.count(s)) return false;
    std::set<int> anc; bool ok = true; ancestors(st, s, anc, ok);
    if (!ok) return false;
    std::set<int> chain = anc; chain.insert(s);
    std::set<int> ex = chain; if (exempt) ex.insert(exempt->begin(), exempt->end());
    for (int a : chain) {
      for (const Dep &d : st.syms.at(a).deps) {
        if (d.kind != D_NEEDS) continue;
        auto jt = st.syms.find(d.sym); if (jt == st.syms.end()) return false;
        IL cur; if (!contentIL(jt->second.c, syminfo[d.sym].w, cur)) return false;
        if (ilInter(cur, d.range).empty()) return false;
        if (!valid(st, d.sym, depth + 1, &ex)) return false;
      }
    }
    // no other refined symbol may share an ancestor (or be a descendant)
    for (const auto &kv : st.syms) {
      if (kv.second.c == kv.second.c0 || ex.count(kv.first)) continue;
      std::set<int> a2; ancLoose(st, kv.first, a2);
      for (int x : a2) if (chain.count(x)) return false;
    }
    return true;
  }
  void poison(State &st, int s, int depth = 0) {
    auto it = st.syms.find(s); if (it == st.syms.end()) return;
    std::vector<Dep> deps = it->second.deps; st.syms.erase(it); st.ref.erase(s);
    if (depth < 40) for (const Dep &d : deps) if (d.kind != D_NEEDS) poison(st, d.sym, depth + 1);
  }
  void poisonDeps(State &st, const AV &v) { for (int s : depsOf(v)) poison(st, s); }
  bool independent(const State &st, int a, int b) const {
    std::set<int> ca, cb; closure(st, a, ca); closure(st, b, cb);
    for (int x : ca) if (cb.count(x)) return false;
    return true;
  }
  void closure(const State &st, int s, std::set<int> &out) const {
    if (!out.insert(s).second) return;
    auto it = st.syms.find(s); if (it == st.syms.end()) return;
    for (const Dep &d : it->second.deps) if (d.kind != D_NEEDS) closure(st, d.sym, out);
  }
  bool pieces(const State &st, const AV &v, std::vector<Piece> &ps) const {
    if (v.k != AV::SYM && v.k != AV::CMP) return false;
    if (!valid(st, v.sym)) return false;
    const SymState &ss = st.syms.at(v.sym);
    IL il; if (!contentIL(useC0 ? (ss.hasRelax ? ss.relax : ss.c0) : ss.c, syminfo[v.sym].w, il) || il.empty()) return false;
    ps.clear(); for (const Iv &i : il) ps.push_back({i.lo, i.hi, 0});
    return applyOps(ps, v.ops, syminfo[v.sym].w);
  }
  bool attain(const State &st, const AV &v, IL &out) const {
    if (v.k == AV::CONST) { out = IL{{v.c, v.c}}; return true; }
    std::vector<Piece> ps; if (!pieces(st, v, ps)) return false;
    IL r; for (const Piece &p : ps) r.push_back({p.lo + p.d, p.hi + p.d});
    out = norm(r); return !out.empty();
  }
  // keep only the symbol values whose view lies in [lo, hi] (one-sided refinement: the other values belong to
  // worlds that are not followed)
  void refineView(State &st, const AV &v, I lo, I hi, int loc = -1) {
    if (v.k != AV::SYM || !st.syms.count(v.sym)) return;
    std::vector<Piece> ps;
    if (!pieces(st, v, ps)) { poison(st, v.sym); return; }
    IL keep; bool cut = false;
    for (const Piece &p : ps) {
      I a = std::max(p.lo + p.d, lo), b = std::min(p.hi + p.d, hi);
      if (a <= b) keep.push_back({a - p.d, b - p.d});
      if (a > b || a != p.lo + p.d || b != p.hi + p.d) cut = true;
    }
    if (!cut) return;
    keep = norm(keep);
    if (keep.empty()) poison(st, v.sym); else { st.syms[v.sym].c = ilc(keep); addRef(st, v.sym, loc); }
  }
  // ------------------------------------------------------------ sanitizer provenance (reporting only)
  static bool srcLoc(const Instruction *In, std::string &file, unsigned &line, unsigned &col) {
    if (!In) return false;
    const DebugLoc &dl = In->getDebugLoc(); if (!dl || dl.getLine() == 0) return false;
    auto *loc = dl.get(); file = loc->getFilename().str(); if (file.empty()) return false;
    if (file[0] != '/') file = loc->getDirectory().str() + "/" + file;
    line = dl.getLine(); col = dl.getCol(); return true;
  }
  int sanOf(const Instruction *In, const std::string &why) {
    std::string f; unsigned l = 0, c = 0; if (!srcLoc(In, f, l, c)) return -1;
    auto key = std::make_tuple(f, l, c, why);
    auto it = sanIdx.find(key); if (it != sanIdx.end()) return it->second;
    sanTab.push_back({f, l, c, why}); return sanIdx[key] = sanTab.size() - 1;
  }
  static void addRef(State &st, int sym, int loc) { if (loc >= 0) { auto &r = st.ref[sym]; if (r.size() < 8) r.insert(loc); } }
  // guards recorded for the given symbols, as a JSON list of [file,line,col]
  std::string sanAt(const State &st, std::initializer_list<int> syms, std::string &why) const {
    std::set<int> locs;
    for (int s : syms) if (s >= 0) { auto it = st.ref.find(s); if (it != st.ref.end()) locs.insert(it->second.begin(), it->second.end()); }
    std::string r; std::set<std::string> whys;
    for (int i : locs) {
      const SanLoc &L = sanTab[i];
      if (!r.empty()) r += ",";
      r += "[\"" + esc(L.file) + "\"," + std::to_string(L.line) + "," + std::to_string(L.col) + "]";
      whys.insert(L.why);
    }
    why.clear(); for (const std::string &w : whys) { if (!why.empty()) why += "; "; why += w; }
    return r;
  }
  AV derive(State &st, unsigned w, const Content &c, const std::vector<int> &parents) {
    std::vector<Dep> deps;
    for (int p : parents) { if (!valid(st, p)) return topD(parents); deps.push_back({p, D_PARENT, st.syms[p].c, IL()}); }
    if (!c.bits && c.il.empty()) return topD(parents);
    int id = newSym(st, w, c, deps, parents.empty() ? std::string("?") : syminfo[parents[0]].origin);
    if (!parents.empty()) { syminfo[id].line = syminfo[parents[0]].line; syminfo[id].file = syminfo[parents[0]].file; syminfo[id].col = syminfo[parents[0]].col; }
    int sg = parents.empty() ? S_RAW : syminfo[parents[0]].sgn;
    for (int p : parents) if (syminfo[p].sgn != sg) sg = S_RAW;
    syminfo[id].sgn = sg;
    for (int p : parents) if (syminfo[p].mixed) syminfo[id].mixed = true;
    return symAV(id);
  }

  // ------------------------------------------------------------ objects
  bool escaped(const State &st, int o) const {
    if (objinfo[o].kind == O_GLOBAL || objinfo[o].kind == O_FUNC || o < st.escFloor) return true;
    auto it = st.objs.find(o); return it != st.objs.end() && it->second.escaped;
  }
  void escape(State &st, int o, int depth = 0) {
    if (escaped(st, o)) return;
    st.objs[o].escaped = true;
    if (depth > 30) return;
    std::vector<int> next;
    for (auto it = st.mem.lower_bound({o, INT64_MIN}); it != st.mem.end() && it->first.first == o; ++it)
      if (it->second.v.k == AV::PTR) next.push_back(it->second.v.obj);
    for (int n : next) escape(st, n, depth + 1);
  }
  void escapeAV(State &st, const AV &v) { if (v.k == AV::PTR) escape(st, v.obj); }
  void dropBeta(State &st, int o) {
    auto it = st.objs.find(o); if (it == st.objs.end() || it->second.beta < 0) return;
    markDirty(st);
    poison(st, it->second.beta); it->second.beta = -1; it->second.conv = -1;
  }
  void eraseObj(State &st, int o) {  // contents become unknown; symbols held there can no longer be tracked
    markDirty(st);
    auto it = st.mem.lower_bound({o, INT64_MIN});
    while (it != st.mem.end() && it->first.first == o) { AV v = it->second.v; it = st.mem.erase(it); poisonDeps(st, v); escapeAV(st, v); }
    dropBeta(st, o);
  }
  void havoc(State &st) {  // an unknown callee or store may read and write every escaped object
    markDirty(st);
    std::vector<AV> vals;
    for (auto it = st.mem.begin(); it != st.mem.end();) {
      if (escaped(st, it->first.first)) { vals.push_back(it->second.v); it = st.mem.erase(it); } else ++it;
    }
    for (const AV &v : vals) { poisonDeps(st, v); escapeAV(st, v); }
    // objects that became escaped through erased pointers: iterate to a fixpoint
    bool again = !vals.empty();
    while (again) {
      again = false;
      for (auto it = st.mem.begin(); it != st.mem.end();) {
        if (escaped(st, it->first.first)) { AV v = it->second.v; it = st.mem.erase(it); poisonDeps(st, v); escapeAV(st, v); again = true; } else ++it;
      }
    }
    for (auto &kv : st.objs) if (kv.second.beta >= 0 && escaped(st, kv.first)) { poison(st, kv.second.beta); kv.second.beta = -1; kv.second.conv = -1; }
  }
  std::vector<int> contentDeps(const State &st, int o) const {
    std::vector<int> d;
    for (auto it = st.mem.lower_bound({o, INT64_MIN}); it != st.mem.end() && it->first.first == o; ++it) addDeps(d, it->second.v);
    auto jt = st.objs.find(o); if (jt != st.objs.end() && jt->second.beta >= 0) d.push_back(jt->second.beta);
    return d;
  }
  int newObj(int kind, const Value *v, bool nonnull) { objinfo.push_back({kind, v, nonnull}); return objinfo.size() - 1; }
  AV ptrAV(int o, int64_t off = 0, bool known = true) { AV a; a.k = AV::PTR; a.w = 64; a.obj = o; a.off = off; a.offKnown = known; return a; }

  // ------------------------------------------------------------ constants
  AV evalConst(const Constant *C) {
    if (auto *CI = dyn_cast<ConstantInt>(C)) {
      unsigned w = CI->getBitWidth(); if (w > 64) return top();
      return cst(w == 1 ? (I)CI->getZExtValue() : (I)CI->getSExtValue(), w);
    }
    if (isa<ConstantPointerNull>(C)) return cst(0, 64);
    if (isa<ConstantFP>(C)) { AV r; r.det = true; int &id = constTid[C]; if (!id) id = ++gTid; r.tid = id; return r; }  // a constant the analysis does not evaluate
    if (auto *GV = dyn_cast<GlobalVariable>(C)) return ptrAV(gobj[GV]);
    if (auto *F = dyn_cast<Function>(C)) return ptrAV(gobj[F]);
    if (auto *GA = dyn_cast<GlobalAlias>(C)) return evalConst(GA->getAliasee());
    if (auto *CE = dyn_cast<ConstantExpr>(C)) {
      if (CE->getOpcode() == Instruction::BitCast || CE->getOpcode() == Instruction::AddrSpaceCast) return evalConst(CE->getOperand(0));
      if (CE->getOpcode() == Instruction::GetElementPtr) {
        AV b = evalConst(CE->getOperand(0)); if (b.k != AV::PTR) return top();
        APInt off(DL.getIndexSizeInBits(0), 0);
        if (cast<GEPOperator>(CE)->accumulateConstantOffset(DL, off)) { if (b.offKnown) b.off += off.getSExtValue(); } else { b.offKnown = false; b.tid = ++gTid; }
        return b;
      }
    }
    return top();
  }
  AV get(const State &st, const Value *V) {
    if (auto *C = dyn_cast<Constant>(V)) return evalConst(C);
    auto it = st.regs.find(V); return it == st.regs.end() ? top() : it->second;
  }

  // ------------------------------------------------------------ memory
  void store(State &st, const AV &p, const AV &val, unsigned size) {
    if (p.k == AV::PTR && objinfo[p.obj].kind != O_FUNC) {
      if (!p.offKnown) {
        ObjState *os = st.objs.count(p.obj) ? &st.objs[p.obj] : nullptr;
        // The input contract of a buffer survives a store at an unknown offset only for the terminator idiom
        // buf[n] = 0 where n is exactly the number of bytes the input API reported (its return value): that store
        // does not touch the bytes read.  Any other such store may truncate or alter the text.
        bool keep = os && os->beta >= 0 && val.k == AV::CONST && val.c == 0 && size == 1 && p.ixSym >= 0 && p.ixSym == os->lenSym &&
                    os->unit == 1 && p.off == os->boff && valid(st, p.ixSym);
        ObjState saved; if (keep) saved = *os;
        if (keep) os->beta = -1;
        eraseObj(st, p.obj);
        if (keep) { ObjState &o2 = st.objs[p.obj]; bool esc = o2.escaped; o2 = saved; o2.escaped = esc; }
        else for (int s : std::vector<int>(p.deps)) poison(st, s);  // which bytes changed depends on the index
        poisonDeps(st, val); escapeAV(st, val);
        return;
      }
      auto it = st.mem.lower_bound({p.obj, p.off - 64});
      while (it != st.mem.end() && it->first.first == p.obj && it->first.second < p.off + (int64_t)size) {
        int64_t a = it->first.second, b = a + it->second.size;
        if (b <= p.off) { ++it; continue; }
        bool covered = a >= p.off && b <= p.off + (int64_t)size;
        AV old = it->second.v; it = st.mem.erase(it);
        if (!covered) poisonDeps(st, old);
        if (old.k == AV::PTR && !covered) escape(st, old.obj);
      }
      st.mem[{p.obj, p.off}] = Cell{val, size};  // a store is not a use: the stored value may still be checked
      if (val.k == AV::PTR && escaped(st, p.obj)) escape(st, val.obj);
      return;
    }
    note("store through unknown pointer");
    poisonDeps(st, p); poisonDeps(st, val); escapeAV(st, val); havoc(st);
  }
  Constant *readInit(Constant *C, uint64_t off, Type *ty) {
    Type *cty = C->getType();
    if (cty->isIntegerTy() || cty->isPointerTy()) {
      if (off != 0 || DL.getTypeStoreSize(cty) != DL.getTypeStoreSize(ty)) return nullptr;
      return (cty == ty || (cty->isPointerTy() && ty->isPointerTy())) ? C : nullptr;
    }
    if (auto *ST = dyn_cast<StructType>(cty)) {
      const StructLayout *SL = DL.getStructLayout(ST); if (off >= SL->getSizeInBytes()) return nullptr;
      unsigned i = SL->getElementContainingOffset(off); Constant *e = C->getAggregateElement(i);
      return e ? readInit(e, off - SL->getElementOffset(i), ty) : nullptr;
    }
    if (auto *AT = dyn_cast<ArrayType>(cty)) {
      uint64_t es = DL.getTypeAllocSize(AT->getElementType()); if (!es) return nullptr;
      uint64_t i = off / es; if (i >= AT->getNumElements()) return nullptr;
      Constant *e = C->getAggregateElement((unsigned)i);
      return e ? readInit(e, off - i * es, ty) : nullptr;
    }
    return nullptr;
  }
  // symbols held in memory that an unknown pointer may address
  std::vector<int> escapedDeps(const State &st) const {
    std::vector<int> d;
    for (const auto &kv : st.mem) if (escaped(st, kv.first.first)) addDeps(d, kv.second.v);
    for (const auto &kv : st.objs) if (kv.second.beta >= 0 && escaped(st, kv.first)) d.push_back(kv.second.beta);
    return d;
  }
  AV load(State &st, const AV &p, Type *ty) {
    if (p.k == AV::TOP || p.k == AV::SYM) { std::vector<int> d = escapedDeps(st); addDeps(d, p); return hidTop(st, d); }
    if (p.k != AV::PTR || objinfo[p.obj].kind == O_FUNC) return hidTop(st, {});
    if (!ty->isSized()) return hidTop(st, {});
    unsigned size = DL.getTypeStoreSize(ty);
    bool scalar = (ty->isIntegerTy() && ty->getIntegerBitWidth() <= 64 && ty->getIntegerBitWidth() == size * 8) || ty->isPointerTy();
    unsigned w = ty->isPointerTy() ? 64 : (ty->isIntegerTy() ? ty->getIntegerBitWidth() : 0);
    if (!p.offKnown) { std::vector<int> d = contentDeps(st, p.obj); addDeps(d, p); return hidTop(st, d); }  // the value read depends on the index
    std::vector<int> d; bool overlap = false;
    for (auto it = st.mem.lower_bound({p.obj, p.off - 64}); it != st.mem.end() && it->first.first == p.obj && it->first.second < p.off + (int64_t)size; ++it) {
      int64_t a = it->first.second, b = a + it->second.size;
      if (b <= p.off) continue;
      if (a == p.off && it->second.size == size && scalar) {
        const AV &v = it->second.v;
        if (v.k == AV::TOP) return v;
        if (v.k == AV::PTR) return (ty->isPointerTy() || w == 64) ? v : top();
        if (v.w == w) return v;
        return topD(depsOf(v));
      }
      overlap = true; addDeps(d, it->second.v);
    }
    if (overlap) return hidTop(st, d);
    if (objinfo[p.obj].kind == O_GLOBAL) {
      auto *GV = cast<GlobalVariable>(objinfo[p.obj].v);
      if (stable.count(GV) && GV->hasInitializer()) {
        if (p.off >= 0 && scalar) if (Constant *C = readInit(const_cast<Constant *>(GV->getInitializer()), (uint64_t)p.off, ty)) return evalConst(C);
      }
      return hidTop(st, {});
    }
    auto jt = st.objs.find(p.obj);
    if (jt != st.objs.end() && jt->second.beta >= 0 && ty->isIntegerTy() && scalar && w >= 8) {
      ObjState &os = jt->second; int64_t rel = p.off - os.boff;
      if (os.conv != -1) return hidTop(st, {os.beta});  // the bytes are correlated with the converted value
      if (os.text && size > 1) return hidTop(st, {os.beta});  // a line read by fgets cannot hold every multi-byte pattern
      if (rel >= 0 && rel + (int64_t)size <= os.cap && valid(st, os.beta)) {
        std::vector<Dep> deps; deps.push_back({os.beta, D_NEEDS, Content(), IL{{0, 0}}});
        if (os.lenSym >= 0) deps.push_back({os.lenSym, D_NEEDS, Content(), IL{{(I)((rel + size + os.unit - 1) / os.unit), P2(62)}}});
        int s = newSym(st, w, ivc(sminW(w), smaxW(w)), deps, syminfo[os.beta].origin);
        syminfo[s].line = syminfo[os.beta].line;
        AV v = symAV(s); st.mem[{p.obj, p.off}] = Cell{v, size}; return v;
      }
    }
    return hidTop(st, {});
  }
  AV gep(State &st, const GEPOperator &G) {
    AV b = get(st, G.getPointerOperand());
    if (b.k == AV::CONST && b.w == 64) {  // arithmetic on a null (or constant) address
      I off = 0; bool ok = true;
      for (gep_type_iterator it = gep_type_begin(G), e = gep_type_end(G); it != e && ok; ++it) {
        AV ix = get(st, it.getOperand());
        if (ix.k != AV::CONST) { ok = false; break; }
        if (StructType *STy = it.getStructTypeOrNull()) off += DL.getStructLayout(STy)->getElementOffset((unsigned)ix.c);
        else off += ix.c * (I)DL.getTypeAllocSize(it.getIndexedType());
      }
      if (ok) return cst(b.c + off, 64);
    }
    if (b.k != AV::PTR) { std::vector<int> d = depsOf(b); for (auto it = G.idx_begin(); it != G.idx_end(); ++it) { AV ix = get(st, *it); consume(st, ix, true); addDeps(d, ix); } return topD(d); }
    for (gep_type_iterator it = gep_type_begin(G), e = gep_type_end(G); it != e; ++it) {
      AV ix = get(st, it.getOperand());
      consume(st, ix, true);
      if (ix.k != AV::CONST) {
        bool first = b.offKnown, castOnly = ix.k == AV::SYM;
        if (castOnly) for (const Op &op : ix.ops) if (op.k == OP_ADD) castOnly = false;
        b.ixSym = (first && castOnly && !it.getStructTypeOrNull() && DL.getTypeAllocSize(it.getIndexedType()) == 1) ? ix.sym : -1;
        b.offKnown = false; b.tid = ++gTid; addDeps(b.deps, ix);
        std::sort(b.deps.begin(), b.deps.end()); b.deps.erase(std::unique(b.deps.begin(), b.deps.end()), b.deps.end());
        continue;
      }
      if (StructType *STy = it.getStructTypeOrNull()) b.off += DL.getStructLayout(STy)->getElementOffset((unsigned)ix.c);
      else b.off += (int64_t)ix.c * (int64_t)DL.getTypeAllocSize(it.getIndexedType());
    }
    return b;
  }

  // ------------------------------------------------------------ bits
  bool toBits(const State &st, const AV &v, unsigned w, uint64_t &M_, uint64_t &KM, uint64_t &KV) const {
    if (v.k == AV::CONST) { M_ = 0; KM = maskW(w); KV = (uint64_t)v.c & maskW(w); return true; }
    if (v.k != AV::SYM || !valid(st, v.sym)) return false;
    unsigned cw = syminfo[v.sym].w; const Content &c = st.syms.at(v.sym).c;
    if (c.bits) { M_ = c.M; KM = c.KM; KV = c.KV; }
    else {
      if (c.il.size() != 1) return false;
      I lo = c.il[0].lo, hi = c.il[0].hi;
      if (lo == hi) { M_ = 0; KM = maskW(cw); KV = (uint64_t)lo & maskW(cw); }
      else if (lo == 0 && ((hi + 1) & hi) == 0) { M_ = (uint64_t)hi; KM = maskW(cw) & ~M_; KV = 0; }
      else if (lo == -(hi + 1) && ((hi + 1) & hi) == 0) {  // [-2^(n-1), 2^(n-1)-1]: low n bits free
        uint64_t m = ((uint64_t)hi << 1) | 1; M_ = m & maskW(cw); KM = 0; KV = 0;
        if (m != maskW(cw) && cw > 0) { /* upper bits are copies of the sign bit: unknown */ }
      } else return false;
    }
    for (const Op &op : v.ops) {
      if (op.k == OP_ADD) return false;
      if (op.k == OP_SEXT) { if ((KM >> (cw - 1)) & 1) { uint64_t up = maskW(op.w) & ~maskW(cw); KM |= up; if ((KV >> (cw - 1)) & 1) KV |= up; } cw = op.w; }
      else if (op.k == OP_ZEXT) { KM |= maskW(op.w) & ~maskW(cw); cw = op.w; }
      else { M_ &= maskW(op.w); KM &= maskW(op.w); KV &= maskW(op.w); cw = op.w; }
    }
    KV &= KM; return cw == w;
  }
  AV bitsAV(State &st, unsigned w, uint64_t M_, uint64_t KM, uint64_t KV, const std::vector<int> &parents) {
    uint64_t mask = maskW(w); M_ &= mask; KM &= mask & ~M_; KV &= KM;
    if (M_ == 0 && KM == mask) return cst(wrapW((I)KV, w), w);
    if (M_ == 0) return topD(parents);
    Content c; c.bits = true; c.M = M_; c.KM = KM; c.KV = KV;
    IL il; if (contentIL(c, w, il)) c = ilc(il);
    AV r = derive(st, w, c, parents);
    if (r.k == AV::SYM) syminfo[r.sym].sgn = S_RAW;  // assembled from bits: no inherent sign
    return r;
  }

  // ------------------------------------------------------------ findings
  static std::string esc(const std::string &s) {
    std::string r; for (char ch : s) { if (ch == '"' || ch == '\\') { r.push_back('\\'); r.push_back(ch); } else if ((unsigned char)ch < 32) r.push_back(' '); else r.push_back(ch); } return r;
  }
  // returns whether a must finding was emitted (or had been emitted before for the same line and kind)
  bool report(const Instruction &Ins, const std::string &kind, const std::string &tier, const std::string &detail, bool constKind) {
    const DebugLoc &dl = Ins.getDebugLoc(); if (!dl || dl.getLine() == 0) return false;
    auto *loc = dl.get(); std::string file = loc->getFilename().str();
    if (file.empty()) return false;
    if (file[0] != '/') file = loc->getDirectory().str() + "/" + file;
    // A claim about constants made on a path that passed a branch on an undetermined function of constants (which
    // may be a check of those very constants) is not a must claim.  A claim about input values is not affected by
    // such a branch beyond reachability (assumption A2).
    bool undet = constKind && cur && !cur->U.empty();
    // A claim about constants is a claim that the instruction is executed with them.  If the path passed a branch
    // whose condition is neither a constant nor free input and that has not been joined again (the instruction is
    // control dependent on an unknown condition: a loop that must run n times, a flag set elsewhere), reaching it is
    // an assumption about the unknown, not a fact: potential.
    bool openBr = constKind && cur && !cur->P.empty() && strictConst;
    std::string t = (tier == "must" && (undet || demoteAll || openBr)) ? "potential" : tier;
    std::string key = file + ":" + std::to_string(dl.getLine()) + ":" + kind + ":" + t;
    if (!seen.insert(key).second) return t == "must";
    std::string ctx; for (const Function *F : stack) { if (!ctx.empty()) ctx += " > "; ctx += F->getName().str(); }
    outs() << "{\"file\":\"" << esc(file) << "\",\"line\":" << dl.getLine() << ",\"kind\":\"" << kind << "\",\"tier\":\"" << t
           << "\",\"detail\":{" << detail << ",\"context\":\"" << esc(ctx) << "\",\"undecided_branches_on_path\":" << (cur ? cur->P.size() : (size_t)0)
           << (undet && tier == "must" ? ",\"demoted\":\"reached through a branch on an undetermined function of constants\"" : "")
           << (demoteAll && !undet && tier == "must" ? ",\"demoted\":\"internal function that no analysed caller context reaches\"" : "")
           << (openBr && !undet && !demoteAll && tier == "must" ? ",\"demoted\":\"constant operands on a path through an undecided branch (not a constant, not free input)\"" : "") << "}}\n";
    return t == "must";
  }

  // evidence that an iN value is consumed as a signed quantity
  static bool signedUse(const Value *V, int depth = 0) {
    for (const User *U : V->users()) {
      if (isa<SExtInst>(U) || isa<SIToFPInst>(U)) return true;
      if (auto *IC = dyn_cast<ICmpInst>(U)) { if (IC->isSigned()) return true; }
      if (auto *CB = dyn_cast<CallBase>(U)) {
        for (unsigned i = 0; i < CB->arg_size(); ++i) if (CB->getArgOperand(i) == V && CB->paramHasAttr(i, Attribute::SExt)) return true;
      }
      if (auto *RI = dyn_cast<ReturnInst>(U)) { if (RI->getFunction()->hasAttribute(AttributeList::ReturnIndex, Attribute::SExt)) return true; }
      if (depth < 2) {
        if (auto *SI = dyn_cast<StoreInst>(U)) {
          if (SI->getValueOperand() == V) if (auto *AI = dyn_cast<AllocaInst>(SI->getPointerOperand()->stripPointerCasts()))
            for (const User *U2 : AI->users()) if (isa<LoadInst>(U2) && signedUse(U2, depth + 1)) return true;
        }
        if (isa<PHINode>(U) && signedUse(U, depth + 1)) return true;
      }
    }
    return false;
  }

  struct Opnd { bool cst = false; I c = 0; std::vector<Piece> ps; int sym = -1; };
  bool mkOpnd(const State &st, const AV &v, Opnd &o) const {
    if (v.k == AV::CONST) { o.cst = true; o.c = v.c; return true; }
    if (v.k != AV::SYM) return false;
    o.sym = v.sym; return pieces(st, v, o.ps);
  }
  // Unsigned reading of an operand.  A value whose origin is a signed quantity (signedOrigin) contributes
  // only where the conversion to unsigned preserves it: its negative part is a sign conversion, not a wrap.
  static void toUnsigned(Opnd &o, unsigned w, bool signedOrigin) {
    I m = P2(w);
    if (o.cst) { if (o.c < 0) o.c += m; return; }
    std::vector<Piece> out;
    for (const Piece &p : o.ps) {
      I vlo = p.lo + p.d, vhi = p.hi + p.d;
      if (vhi < 0) { if (!signedOrigin) out.push_back({p.lo, p.hi, p.d + m}); }
      else if (vlo >= 0) out.push_back(p);
      else { if (!signedOrigin) out.push_back({p.lo, -p.d - 1, p.d + m}); out.push_back({-p.d, p.hi, p.d}); }
    }
    o.ps.swap(out);
  }
  bool mkOpndU(const State &st, const AV &v, Opnd &o, unsigned w) const {
    if (v.k == AV::CONST) { o.cst = true; o.c = v.c; toUnsigned(o, w, false); return true; }
    if (v.k != AV::SYM || !valid(st, v.sym)) return false;
    bool sg = syminfo[v.sym].sgn == S_SIGNED;
    const SymState &ss0 = st.syms.at(v.sym);
    IL il; if (!contentIL(useC0 ? (ss0.hasRelax ? ss0.relax : ss0.c0) : ss0.c, syminfo[v.sym].w, il)) return false;
    bool zext = false;
    for (const Op &op : v.ops) { if (op.k == OP_ZEXT) zext = true; if (op.k == OP_SEXT) sg = true; }  // a sign-extended value is a signed quantity
    if (syminfo[v.sym].sgn == S_SIGNED && zext) il = ilInter(il, IL{{0, P2(100)}});
    o.sym = v.sym; o.ps.clear(); for (const Iv &i : il) o.ps.push_back({i.lo, i.hi, 0});
    if (o.ps.empty() || !applyOps(o.ps, v.ops, syminfo[v.sym].w)) return false;
    toUnsigned(o, w, sg); return !o.ps.empty();
  }
  struct Cand { I r, a, b; };
  static I apply(unsigned opc, I x, I y) { return opc == Instruction::Add ? x + y : opc == Instruction::Sub ? x - y : mulSat(x, y); }
  // attainable (result, operands) samples including the extremes; lin = result monotone in the symbol on each piece
  bool candidates(const State &st, unsigned opc, const Opnd &A, const Opnd &B, std::vector<Cand> &cs, bool &lin, std::vector<std::pair<Cand, Cand>> &ends) const {
    lin = false;
    if (A.cst && B.cst) { cs.push_back({apply(opc, A.c, B.c), A.c, B.c}); return true; }
    if (A.cst || B.cst) {
      const Opnd &S = A.cst ? B : A; lin = true;
      for (const Piece &p : S.ps) {
        Cand e[2]; int n = 0;
        for (I s : {p.lo, p.hi}) { I v = s + p.d; I x = A.cst ? A.c : v, y = A.cst ? v : B.c; e[n++] = {apply(opc, x, y), x, y}; }
        cs.push_back(e[0]); cs.push_back(e[1]); ends.push_back({e[0], e[1]});
      }
      return true;
    }
    if (A.sym == B.sym) {
      lin = opc != Instruction::Mul;
      for (const Piece &p : A.ps) for (const Piece &q : B.ps) {
        I lo = std::max(p.lo, q.lo), hi = std::min(p.hi, q.hi); if (lo > hi) continue;
        std::vector<I> pts = {lo, hi};
        if (opc == Instruction::Mul) { I v = fdiv(-(p.d + q.d), 2); for (I t : {v - 1, v, v + 1}) if (t > lo && t < hi) pts.push_back(t); }
        Cand e[2]; int n = 0;
        for (I s : pts) { Cand c{apply(opc, s + p.d, s + q.d), s + p.d, s + q.d}; cs.push_back(c); if (n < 2) e[n++] = c; }
        ends.push_back({e[0], e[1]});
      }
      return !cs.empty();
    }
    if (!independent(st, A.sym, B.sym)) return false;
    for (const Piece &p : A.ps) for (const Piece &q : B.ps)
      for (I s : {p.lo, p.hi}) for (I t : {q.lo, q.hi}) cs.push_back({apply(opc, s + p.d, t + q.d), s + p.d, t + q.d});
    return !cs.empty();
  }
  std::string origins(const AV &a, const AV &b) const {
    std::string s;
    for (const AV *v : {&a, &b}) if (v->k == AV::SYM) { if (!s.empty()) s += "; "; s += syminfo[v->sym].origin + " (line " + std::to_string(syminfo[v->sym].line) + ")"; }
    return s;
  }
  // report trace: [["<input API>", [file, line, col]], ...] for the input operands
  std::string inputsAt(const AV &a, const AV &b) const {
    std::string s; std::set<std::pair<std::string, unsigned>> seenAt;
    for (const AV *v : {&a, &b}) if (v->k == AV::SYM && !syminfo[v->sym].file.empty()) {
      const SymInfo &si = syminfo[v->sym];
      if (!seenAt.insert({si.file, si.line}).second) continue;
      if (!s.empty()) s += ",";
      s += "[\"" + esc(si.origin) + "\",[\"" + esc(si.file) + "\"," + std::to_string(si.line) + "," + std::to_string(si.col) + "]]";
    }
    return "[" + s + "]";
  }
  std::string posOf(const Instruction *In) const {
    std::string f; unsigned l = 0, c = 0; if (!srcLoc(In, f, l, c)) return "null";
    return "[\"" + esc(f) + "\"," + std::to_string(l) + "," + std::to_string(c) + "]";
  }
  static bool isNegation(const Value *V) {
    auto *BO = dyn_cast<BinaryOperator>(V); if (!BO || BO->getOpcode() != Instruction::Sub) return false;
    auto *C = dyn_cast<ConstantInt>(BO->getOperand(0)); return C && C->isZero() && !isa<ConstantInt>(BO->getOperand(1)) && !BO->hasNoSignedWrap();
  }

  AV arith(State &st, const BinaryOperator &BO, const AV &a, const AV &b) {
    unsigned opc = BO.getOpcode(), w = BO.getType()->getIntegerBitWidth();
    std::vector<int> d = depsOf(a); addDeps(d, b);
    if (w > 64) return topD(d);
    Opnd A, B;
    if (!mkOpnd(st, a, A) || !mkOpnd(st, b, B)) return topD(d);
    bool nsw = BO.hasNoSignedWrap(), nuw = BO.hasNoUnsignedWrap();
    bool rhsLit = isa<ConstantInt>(BO.getOperand(1)), lhsLit = isa<ConstantInt>(BO.getOperand(0));
    // ---- signed interpretation: result value and (for nsw / narrow) the check
    std::vector<Cand> cs; bool lin = false; std::vector<std::pair<Cand, Cand>> ends;
    if (!candidates(st, opc, A, B, cs, lin, ends)) return topD(d);
    I lo = sminW(w), hi = smaxW(w); bool over = false; Cand wit{0, 0, 0};
    for (const Cand &c : cs) if (c.r > hi || c.r < lo) { if (!over || (c.r > hi ? c.r - hi : lo - c.r) < (wit.r > hi ? wit.r - hi : lo - wit.r)) wit = c; over = true; }
    auto always = [&](const std::vector<Cand> &cs_, const std::vector<std::pair<Cand, Cand>> &ends_, bool lin_, I lo_, I hi_) {
      if (cs_.size() == 1) return true;
      if (!lin_ || ends_.empty()) return false;
      for (const auto &e : ends_) { bool up = e.first.r > hi_ && e.second.r > hi_, dn = e.first.r < lo_ && e.second.r < lo_; if (!up && !dn) return false; }
      return true;
    };
    bool isConst = A.cst && B.cst;
    auto emit = [&](const char *base, const char *tier, const Cand &c, bool alw, const char *interp, I rlo, I rhi) -> std::string {
      std::string det = std::string("\"op\":\"") + BO.getOpcodeName() + (nsw ? " nsw" : "") + " i" + std::to_string(w) + "\",\"interpretation\":\"" + interp +
                        "\",\"witness\":{\"lhs\":\"" + str(c.a) + "\",\"rhs\":\"" + str(c.b) + "\",\"result\":\"" + str(c.r) + "\",\"min\":\"" + str(rlo) + "\",\"max\":\"" + str(rhi) +
                        "\"},\"every_value_overflows\":" + (alw ? "true" : "false") + ",\"sources\":\"" + esc(origins(a, b)) + "\",\"input\":" + inputsAt(a, b);
      report(BO, std::string(base) + (isConst ? "_const" : "_input"), tier, det, isConst);
      return det;
    };
    // Sanitizer record: the operation cannot overflow with the values the guards on this path leave, but would with
    // the unrefined values of its input operands (SymState::c0).  Reporting only; no claim depends on it.
    auto sanitized = [&](const char *wouldBe, bool uns) {
      if (isConst) return;
      std::string why, at = sanAt(st, {a.k == AV::SYM ? a.sym : -1, b.k == AV::SYM ? b.sym : -1}, why);
      if (at.empty()) return;
      useC0 = true;
      Opnd A0, B0; unsigned o0 = opc; bool ok;
      if (!uns) ok = mkOpnd(st, a, A0) && mkOpnd(st, b, B0);
      else {
        ok = mkOpndU(st, a, A0, w);
        if (rhsLit && B.cst && B.c < 0 && opc != Instruction::Mul) { B0.cst = true; B0.c = -B.c; o0 = opc == Instruction::Add ? Instruction::Sub : Instruction::Add; }
        else ok = ok && mkOpndU(st, b, B0, w);
      }
      std::vector<Cand> c0s; bool l0 = false; std::vector<std::pair<Cand, Cand>> e0;
      ok = ok && candidates(st, o0, A0, B0, c0s, l0, e0);
      useC0 = false;
      if (!ok) return;
      I rlo = uns ? 0 : sminW(w), rhi = uns ? P2(w) - 1 : smaxW(w); bool o = false; Cand wv{0, 0, 0};
      for (const Cand &c : c0s) if (c.r > rhi || c.r < rlo) { if (!o || (c.r > rhi ? c.r - rhi : rlo - c.r) < (wv.r > rhi ? wv.r - rhi : rlo - wv.r)) wv = c; o = true; }
      if (!o) return;
      std::string rng;
      for (const AV *v : {&a, &b}) if (v->k == AV::SYM) {
        Opnd cur; I rl = 0, rh = 0; bool any = false;
        if (uns ? !mkOpndU(st, *v, cur, w) : !mkOpnd(st, *v, cur)) continue;
        for (const Piece &pc : cur.ps) { I l = pc.lo + pc.d, h = pc.hi + pc.d; if (!any || l < rl) rl = l; if (!any || h > rh) rh = h; any = true; }
        if (!any) continue;
        if (!rng.empty()) rng += " and ";
        rng += "[" + str(rl) + ", " + str(rh) + "]";
      }
      std::string det = std::string("\"op\":\"") + BO.getOpcodeName() + (nsw ? " nsw" : "") + " i" + std::to_string(w) +
                        "\",\"sanitizer\":\"" + esc(why + ": the input operand is in " + rng + " here, so " + BO.getOpcodeName() + " cannot overflow") +
                        "\",\"sanitizer_at\":[" + at + "],\"would_be\":\"" + wouldBe + "\",\"witness_without_guard\":{\"lhs\":\"" + str(wv.a) +
                        "\",\"rhs\":\"" + str(wv.b) + "\",\"result\":\"" + str(wv.r) + "\"},\"input\":" + inputsAt(a, b);
      report(BO, "guarded", "sanitized", det, false);
    };
    int pendId = 0; bool pendView = false; IL extraPts;
    if (nsw) {
      if (over) { emit("signed_overflow", "must", wit, always(cs, ends, lin, lo, hi), "signed", lo, hi); return topD(d); }
      sanitized("signed_overflow_input", false);
    } else if (w < 32 && w >= 8 && (opc == Instruction::Add || opc == Instruction::Sub) && !nuw) {
      // increment / decrement of a char or short object: computed in the narrow type
      if (over && (rhsLit || lhsLit)) {
        bool ev = signedUse(&BO) || (!isa<Constant>(BO.getOperand(0)) && signedUse(BO.getOperand(0)));
        bool alw = always(cs, ends, lin, lo, hi);
        if (isConst || !ev) emit("narrow_signed_overflow", ev ? "must" : "potential", wit, alw, "signed", lo, hi);
        else {
          // input operand: potential here, promoted to must when the converted value is used (see consume())
          std::string det = emit("narrow_signed_overflow", "potential", wit, alw, "signed", lo, hi);
          Pend pd{&BO, "narrow_signed_overflow_input", det, IL(), false}; pd.narrow = true;
          pendView = (A.cst != B.cst) && !(opc == Instruction::Sub && A.cst);
          if (pendView) {
            const Opnd &S = A.cst ? B : A; I k = A.cst ? A.c : (opc == Instruction::Add ? B.c : -B.c), K = 0; IL cont;
            if (narrowChain(st, A.cst ? b : a, w, K, cont)) {
              // the whole chain since the input is judged on its mathematical value (c++ followed by c-- is c)
              for (const Iv &i : cont) {
                I lo2 = std::max(i.lo, hi + 1 - K - k); if (lo2 <= i.hi) pd.W.push_back({lo2, i.hi});
                I hi2 = std::min(i.hi, lo - 1 - K - k); if (i.lo <= hi2) pd.W.push_back({i.lo, hi2});
              }
            } else for (const Piece &pc : S.ps) {  // symbol values for which the result leaves the narrow type
              I lo2 = std::max(pc.lo, hi + 1 - pc.d - k); if (lo2 <= pc.hi) pd.W.push_back({lo2, pc.hi});
              I hi2 = std::min(pc.hi, lo - 1 - pc.d - k); if (pc.lo <= hi2) pd.W.push_back({pc.lo, hi2});
            }
          } else for (const Cand &c : cs) if (c.r > hi || c.r < lo) { I v = wrapW(c.r, w); pd.W.push_back({v, v}); }
          pd.W = norm(pd.W); pd.view = pendView;
          if (!pd.W.empty()) { pendTab.push_back(pd); pendId = pendTab.size(); }
        }
      } else if (!over && (rhsLit || lhsLit) && (signedUse(&BO) || (!isa<Constant>(BO.getOperand(0)) && signedUse(BO.getOperand(0)))))
        sanitized("narrow_signed_overflow_input", false);
    } else if (w >= 32 && !nuw) {
      // unsigned arithmetic (clang marks signed arithmetic nsw)
      bool skip = isNegation(&BO) || isNegation(BO.getOperand(0)) || isNegation(BO.getOperand(1));
      unsigned uopc = opc; Opnd UA, UB;
      if (!mkOpndU(st, a, UA, w)) skip = true;
      if (rhsLit && B.cst && B.c < 0 && opc != Instruction::Mul) { UB.cst = true; UB.c = -B.c; uopc = opc == Instruction::Add ? Instruction::Sub : Instruction::Add; }
      else if (rhsLit && B.cst && B.c < 0 && !A.cst) skip = true;  // x * -c: negation idiom, not judged
      else if (!mkOpndU(st, b, UB, w)) skip = true;
      if (!skip) {
        std::vector<Cand> ucs; bool ulin = false; std::vector<std::pair<Cand, Cand>> uends;
        if (candidates(st, uopc, UA, UB, ucs, ulin, uends)) {
          I ulo = 0, uhi = P2(w) - 1; bool uo = false; Cand uw{0, 0, 0};
          for (const Cand &c : ucs) if (c.r > uhi || c.r < ulo) { if (!uo || (c.r > uhi ? c.r - uhi : ulo - c.r) < (uw.r > uhi ? uw.r - uhi : ulo - uw.r)) uw = c; uo = true; }
          bool alw = always(ucs, uends, ulin, ulo, uhi);
          if (uo) {
            // reported as potential here; promoted to must when the wrapped value is used (see consume())
            std::string det = emit("unsigned_wrap", "potential", uw, alw, uopc == opc ? "unsigned" : "unsigned, negative literal taken as the opposite operation", ulo, uhi);
            // x * C with a constant of more than N/2 bits wraps for every x >= 2^(N/2): modular by construction
            // (hash / PRNG multipliers); like the every-value case it is never promoted.
            bool bigMul = uopc == Instruction::Mul && ((UA.cst && UA.c >= P2(w / 2)) || (UB.cst && UB.c >= P2(w / 2)));
            if (!isConst && !alw && !bigMul) {
              Pend pd{&BO, "unsigned_wrap_input", det, IL(), false}; pd.dir = uopc == Instruction::Sub ? -1 : 1;
              pendView = uopc != Instruction::Mul && opc != Instruction::Mul && (UA.cst != UB.cst) && !(opc == Instruction::Sub && A.cst);
              if (pendView) {
                const Opnd &S = UA.cst ? UB : UA; I c = UA.cst ? UA.c : UB.c;
                for (const Piece &pc : S.ps) {  // symbol values for which the operation wraps
                  if (uopc == Instruction::Add) { I lo2 = std::max(pc.lo, uhi - c + 1 - pc.d); if (lo2 <= pc.hi) pd.W.push_back({lo2, pc.hi}); }
                  else { I hi2 = std::min(pc.hi, c - 1 - pc.d); if (pc.lo <= hi2) pd.W.push_back({pc.lo, hi2}); }
                }
              } else {
                for (const Cand &c : ucs) if (c.r > uhi || c.r < ulo) { I v = wrapW(c.r, w); pd.W.push_back({v, v}); extraPts.push_back({v, v}); }
              }
              pd.W = norm(pd.W); pd.view = pendView;
              if (!pd.W.empty()) { pendTab.push_back(pd); pendId = pendTab.size(); }
            }
          } else sanitized("unsigned_wrap_input", true);
        }
      }
    }
    // ---- result value (two's complement)
    if (isConst) return cst(cs[0].r, w);
    if (opc != Instruction::Mul && (A.cst || B.cst) && !(opc == Instruction::Sub && A.cst)) {
      AV r = A.cst ? b : a; I k = A.cst ? A.c : (opc == Instruction::Add ? B.c : -B.c);
      if (k == 0) return r;
      int tag = pendView ? pendId : 0, flow = k > 0 ? 1 : -1;
      // a narrow conversion that is computed with again is not followed further
      for (Op &op : r.ops) if (op.tag && pendTab[op.tag - 1].narrow) op.tag = 0;
      // Earlier unsigned wraps in the same run of constant additions may cancel with this one (n - 8 + 4 is n - 4):
      // the run is judged as a whole, on the mathematical sum.
      size_t first = r.ops.size(); int firstTag = 0;
      while (first > 0 && r.ops[first - 1].k == OP_ADD && r.ops[first - 1].w == w) { --first; if (r.ops[first].tag) firstTag = r.ops[first].tag; }
      if (firstTag) {
        I K = k; for (size_t i = first; i < r.ops.size(); ++i) { K += r.ops[i].c; r.ops[i].tag = 0; }
        AV base = r; base.ops.resize(first);
        Opnd U0; IL Wn; I uhi = P2(w) - 1;
        if (w >= 32 && mkOpndU(st, base, U0, w))
          for (const Piece &pc : U0.ps) {
            I lo2 = std::max(pc.lo, uhi + 1 - pc.d - K); if (lo2 <= pc.hi) Wn.push_back({lo2, pc.hi});
            I hi2 = std::min(pc.hi, -1 - pc.d - K); if (pc.lo <= hi2) Wn.push_back({pc.lo, hi2});
          }
        Wn = norm(Wn);
        // blame the earlier instruction for the inputs it wraps on that are not cancelled; otherwise this one
        IL Wa = ilInter(Wn, pendTab[firstTag - 1].W), Wb = (pendView && pendId) ? ilInter(Wn, pendTab[pendId - 1].W) : IL();
        tag = 0;
        if (!Wa.empty()) { Pend pd = pendTab[firstTag - 1]; pd.W = Wa; pd.reported = false; pd.view = true; pendTab.push_back(pd); tag = pendTab.size(); }
        else if (!Wb.empty()) { pendTab[pendId - 1].W = Wb; tag = pendId; }
      }
      // Pending wraps of the symbol itself (a result of several inputs) are kept only through an addition in their
      // own direction.  In the other direction the two wraps may cancel (n * 2 - 2, a - b + 1): neither is promoted.
      if (!r.np) for (const auto &e : syminfo[r.sym].pends) {
        if (pendTab[e.first - 1].narrow) r.np = true;
        else if (pendTab[e.first - 1].dir != flow) { r.np = true; tag = 0; }
      }
      r.ops.push_back({OP_ADD, w, k, tag}); return r;
    }
    std::vector<int> parents; if (!A.cst) parents.push_back(A.sym); if (!B.cst && B.sym != A.sym) parents.push_back(B.sym);
    IL pts;
    if (opc == Instruction::Sub && A.cst) { for (const Piece &p : B.ps) for (const Iv &i : unsignedToSignedWrap(A.c - (p.hi + p.d), A.c - (p.lo + p.d), w)) pts.push_back(i); }
    else if (opc != Instruction::Mul && !A.cst && !B.cst && A.sym != B.sym) {
      for (const Piece &p : A.ps) for (const Piece &q : B.ps) {
        I x = opc == Instruction::Add ? p.lo + p.d + q.lo + q.d : p.lo + p.d - (q.hi + q.d), y = opc == Instruction::Add ? p.hi + p.d + q.hi + q.d : p.hi + p.d - (q.lo + q.d);
        for (const Iv &i : unsignedToSignedWrap(x, y, w)) pts.push_back(i);
      }
    } else for (const Cand &c : cs) { I v = wrapW(c.r, w); pts.push_back({v, v}); }
    pts.insert(pts.end(), extraPts.begin(), extraPts.end());  // attainable results found by the unsigned reading
    AV res = derive(st, w, ilc(norm(pts)), parents);
    if (res.k == AV::SYM) {
      if (parents.size() > 1) syminfo[res.sym].mixed = true;
      // mul keeps every pending wrap of its operands; add keeps wraps above, sub keeps wraps below of its left
      // operand; the subtrahend's are dropped.  If an operand carries a wrap that this operation may cancel
      // (a - 1 + b with a = 0), the wrap of this operation is not promoted either.
      int flow = opc == Instruction::Mul ? 0 : opc == Instruction::Add ? 1 : -1;
      bool cancel = flow != 0 && (hasPend(a, -flow) || hasPend(b, -1));
      if (pendId && !pendView && !cancel) syminfo[res.sym].pends.push_back({pendId, res.sym});
      inherit(res.sym, a, flow);
      if (opc != Instruction::Sub) inherit(res.sym, b, flow);
    }
    return res;
  }
  bool hasPend(const AV &v, int dir) const {
    if (v.k != AV::SYM) return false;
    for (const Op &op : v.ops) if (op.tag && !pendTab[op.tag - 1].narrow && pendTab[op.tag - 1].dir == dir) return true;
    if (!v.np) for (const auto &e : syminfo[v.sym].pends) if (!pendTab[e.first - 1].narrow && pendTab[e.first - 1].dir == dir) return true;
    return false;
  }
  // The view is a symbol of the narrow width w seen through sign extensions, constant additions and conversions
  // back to w only: its mathematical value is the symbol plus the sum K of the constants.
  bool narrowChain(const State &st, const AV &v, unsigned w, I &K, IL &content) const {
    if (v.k != AV::SYM || syminfo[v.sym].w != w || !valid(st, v.sym)) return false;
    K = 0;
    for (const Op &op : v.ops) {
      if (op.k == OP_ADD) K += op.c;
      else if (op.k == OP_SEXT || (op.k == OP_TRUNC && op.w == w)) continue;
      else return false;
    }
    return contentIL(st.syms.at(v.sym).c, w, content);
  }
  // Pending unsigned wraps of an operand stay pending in a value computed from it (flow 0: mul or division by a
  // constant; +1 / -1: an addition / subtraction, which keeps only wraps in the same direction).
  void inherit(int dst, const AV &v, int flow) {
    if (v.k != AV::SYM || dst == v.sym) return;
    std::vector<std::pair<int, int>> add;
    for (const Op &op : v.ops) if (op.tag) add.push_back({op.tag, v.sym});
    if (!v.np) add.insert(add.end(), syminfo[v.sym].pends.begin(), syminfo[v.sym].pends.end());
    std::vector<std::pair<int, int>> &dp = syminfo[dst].pends;
    for (const auto &e : add) {
      const Pend &pd = pendTab[e.first - 1];
      if (pd.narrow || (flow != 0 && pd.dir != flow)) continue;
      if (dp.size() < 8 && std::find(dp.begin(), dp.end(), e) == dp.end()) dp.push_back(e);
    }
  }
  // A value produced by a wrapping operation (unsigned wrap, conversion to a narrow signed type) reaches a use
  // (argument of a call that is not analysed inline, operand of a memory intrinsic or of overflow-checked
  // arithmetic, index of an address computation) through casts, add/sub/mul and division by a constant only, while
  // a wrapping input value is still attainable.  Comparisons are checks; bitwise operations, shifts, remainders
  // and truncations are reductions; a store is not a use (the stored value may be checked afterwards).
  // sizeSink: the use is an allocation size, a length or offset of a memory or stream operation, or an index: there a
  // wrapped number is wrong whatever the intent.  Any other use (an argument of an arbitrary function, of printf)
  // counts only if the value derives from ONE input: a value combined by add/sub/mul from several independent inputs
  // (hash combine, additive checksum, difference of free-running counters) may be modular by design.
  void consume(State &st, const AV &v, bool sizeSink) {
    if (v.k != AV::SYM || pendTab.empty()) return;
    if (!sizeSink && syminfo[v.sym].mixed) return;
    std::vector<std::pair<int, int>> es;
    for (const Op &op : v.ops) if (op.tag) es.push_back({op.tag, v.sym});
    if (!v.np) es.insert(es.end(), syminfo[v.sym].pends.begin(), syminfo[v.sym].pends.end());
    if (es.empty() || !valid(st, v.sym)) return;
    for (const auto &e : es) {
      if (pendTab[e.first - 1].reported) continue;
      if (e.second != v.sym && !valid(st, e.second)) continue;
      const SymState &ss = st.syms.at(e.second);
      // result of an operation on several inputs: which operand combinations survive a comparison of the result is
      // not tracked, so any such comparison counts as a check of the wrap
      if (!pendTab[e.first - 1].view && !(ss.c == ss.c0)) { wrapChecked(st, e.first, e.second); continue; }
      IL curIL; if (!contentIL(ss.c, syminfo[e.second].w, curIL)) continue;
      if (ilInter(curIL, pendTab[e.first - 1].W).empty()) { wrapChecked(st, e.first, e.second); continue; }
      const Instruction *PI = pendTab[e.first - 1].I; std::string kind = pendTab[e.first - 1].kind, det = pendTab[e.first - 1].detail;
      if (report(*PI, kind, "must", det + ",\"wrapped_value_used_at_line\":" + std::to_string(curLine) + ",\"use\":" + posOf(curIns), false)) pendTab[e.first - 1].reported = true;
    }
  }
  // Sanitizer record: the result of a pending wrap is compared with a value of the same input ('if (a + b < a)'):
  // a post-check of the wrap.  The branch on it drops every claim about the input (reporting only).
  void postCheck(const State &st, const ICmpInst &IC, const AV &a, const AV &b) {
    bool branch = false; for (const User *U : IC.users()) if (isa<BranchInst>(U)) branch = true;
    if (!branch || independent(st, a.sym, b.sym)) return;
    for (const AV *v : {&a, &b}) {
      std::vector<int> ids;
      for (const Op &op : v->ops) if (op.tag) ids.push_back(op.tag);
      if (!v->np) for (const auto &e : syminfo[v->sym].pends) ids.push_back(e.first);
      for (int pid : ids) {
        const Pend &pd = pendTab[pid - 1]; if (pd.reported) continue;
        std::string det = pd.detail + ",\"sanitizer\":\"" + esc("the wrapped result is compared with its own input at line " + std::to_string(curLine) + " before any use (post-check of the wrap)") +
                          "\",\"sanitizer_at\":[" + posOf(&IC) + "],\"would_be\":\"" + pd.kind + "\"";
        report(*pd.I, "wrap_checked", "sanitized", det, false);
      }
    }
  }
  // Sanitizer record: a pending wrap whose wrapping values a check excluded before this use (reporting only).
  void wrapChecked(const State &st, int pid, int sym) {
    const Pend &pd = pendTab[pid - 1];
    std::string why, at = sanAt(st, {sym}, why);
    if (at.empty()) return;
    std::string det = pd.detail + ",\"sanitizer\":\"" + esc("the wrapped result is checked before it is used at line " + std::to_string(curLine) + " (" + why + ")") +
                      "\",\"sanitizer_at\":[" + at + "],\"would_be\":\"" + pd.kind + "\",\"use\":" + posOf(curIns);
    report(*pd.I, "wrap_checked", "sanitized", det, false);
  }
  static IL unsignedToSignedWrap(I lo, I hi, unsigned w) {  // mathematical interval -> wrapped signed list
    IL r; I m = P2(w), s = sminW(w);
    if (hi - lo + 1 >= m) { r.push_back({s, smaxW(w)}); return r; }
    I qlo = fdiv(lo - s, m), qhi = fdiv(hi - s, m);
    for (I q = qlo; q <= qhi; ++q) { I a = std::max(lo, s + q * m), b = std::min(hi, s + (q + 1) * m - 1); if (a <= b) r.push_back({a - q * m, b - q * m}); }
    return r;
  }

  AV bitop(State &st, const BinaryOperator &BO, const AV &a, const AV &b) {
    unsigned opc = BO.getOpcode(), w = BO.getType()->getIntegerBitWidth();
    std::vector<int> d = depsOf(a); addDeps(d, b);
    if (w > 64) return topD(d);
    if (a.k == AV::CONST && b.k == AV::CONST) {
      APInt x(w, (uint64_t)a.c, true), y(w, (uint64_t)b.c, true), r(w, 0);
      switch (opc) {
      case Instruction::And: r = x & y; break; case Instruction::Or: r = x | y; break; case Instruction::Xor: r = x ^ y; break;
      case Instruction::Shl: if (y.uge(w)) return top(); r = x.shl(y); break;
      case Instruction::LShr: if (y.uge(w)) return top(); r = x.lshr(y); break;
      case Instruction::AShr: if (y.uge(w)) return top(); r = x.ashr(y); break;
      case Instruction::SDiv: if (y == 0 || (x.isMinSignedValue() && y.isAllOnesValue())) return top(); r = x.sdiv(y); break;
      case Instruction::UDiv: if (y == 0) return top(); r = x.udiv(y); break;
      case Instruction::SRem: if (y == 0 || (x.isMinSignedValue() && y.isAllOnesValue())) return top(); r = x.srem(y); break;
      case Instruction::URem: if (y == 0) return top(); r = x.urem(y); break;
      default: return top();
      }
      return cst(w == 1 ? (I)r.getZExtValue() : (I)r.getSExtValue(), w);
    }
    if (w == 1) {
      if (opc == Instruction::Xor && a.k == AV::CMP && b.k == AV::CONST && b.c == 1) { AV r = a; r.g = ilCompl(a.g, sminW(a.vw), smaxW(a.vw)); return r; }
      return topD(d);
    }
    if (opc == Instruction::SDiv || opc == Instruction::UDiv || opc == Instruction::SRem || opc == Instruction::URem) {
      if (a.k == AV::SYM && b.k == AV::CONST && b.c > 0) {
        IL s; if (!attain(st, a, s)) return topD(d);
        if (opc == Instruction::SRem || opc == Instruction::URem) {
          for (const Iv &i : s) if (i.lo >= 0 && i.hi - i.lo + 1 >= b.c) return derive(st, w, ivc(0, b.c - 1), {a.sym});
          return topD(d);
        }
        // x / c is monotone on each sign: every quotient between the quotients of an interval's ends is attained.
        // (unsigned division: only the non-negative part of the signed representation is used.)
        IL q;
        for (const Iv &i : s) {
          if (i.hi >= 0) { I lo = std::max(i.lo, (I)0); q.push_back({lo / b.c, i.hi / b.c}); }
          if (opc == Instruction::SDiv && i.lo < 0) { I hi = std::min(i.hi, (I)-1); q.push_back({i.lo / b.c, hi / b.c}); }
        }
        q = norm(q); if (q.empty()) return topD(d);
        AV res = derive(st, w, ilc(q), {a.sym});
        if (res.k == AV::SYM) inherit(res.sym, a, 0);  // a quotient of a wrapped value is as wrong as the value: still pending
        return res;
      }
      return topD(d);
    }
    uint64_t M1, K1, V1, M2, K2, V2;
    if (!toBits(st, a, w, M1, K1, V1) || !toBits(st, b, w, M2, K2, V2)) return topD(d);
    std::vector<int> parents; if (a.k == AV::SYM) parents.push_back(a.sym); if (b.k == AV::SYM) parents.push_back(b.sym);
    uint64_t mask = maskW(w);
    if (opc == Instruction::Shl || opc == Instruction::LShr || opc == Instruction::AShr) {
      if (b.k != AV::CONST || b.c < 0 || b.c >= w) return topD(d);
      unsigned s = (unsigned)b.c;
      if (opc == Instruction::Shl) return bitsAV(st, w, M1 << s, (K1 << s) | maskW(s), V1 << s, parents);
      if (opc == Instruction::LShr) return bitsAV(st, w, M1 >> s, (K1 >> s) | (mask & ~(mask >> s)), V1 >> s, parents);
      uint64_t M_ = M1 >> s, KM = K1 >> s, KV = V1 >> s;
      if ((K1 >> (w - 1)) & 1) { uint64_t up = mask & ~(mask >> s); KM |= up; if ((V1 >> (w - 1)) & 1) KV |= up; }
      return bitsAV(st, w, M_, KM, KV, parents);
    }
    if (a.k == AV::SYM && b.k == AV::SYM && (a.sym == b.sym || !independent(st, a.sym, b.sym))) return topD(d);
    uint64_t z1 = K1 & ~V1, o1 = K1 & V1, z2 = K2 & ~V2, o2 = K2 & V2, M_, KM, KV;
    if (opc == Instruction::Xor) { M_ = M1 | M2; KM = K1 & K2; KV = (V1 ^ V2) & KM; }
    else if (opc == Instruction::Or) { M_ = (M1 & (z2 | M2)) | (M2 & (z1 | M1)); uint64_t one = o1 | o2, zero = z1 & z2; KM = one | zero; KV = one; }
    else if (opc == Instruction::And) { M_ = (M1 & (o2 | M2)) | (M2 & (o1 | M1)); uint64_t zero = z1 | z2, one = o1 & o2; KM = one | zero; KV = one; }
    else return topD(d);
    return bitsAV(st, w, M_ & ~KM, KM, KV, parents);
  }

  AV castOp(State &st, const CastInst &CI, const AV &a) {
    Type *dt = CI.getType();
    switch (CI.getOpcode()) {
    case Instruction::BitCast: case Instruction::AddrSpaceCast:
      if (dt->isPointerTy() && (a.k == AV::PTR || a.k == AV::CONST || a.k == AV::SYM)) return a;
      break;
    case Instruction::SExt: case Instruction::ZExt: case Instruction::Trunc: {
      if (!dt->isIntegerTy() || dt->getIntegerBitWidth() > 64 || !CI.getOperand(0)->getType()->isIntegerTy()) break;
      unsigned w = dt->getIntegerBitWidth(), sw = CI.getOperand(0)->getType()->getIntegerBitWidth();
      if (sw > 64) break;
      if (a.k == AV::CONST) {
        if (CI.getOpcode() == Instruction::ZExt) return cst(sw == 1 ? a.c : (a.c < 0 ? a.c + P2(sw) : a.c), w);
        if (sw == 1) return cst(a.c ? -1 : 0, w);
        return cst(a.c, w);
      }
      if (a.k == AV::CMP) { if (CI.getOpcode() == Instruction::ZExt) { AV r = a; r.w = w; return r; } break; }
      if (a.k != AV::SYM || sw == 1 || w == 1) break;
      AV r = a; r.w = w;
      if (CI.getOpcode() == Instruction::Trunc) { for (Op &op : r.ops) op.tag = 0; r.np = true; }  // a wrap in the wider type does not change the truncated value
      r.ops.push_back({CI.getOpcode() == Instruction::SExt ? OP_SEXT : CI.getOpcode() == Instruction::ZExt ? OP_ZEXT : OP_TRUNC, w, 0});
      if (CI.getOpcode() != Instruction::Trunc) return r;
      std::vector<Piece> ps;
      if (pieces(st, r, ps)) return r;
      // too many wraps: a full period of the narrow type is attained
      std::vector<Piece> src;
      if (pieces(st, a, src)) { for (const Piece &p : src) if (p.hi - p.lo + 1 >= P2(w)) return derive(st, w, ivc(sminW(w), smaxW(w)), {a.sym}); }
      uint64_t M_, KM, KV;
      if (toBits(st, a, sw, M_, KM, KV)) return bitsAV(st, w, M_, KM, KV, {a.sym});
      break;
    }
    default: break;
    }
    if (a.k == AV::PTR) escape(st, a.obj);
    return topD(depsOf(a));
  }

  // promoted narrow arithmetic converted back to the narrow type
  // returns the id of a pending finding to attach to the truncated value (0: none)
  int truncCheck(State &st, const TruncInst &T, const AV &a) {
    unsigned w = T.getType()->getIntegerBitWidth(); if (w != 8 && w != 16) return 0;
    auto *BO = dyn_cast<BinaryOperator>(T.getOperand(0));
    if (!BO || !BO->hasNoSignedWrap()) return 0;
    unsigned opc = BO->getOpcode(); if (opc != Instruction::Add && opc != Instruction::Sub && opc != Instruction::Mul) return 0;
    bool anyExt = false;
    for (const Use &u : BO->operands()) {
      if (isa<ConstantInt>(u)) continue;
      auto *SE = dyn_cast<SExtInst>(u); if (!SE || SE->getOperand(0)->getType()->getIntegerBitWidth() != w) return 0;
      anyExt = true;
    }
    if (!anyExt) return 0;
    IL s; if (!attain(st, a, s)) return 0;
    I lo = sminW(w), hi = smaxW(w); bool over = false, all = true; I wit = 0;
    for (const Iv &i : s) {
      if (i.hi > hi) { if (!over) wit = std::max(i.lo, hi + 1); over = true; } else if (i.lo < lo) { if (!over) wit = std::min(i.hi, lo - 1); over = true; }
      if (!(i.lo > hi || i.hi < lo)) all = false;
    }
    if (!over) return 0;
    bool isConst = a.k == AV::CONST;
    std::string det = std::string("\"op\":\"") + BO->getOpcodeName() + " nsw i" + std::to_string(BO->getType()->getIntegerBitWidth()) + " on operands promoted from i" + std::to_string(w) +
                      ", converted back to i" + std::to_string(w) + "\",\"interpretation\":\"signed\",\"witness\":{\"result\":\"" + str(wit) + "\",\"min\":\"" + str(lo) + "\",\"max\":\"" + str(hi) +
                      "\"},\"every_value_overflows\":" + (all ? "true" : "false") + ",\"sources\":\"" + esc(origins(a, a)) + "\",\"input\":" + inputsAt(a, a);
    bool ev = signedUse(&T);
    // constants: the conversion changes the value on every execution.  input: potential here, promoted to must when
    // the converted value is used while an out-of-range value is still attainable (see consume()).
    report(T, std::string("narrow_signed_overflow") + (isConst ? "_const" : "_input"), (isConst && ev) ? "must" : "potential", det, isConst);
    if (isConst || !ev) return 0;
    std::vector<Piece> ps; if (!pieces(st, a, ps)) return 0;
    Pend pd{&T, "narrow_signed_overflow_input", det, IL(), false}; pd.narrow = true;
    I K = 0; IL cont;
    if (narrowChain(st, a, w, K, cont)) {
      // the whole chain since the input is judged on its mathematical value (c = c + 1; c = c - 1; is c)
      for (const Iv &i : cont) {
        I lo2 = std::max(i.lo, hi + 1 - K); if (lo2 <= i.hi) pd.W.push_back({lo2, i.hi});
        I hi2 = std::min(i.hi, lo - 1 - K); if (i.lo <= hi2) pd.W.push_back({i.lo, hi2});
      }
    } else for (const Piece &pc : ps) {  // symbol values whose (untruncated) result leaves the narrow type
      I lo2 = std::max(pc.lo, hi + 1 - pc.d); if (lo2 <= pc.hi) pd.W.push_back({lo2, pc.hi});
      I hi2 = std::min(pc.hi, lo - 1 - pc.d); if (pc.lo <= hi2) pd.W.push_back({pc.lo, hi2});
    }
    pd.W = norm(pd.W); if (pd.W.empty()) return 0;
    pendTab.push_back(pd); return pendTab.size();
  }

  // ------------------------------------------------------------ joins
  static void mergeDeps(std::vector<Dep> &a, const std::vector<Dep> &b) { for (const Dep &d : b) if (std::find(a.begin(), a.end(), d) == a.end()) a.push_back(d); }
  // Two states are alternative free worlds when they differ only in decisions of free forks.
  bool alternatives(const State &a, const State &b, std::set<int> &keys) const {
    if (a.P != b.P) return false;
    return exclusiveW(a.W, b.W, keys);
  }
  // uni: a and b are alternative free worlds (ctrlKeys = contradicting forks): attainable sets are united.
  // otherwise the result keeps only what holds in both.
  // A side that continues only if a call not known to return returns (State::stop, for a fork being joined)
  // contributes no attainable values: the symbol contents and differing values are taken from the other side
  // alone (side = 1: a, 2: b); if both sides are such, only what agrees is kept.
  State join2(State &a, State &b, bool uni, const std::set<int> &ctrlKeys) {
    State o;
    bool am = false, bm = false;
    // Decisions of the joined forks under which one of the sides changed memory in a way the state does not show:
    // unknown contents read later may be correlated with them.
    o.hid = a.hid; o.hid.insert(b.hid.begin(), b.hid.end());
    if (uni) {
      bool hidden = false;
      for (int k : ctrlKeys) if (a.dirty.count(k) || b.dirty.count(k)) hidden = true;
      if (hidden) for (int k : ctrlKeys) o.hid.insert(forkSym[k]);
    }
    if (uni) for (int k : ctrlKeys) { if (a.stop.count(k)) am = true; if (b.stop.count(k)) bm = true; }
    if (uni && am && bm) uni = false;
    int side = !uni ? 0 : am ? 2 : bm ? 1 : 0;
    o.escFloor = std::max(a.escFloor, b.escFloor);
    o.W = a.W; o.W.insert(b.W.begin(), b.W.end()); reduceW(o.W);
    o.repos = a.repos || b.repos; o.reads = a.reads || b.reads; o.wrote = a.wrote || b.wrote;
    {
      const std::set<int> &sa = side == 2 ? b.stop : a.stop, &sb = side == 1 ? a.stop : b.stop;
      std::set<int> open; for (const Leaf &l : o.W) for (const auto &x : l) open.insert(x.first);
      for (const std::set<int> *ss : {&sa, &sb}) for (int k : *ss) if (open.count(k)) o.stop.insert(k);
      for (const std::set<int> *ss : {&a.dirty, &b.dirty}) for (int k : *ss) if (open.count(k)) o.dirty.insert(k);
    }
    for (const auto &p : a.P) if (b.P.count(p)) o.P.insert(p);
    for (const auto &p : a.U) if (b.U.count(p)) o.U.insert(p);
    std::set<int> phis; if (uni) for (int k : ctrlKeys) phis.insert(forkSym[k]);
    std::vector<int> ctrl;
    for (auto &kv : a.syms) {
      auto jt = b.syms.find(kv.first);
      if (jt == b.syms.end()) { if (uni && side != 2) { o.syms[kv.first] = kv.second; if (!phis.count(kv.first)) ctrl.push_back(kv.first); } continue; }
      SymState ss = kv.second; mergeDeps(ss.deps, jt->second.deps);
      if (!(kv.second.c == jt->second.c)) {
        if (!uni) continue;
        if (side == 2) ss.c = jt->second.c;
        else if (side == 0) {
          IL x, y; if (!contentIL(kv.second.c, syminfo[kv.first].w, x) || !contentIL(jt->second.c, syminfo[kv.first].w, y)) continue;
          ss.c = ilc(ilUnion(x, y));
        }
        if (!phis.count(kv.first)) ctrl.push_back(kv.first);
      }
      o.syms[kv.first] = ss;
    }
    if (uni && side != 1) for (auto &kv : b.syms) if (!a.syms.count(kv.first)) { o.syms[kv.first] = kv.second; if (!phis.count(kv.first)) ctrl.push_back(kv.first); }
    bool phiOk = uni;
    for (int phi : phis) if ((side != 2 && !a.syms.count(phi)) || (side != 1 && !b.syms.count(phi))) { phiOk = false; o.syms.erase(phi); }
    std::vector<Dep> ctrlDeps;
    for (int phi : phis) ctrlDeps.push_back({phi, D_CTRL, o.syms.count(phi) ? o.syms[phi].c : Content(), IL()});
    for (int s : ctrl) for (const Dep &cd : ctrlDeps) if (cd.sym != s) o.syms[s].deps.push_back(cd);
    // objects
    std::set<int> ids; for (auto &kv : a.objs) ids.insert(kv.first); for (auto &kv : b.objs) ids.insert(kv.first);
    for (int id : ids) {
      ObjState x = a.objs.count(id) ? a.objs[id] : ObjState(), y = b.objs.count(id) ? b.objs[id] : ObjState(), r = x;
      r.escaped = x.escaped || y.escaped;
      if (!(x.beta == y.beta && x.cap == y.cap && x.boff == y.boff && x.lenSym == y.lenSym && x.unit == y.unit && x.conv == y.conv)) {
        // the content symbol can no longer be tracked: everything derived from the buffer dies with it
        if (x.beta >= 0 && x.beta == y.beta && x.cap == y.cap && x.boff == y.boff && x.lenSym == y.lenSym && x.unit == y.unit) r.conv = -2;  // converted on some paths only
        else if ((x.beta >= 0) != (y.beta >= 0)) {
          // input content on some paths only: keep its symbol so that any later inspection of the buffer depends on it
          bool esc = r.escaped; r = x.beta >= 0 ? x : y; r.escaped = esc; r.conv = -2;
        } else {
          if (x.beta >= 0) poison(o, x.beta);
          if (y.beta >= 0) poison(o, y.beta);
          r.beta = -1; r.lenSym = -1; r.conv = -1;
        }
      }
      o.objs[id] = r;
    }
    std::vector<std::pair<std::pair<AV, AV>, AV>> memo;
    auto pairAV = [&](const AV *x, const AV *y) -> AV {
      if (x && y && *x == *y) return *x;
      std::vector<int> d; if (x) addDeps(d, *x); if (y) addDeps(d, *y);
      if (x && x->k == AV::PTR) escape(o, x->obj);
      if (y && y->k == AV::PTR) escape(o, y->obj);
      // The two worlds hold different values (or only one of them holds a tracked value): which one is seen depends
      // on the decisions being joined, whatever the type of the value (pointer, unknown, missing cell).  A later
      // branch on the merged value is therefore a branch on the fork's symbols.
      if (uni) d.insert(d.end(), phis.begin(), phis.end());
      AV r = topD(d); r.det = (x && x->k == AV::TOP && x->det) || (y && y->k == AV::TOP && y->det);
      if (!uni || !phiOk || !x || !y) return r;
      if (side) {
        // only one side contributes values: its value stands for the executions that are known to continue
        const AV *v = side == 1 ? x : y; State &src = side == 1 ? a : b;
        if (v->w > 64) return r;
        if (v->k == AV::SYM) return o.syms.count(v->sym) ? *v : r;
        if (v->k != AV::CONST) return r;
        for (auto &m : memo) if (m.first.first == *x && m.first.second == *y) return m.second;
        IL sv; if (!attain(src, *v, sv)) return r;
        std::vector<Dep> deps = ctrlDeps;
        int id = newSym(o, v->w, ilc(sv), deps, "constant on the continuing path"); syminfo[id].sgn = S_RAW;
        AV nv = symAV(id); memo.push_back({{*x, *y}, nv}); return nv;
      }
      if ((x->k != AV::CONST && x->k != AV::SYM) || (y->k != AV::CONST && y->k != AV::SYM) || x->w != y->w || x->w > 64) return r;
      for (auto &m : memo) if (m.first.first == *x && m.first.second == *y) return m.second;
      IL sx, sy; if (!attain(a, *x, sx) || !attain(b, *y, sy)) return r;
      std::vector<Dep> deps; std::string origin; unsigned line = 0; int from = -1;
      for (const AV *v : {x, y}) if (v->k == AV::SYM) {
        auto it = o.syms.find(v->sym); if (it == o.syms.end()) return r;
        deps.push_back({v->sym, D_PARENT, it->second.c, IL()});
        if (origin.empty()) { origin = syminfo[v->sym].origin; line = syminfo[v->sym].line; from = v->sym; }
      }
      for (const Dep &cd : ctrlDeps) deps.push_back(cd);
      int id = newSym(o, x->w, ilc(ilUnion(sx, sy)), deps, origin); syminfo[id].line = line;
      if (from >= 0) { syminfo[id].file = syminfo[from].file; syminfo[id].col = syminfo[from].col; }
      {  // sanitizer provenance: the guards of the operands, and their values without those guards
        IL rx, ry; useC0 = true; bool rok = attain(a, *x, rx) && attain(b, *y, ry); useC0 = false;
        if (rok) { Content rc = ilc(ilUnion(rx, ry)); if (!(rc == o.syms[id].c)) { o.syms[id].relax = rc; o.syms[id].hasRelax = true; } }
        for (const std::pair<const AV *, const State *> &vs : {std::make_pair(x, &a), std::make_pair(y, &b)})
          if (vs.first->k == AV::SYM) { auto it = vs.second->ref.find(vs.first->sym); if (it != vs.second->ref.end()) for (int l : it->second) addRef(o, id, l); }
      }
      { int sg = -1; for (const AV *v : {x, y}) if (v->k == AV::SYM) { int t = syminfo[v->sym].sgn; sg = sg < 0 ? t : (sg == t ? sg : S_RAW); if (syminfo[v->sym].mixed) syminfo[id].mixed = true; } syminfo[id].sgn = sg < 0 ? S_RAW : sg; }
      AV nv = symAV(id); memo.push_back({{*x, *y}, nv}); return nv;
    };
    for (auto &kv : a.mem) {
      auto jt = b.mem.find(kv.first);
      if (jt != b.mem.end() && jt->second.size == kv.second.size) o.mem[kv.first] = Cell{pairAV(&kv.second.v, &jt->second.v), kv.second.size};
      else { AV t = pairAV(&kv.second.v, nullptr); if (jt != b.mem.end()) { bool dt = t.det || (jt->second.v.k == AV::TOP && jt->second.v.det); std::vector<int> td = t.deps; addDeps(td, jt->second.v); t = topD(td); t.det = dt; escapeAV(o, jt->second.v); } o.mem[kv.first] = Cell{t, kv.second.size}; }
    }
    for (auto &kv : b.mem) if (!a.mem.count(kv.first)) o.mem[kv.first] = Cell{pairAV(nullptr, &kv.second.v), kv.second.size};
    for (auto &kv : a.regs) { auto jt = b.regs.find(kv.first); if (jt != b.regs.end()) o.regs[kv.first] = pairAV(&kv.second, &jt->second); }
    // cells of different shape that overlap each other cannot both be kept
    for (auto it = o.mem.begin(); it != o.mem.end();) {
      auto nx = std::next(it);
      if (nx != o.mem.end() && nx->first.first == it->first.first && it->first.second + (int64_t)it->second.size > nx->first.second) {
        std::vector<int> d = depsOf(it->second.v); addDeps(d, nx->second.v);
        escapeAV(o, it->second.v); escapeAV(o, nx->second.v);
        for (int s : d) poison(o, s);
        o.mem.erase(nx); it = o.mem.erase(it);
      } else ++it;
    }
    // pointers stored in escaped objects escape their targets
    for (bool again = true; again;) {
      again = false;
      for (auto &kv : o.mem) if (kv.second.v.k == AV::PTR && escaped(o, kv.first.first) && !escaped(o, kv.second.v.obj)) { escape(o, kv.second.v.obj); again = true; }
    }
    for (const State *x : {&a, &b}) for (const auto &kv : x->ref) if (o.syms.count(kv.first)) for (int l : kv.second) addRef(o, kv.first, l);
    return o;
  }
  State joinAll(std::vector<State> &v) {
    for (bool again = true; again && v.size() > 1;) {
      again = false;
      for (size_t i = 0; i < v.size() && !again; ++i) for (size_t j = i + 1; j < v.size() && !again; ++j) {
        std::set<int> keys; if (!alternatives(v[i], v[j], keys)) continue;
        State s = join2(v[i], v[j], true, keys);
        v.erase(v.begin() + j); v[i] = std::move(s); again = true;
      }
    }
    State r = std::move(v[0]);
    for (size_t i = 1; i < v.size(); ++i) r = join2(r, v[i], false, std::set<int>());
    return r;
  }

  // ------------------------------------------------------------ calls
  // Modelled library functions: recognised by exact name AND prototype.  Signature: <return>:<parameters>[.]
  // v void, i i32, l i64, h i16, c i8, p pointer, d double, f float, e long double, z size_t (pointer-sized integer),
  // L long, n any integer (platform-dependent typedefs: wchar_t, SOCKET, time_t), '.' variadic; alternatives are
  // separated by '|'; '*' accepts any type (Itanium-mangled names, which encode their parameter types).  A
  // declaration that does not match is an ordinary unknown function (it may not return and may have any effect).
  // Parameters of class z are sizes: a wrapped value passed there is wrong whatever the intent (see consume()).
  void initApi() {
    static const ApiDef defs[] = {
      // value-inspecting functions: the result is a function of the arguments (and of the memory they point to)
      {"strlen wcslen", A_PURE, "z:p", true}, {"strcmp strcasecmp wcscmp", A_PURE, "i:pp", true},
      {"strncmp memcmp strncasecmp wcsncmp", A_PURE, "i:ppz", true}, {"strchr strrchr", A_PURE, "p:pi", true}, {"wcschr", A_PURE, "p:pn", true},
      {"strstr strpbrk", A_PURE, "p:pp", true}, {"strspn strcspn", A_PURE, "z:pp", true}, {"strnlen", A_PURE, "z:pz", true},
      {"isdigit isxdigit isalpha isalnum isspace isupper islower isprint ispunct iscntrl isgraph tolower toupper", A_PURE, "i:i", true},
      {"iswxdigit iswdigit iswspace iswalpha", A_PURE, "i:n", true},
      {"abs", A_PURE, "i:i", true}, {"labs", A_PURE, "L:L", true}, {"llabs imaxabs", A_PURE, "l:l", true},
      {"sqrt floor ceil fabs log log10 log2 exp sin cos tan atan round trunc", A_PURE, "d:d", true}, {"pow atan2 fmod", A_PURE, "d:dd", true},
      {"sqrtf fabsf", A_PURE, "f:f", true}, {"powf", A_PURE, "f:ff", true}, {"sqrtl", A_PURE, "e:e", true}, {"lround", A_PURE, "L:d", true},
      {"htons ntohs", A_PURE, "h:h", true}, {"htonl ntohl", A_PURE, "i:i", true},
      // output and other functions that return and do not write program memory
      {"inet_addr", A_PURE, "i:p", false}, {"printf wprintf", A_PURE, "i:p.", false}, {"fprintf fwprintf", A_PURE, "i:pp.", false},
      {"puts fflush fileno fclose remove unlink", A_PURE, "i:p", false}, {"fputs vprintf", A_PURE, "i:pp", false}, {"putchar sleep usleep alarm isatty", A_PURE, "i:i", false},
      {"putc fputc", A_PURE, "i:ip", false}, {"fwrite", A_PURE, "z:pzzp", false}, {"perror clearerr", A_PURE, "v:p", false}, {"vfprintf", A_PURE, "i:ppp", false},
      {"srand srandom", A_PURE, "v:i", false}, {"getenv", A_PURE, "p:p", false}, {"strerror", A_PURE, "p:i", false},
      {"__ctype_b_loc __ctype_tolower_loc __ctype_toupper_loc __errno_location", A_PURE, "p:", false}, {"fopen", A_PURE, "p:pp", false},
      {"clock", A_PURE, "L:", false}, {"getpid", A_PURE, "i:", false}, {"__cxa_atexit", A_PURE, "i:ppp", false}, {"__cxa_begin_catch", A_PURE, "p:p", false},
      {"__cxa_end_catch", A_PURE, "v:", false}, {"__cxa_allocate_exception", A_PURE, "p:z", false}, {"__cxa_free_exception", A_PURE, "v:p", false},
      {"_ZNSt8ios_base4InitC1Ev _ZNSt8ios_base4InitD1Ev", A_PURE, "*", false}, {"atexit", A_PURE, "i:p", false}, {"signal", A_PURE, "p:ip", false},
      {"send", A_PURE, "z:ipzi|i:npii", false}, {"write", A_PURE, "z:ipz|i:ipi", false}, {"ftell", A_PURE, "L:p", false}, {"setlocale", A_PURE, "p:ip", false},
      // after these the next read may return bytes that were read (and checked) before: input independence (A1) is void
      {"rewind", A_REPOS, "v:p", false}, {"fseek", A_REPOS, "i:pLi", false}, {"fseeko", A_REPOS, "i:pli", false}, {"fsetpos", A_REPOS, "i:pp", false},
      {"lseek", A_REPOS, "l:ili|L:iLi", false}, {"ungetc", A_REPOS, "i:ip", false}, {"ungetwc", A_REPOS, "n:np", false},
      {"err", A_ERR, "v:ip.", false}, {"verr", A_ERR, "v:ipp", false},                           // BSD err(3): does not return
      {"error", A_ERROR, "v:iip.", false}, {"error_at_line", A_ERROR, "v:iipip.", false},      // GNU error(3): exits iff status != 0
      {"exit _exit _Exit quick_exit", A_NORET, "v:i", false}, {"abort __cxa_rethrow __stack_chk_fail __cxa_bad_cast __cxa_bad_typeid __cxa_pure_virtual", A_NORET, "v:", false},
      {"__assert_fail", A_NORET, "v:ppip", false}, {"__cxa_throw", A_NORET, "v:ppp", false}, {"_ZSt9terminatev", A_NORET, "*", false}, {"longjmp siglongjmp", A_NORET, "v:pi", false},
      {"pthread_exit _Unwind_Resume __cxa_call_unexpected", A_NORET, "v:p", false}, {"errx", A_NORET, "v:ip.", false}, {"verrx", A_NORET, "v:ipp", false},
      {"malloc valloc", A_ALLOC, "p:z", false}, {"calloc aligned_alloc", A_ALLOC, "p:zz", false}, {"realloc strndup", A_ALLOC, "p:pz", false}, {"strdup", A_ALLOC, "p:p", false},
      {"_ZnwmRKSt9nothrow_t _ZnamRKSt9nothrow_t", A_ALLOC, "*", false}, {"_Znwm _Znam _Znwj _Znaj", A_ALLOCNN, "*", false},
      {"free cfree", A_FREE, "v:p", false}, {"_ZdlPv _ZdaPv _ZdlPvm _ZdaPvm", A_FREE, "*", false},
      // std::allocator<char>/<wchar_t> constructors and destructor (explicitly instantiated in libstdc++): stateless, no effect
      {"_ZNSaIcEC1Ev _ZNSaIcEC2Ev _ZNSaIcEC1ERKS_ _ZNSaIcEC2ERKS_ _ZNSaIcED1Ev _ZNSaIcED2Ev _ZNSaIwEC1Ev _ZNSaIwEC2Ev _ZNSaIwEC1ERKS_ _ZNSaIwEC2ERKS_ _ZNSaIwED1Ev _ZNSaIwED2Ev", A_FREE, "*", false},
      // write through their first argument
      {"strcpy strcat wcscpy wcscat stpcpy", A_WRITE0, "p:pp", false}, {"strncpy strncat memcpy memmove wcsncpy wcsncat wmemcpy __strcpy_chk __strcat_chk", A_WRITE0, "p:ppz", false},
      {"memset", A_WRITE0, "p:piz", false}, {"wmemset", A_WRITE0, "p:pnz", false}, {"sprintf", A_WRITE0, "i:pp.", false}, {"snprintf swprintf", A_WRITE0, "i:pzp.", false},
      {"vsprintf", A_WRITE0, "i:ppp", false}, {"vsnprintf", A_WRITE0, "i:pzpp", false}, {"bzero", A_WRITE0, "v:pz", false},
      {"__memcpy_chk __memmove_chk __strncpy_chk", A_WRITE0, "p:ppzz", false}, {"__memset_chk", A_WRITE0, "p:pizz", false}, {"__sprintf_chk", A_WRITE0, "i:pizp.", false},
      {"__snprintf_chk", A_WRITE0, "i:pzizp.", false}, {"strftime", A_WRITE0, "z:pzpp", false}, {"gets", A_WRITE0, "p:p", false},
      // may write through every pointer argument
      {"sscanf __isoc99_sscanf swscanf __isoc99_swscanf", A_WRITEALL, "i:pp.", false}, {"select", A_WRITEALL, "i:ipppp", false}, {"poll", A_WRITEALL, "i:pLi", false},
      {"getsockname getpeername", A_WRITEALL, "i:npp", false}, {"recvfrom", A_WRITEALL, "z:ipzipp|i:npiipp", false}, {"stat lstat gettimeofday", A_WRITEALL, "i:pp", false},
      {"fstat", A_WRITEALL, "i:ip", false}, {"localtime_r gmtime_r strtok", A_WRITEALL, "p:pp", false}, {"getline", A_WRITEALL, "z:ppp", false}, {"fgetws", A_WRITEALL, "p:pip", false},
      {"wcstombs mbstowcs", A_WRITEALL, "z:ppz", false}, {"strtod", A_WRITEALL, "d:pp", false}, {"strtof", A_WRITEALL, "f:pp", false}, {"pthread_join", A_WRITEALL, "i:Lp", false},
      {"pipe", A_WRITEALL, "i:p", false},
      // input
      {"rand", A_RAND, "i:", false}, {"random lrand48", A_RANDL, "L:", false},
      {"fscanf __isoc99_fscanf", A_FSCANF, "i:pp.", false}, {"scanf __isoc99_scanf", A_SCANF, "i:p.", false}, {"fgets fgets_unlocked", A_FGETS, "p:pip", false},
      {"recv", A_RECV, "z:ipzi", false}, {"read", A_RECV, "z:ipz", false}, {"fread fread_unlocked", A_FREAD, "z:pzzp", false},
      {"getc fgetc _IO_getc getc_unlocked fgetc_unlocked", A_GETC, "i:p", false}, {"getchar getchar_unlocked", A_GETC, "i:", false},
      {"atoi", A_ATOI, "i:p", false}, {"atol", A_ATOL, "L:p", false}, {"atoll", A_ATOL, "l:p", false},
      {"strtol strtoul __isoc23_strtol __isoc23_strtoul", A_STRTOL, "L:ppi", false}, {"strtoll strtoull strtoimax strtoumax __isoc23_strtoll __isoc23_strtoull", A_STRTOL, "l:ppi", false},
      {"socket", A_FDNEW, "i:iii", false}, {"accept", A_ACCEPT, "i:ipp", false},
      {"connect bind", A_STATUS, "i:ipi", false}, {"listen shutdown", A_STATUS, "i:ii", false}, {"close", A_STATUS, "i:i", false}, {"setsockopt", A_STATUS, "i:iiipi", false},
      {"time", A_TIME, "n:p", false},
      {"_ZNSt8__detail15_List_node_base7_M_hookEPS0_", A_LISTHOOK, "*", false},  // std::__detail::_List_node_base::_M_hook(_List_node_base*)
      {"feof ferror feof_unlocked ferror_unlocked", A_STREAMSTATE, "i:p", false},
    };
    for (const ApiDef &d : defs) {
      StringRef rest(d.names);
      while (!rest.empty()) { auto pr = rest.split(' '); apiTab[pr.first.str()] = &d; rest = pr.second; }
    }
    for (const char *n : {"fopen", "fopen64", "freopen", "fdopen", "open", "open64", "openat", "popen", "dup", "dup2"}) reopen.insert(n);
    // streams and descriptors whose bytes were produced by the program itself: reads are not independent input afterwards
    for (const char *n : {"tmpfile", "tmpfile64", "fmemopen", "open_memstream", "pipe", "pipe2", "socketpair", "mkstemp", "mkostemp", "memfd_create"}) selfFed.insert(n);
  }
  bool tyIs(Type *t, char c) const {
    unsigned pw = DL.getPointerSizeInBits(0);
    switch (c) {
    case 'v': return t->isVoidTy();
    case 'i': return t->isIntegerTy(32);
    case 'l': return t->isIntegerTy(64);
    case 'h': return t->isIntegerTy(16);
    case 'c': return t->isIntegerTy(8);
    case 'p': return t->isPointerTy();
    case 'd': return t->isDoubleTy();
    case 'f': return t->isFloatTy();
    case 'e': return t->isX86_FP80Ty() || t->isFP128Ty();
    case 'z': return t->isIntegerTy(pw);
    case 'L': return t->isIntegerTy(longBits);
    case 'n': return t->isIntegerTy() && t->getIntegerBitWidth() >= 8 && t->getIntegerBitWidth() <= 64;
    default: return false;
    }
  }
  // the modelled function this declaration is (by exact name and prototype), or null; sizeMask: parameters that are sizes
  const ApiDef *apiOf(const Function &F, uint64_t *sizeMask = nullptr) {
    auto ct = apiCache.find(&F);
    if (ct == apiCache.end()) {
      std::pair<const ApiDef *, uint64_t> res{nullptr, 0};
      auto it = apiTab.find(F.getName().str());
      if (it != apiTab.end()) {
        const FunctionType *FT = F.getFunctionType(); StringRef rest(it->second->sig);
        while (!rest.empty() && !res.first) {
          auto pr = rest.split('|'); StringRef alt = pr.first; rest = pr.second;
          if (alt == "*") { res.first = it->second; break; }
          if (alt.size() < 2 || alt[1] != ':' || !tyIs(FT->getReturnType(), alt[0])) continue;
          StringRef ps = alt.substr(2); bool var = ps.endswith("."); if (var) ps = ps.drop_back();
          if (FT->isVarArg() != var || FT->getNumParams() != ps.size()) continue;
          bool ok = true; uint64_t mask = 0;
          for (unsigned i = 0; i < ps.size() && ok; ++i) { ok = tyIs(FT->getParamType(i), ps[i]); if (ps[i] == 'z' && i < 64) mask |= 1ULL << i; }
          if (ok) { res.first = it->second; res.second = mask; }
        }
        if (res.first) {
          // lengths and offsets that are not of type size_t
          if (res.first->kind == A_FGETS) res.second |= 2;
          if (res.first->kind == A_REPOS && FT->getNumParams() == 3) res.second |= 2;
        } else mismatched.insert(F.getName().str() + " " + typeStr(FT));
      }
      ct = apiCache.insert({&F, res}).first;
    }
    if (sizeMask) *sizeMask = ct->second.second;
    return ct->second.first;
  }
  static std::string typeStr(const Type *T) { std::string str_; raw_string_ostream os(str_); T->print(os); return os.str(); }

  void pureResult(State &st, const CallBase &CB, const std::vector<AV> &args) {
    std::vector<int> d;
    bool unknownPtr = false;
    for (unsigned i = 0; i < args.size(); ++i) {
      const AV &a = args[i]; addDeps(d, a);
      if (a.k == AV::PTR && objinfo[a.obj].kind != O_FUNC) { std::vector<int> c = contentDeps(st, a.obj); d.insert(d.end(), c.begin(), c.end()); }
      else if (a.k != AV::CONST && a.k != AV::PTR && i < CB.arg_size() && CB.getArgOperand(i)->getType()->isPointerTy()) unknownPtr = true;
    }
    if (unknownPtr) { std::vector<int> c = escapedDeps(st); d.insert(d.end(), c.begin(), c.end()); }
    if (CB.getType()->isVoidTy()) return;
    bool anyPtr = false;  // the callee can read memory (or stream state) through a pointer argument
    for (unsigned i = 0; i < CB.arg_size(); ++i) if (CB.getArgOperand(i)->getType()->isPointerTy()) anyPtr = true;
    if (anyPtr) d.insert(d.end(), st.hid.begin(), st.hid.end());
    AV r = topD(d); r.det = r.deps.empty() && constArg(CB, args);
    st.regs[&CB] = r;
  }
  // a call result that may be a fixed function of compile-time constant (integer) arguments
  bool constArg(const CallBase &CB, const std::vector<AV> &args) const {
    for (unsigned i = 0; i < args.size() && i < CB.arg_size(); ++i)
      if (!CB.getArgOperand(i)->getType()->isPointerTy() && isDet(args[i])) return true;
    return false;
  }
  void note(const char *what, const Value *V = nullptr) {
    if (!trace) return;
    errs() << "  [" << (stack.empty() ? "?" : stack.back()->getName()) << ":" << curLine << "] " << what;
    if (V) { errs() << " "; if (V->hasName()) errs() << V->getName(); else V->print(errs()); }
    errs() << "\n";
  }
  // The call may not return (error handlers are ordinary functions).  If its execution depended on a decision of
  // a free fork, the worlds of this state must not contribute attainable values where they meet other worlds.
  void markStop(State &st) {
    for (const Leaf &l : st.W) for (const auto &x : l) st.stop.insert(x.first);
  }
  void unknownCall(State &st, const CallBase &CB, const std::vector<AV> &args) {
    note("unknown call", CB.getCalledOperand()->stripPointerCasts());
    for (const AV &a : args) consume(st, a, false);  // before the mark: the argument is used whether or not the callee returns
    markStop(st);
    for (const AV &a : args) { poisonDeps(st, a); escapeAV(st, a); }
    poisonDeps(st, get(st, CB.getCalledOperand()));
    havoc(st);
    if (!CB.getType()->isVoidTy()) { AV r = hidTop(st, {}); r.det = constArg(CB, args); st.regs[&CB] = r; }
  }
  void writeThrough(State &st, const AV &p) {  // a modelled API overwrote the pointee with unknown data
    if (p.k == AV::PTR) { if (objinfo[p.obj].kind != O_FUNC) eraseObj(st, p.obj); for (int s : std::vector<int>(p.deps)) poison(st, s); }
    else if (p.k != AV::CONST) { poisonDeps(st, p); havoc(st); }
  }
  void inputBuffer(State &st, const AV &buf, int64_t cap, int retSym, IL retOk, int lenSym, int64_t unit, const std::string &origin) {
    writeThrough(st, buf);
    if (buf.k != AV::PTR || !buf.offKnown || cap <= 0 || objinfo[buf.obj].kind == O_FUNC) return;
    std::vector<Dep> deps; deps.push_back({retSym, D_NEEDS, Content(), retOk});
    int beta = newSym(st, 8, ivc(0, 0), deps, origin);
    ObjState &os = st.objs[buf.obj]; os.beta = beta; os.cap = cap; os.boff = buf.off; os.lenSym = lenSym; os.unit = unit; os.text = false; os.conv = -1;
  }
  void scanfModel(State &st, const CallBase &CB, const std::vector<AV> &args, unsigned fmtIdx, const std::string &fname) {
    StringRef fmt; unsigned next = fmtIdx + 1;
    if (!getConstantStringInfo(CB.getArgOperand(fmtIdx), fmt)) { for (unsigned i = next; i < args.size(); ++i) writeThrough(st, args[i]); if (!CB.getType()->isVoidTy()) st.regs[&CB] = top(); return; }
    struct Conv { unsigned arg; unsigned bytes; int sgn; unsigned count; };  // bytes == 0: not an unbounded integer conversion; count: assignments counted once this one is done
    std::vector<Conv> convs; unsigned counted = 0;
    for (size_t i = 0; i < fmt.size(); ++i) {
      if (fmt[i] != '%') continue;
      ++i; if (i < fmt.size() && fmt[i] == '%') continue;
      bool sup = false, width = false; if (i < fmt.size() && fmt[i] == '*') { sup = true; ++i; }
      while (i < fmt.size() && isdigit((unsigned char)fmt[i])) { width = true; ++i; }
      unsigned bytes = 4;
      while (i < fmt.size() && strchr("hlLjztq", fmt[i])) {
        if (fmt[i] == 'h') bytes = bytes == 2 ? 1 : 2; else if (fmt[i] == 'L') bytes = 0; else bytes = 8;
        ++i;
      }
      if (i >= fmt.size()) break;
      char c = fmt[i];
      if (c == '[') { while (i < fmt.size() && fmt[i] != ']') ++i; bytes = 0; }
      else if (strchr("diuxXo", c)) { if (width) bytes = 0; }
      else if (c == 'c') { bytes = (bytes == 4 && !width) ? 1 : 0; }
      else bytes = 0;
      if (sup) continue;        // suppressed: no argument, not counted
      if (c != 'n') ++counted;  // %n stores a count through its argument but is not counted in the return value
      convs.push_back({next++, bytes, (c == 'd' || c == 'i') ? S_SIGNED : c == 'c' ? S_RAW : S_UNSIGNED, counted});
    }
    unsigned n = counted;
    int r = newSym(st, 32, ivc(-1, n), {}, "return value of " + fname); ioSyms.push_back(r); syminfo[r].sgn = S_SIGNED;
    for (unsigned j = 0; j < convs.size(); ++j) {
      if (convs[j].arg >= args.size()) break;
      const AV &p = args[convs[j].arg]; unsigned b = convs[j].bytes;
      if (b == 0 || p.k != AV::PTR || !p.offKnown) { writeThrough(st, p); continue; }
      std::vector<Dep> deps; deps.push_back({r, D_NEEDS, Content(), IL{{(I)convs[j].count, (I)n}}});
      int s = newSym(st, b * 8, ivc(sminW(b * 8), smaxW(b * 8)), deps, fname + " conversion " + std::to_string(j + 1) + " of \"" + fmt.str() + "\"");
      syminfo[s].sgn = convs[j].sgn;
      store(st, p, symAV(s), b);
    }
    for (unsigned i = next; i < args.size(); ++i) writeThrough(st, args[i]);
    st.regs[&CB] = symAV(r);
  }
  // returns false when the call does not return
  bool apiCall(State &st, const CallBase &CB, const Function &F, ApiKind kind, const std::vector<AV> &args) {
    Type *rt = CB.getType(); std::string name = F.getName().str();
    auto intRet = [&](unsigned w) { return rt->isIntegerTy(w); };
    auto isC = [&](unsigned i) { return i < args.size() && args[i].k == AV::CONST; };
    if (kind == A_GETC || kind == A_FGETS || kind == A_FREAD || kind == A_RECV || kind == A_FSCANF || kind == A_SCANF) st.reads = true;
    if (st.repos) {  // not a source of independent input any more: the API only overwrites its destinations
      int from = -1, to = -1;
      switch (kind) {
      case A_GETC: from = 0; to = 0; break;
      case A_FGETS: case A_FREAD: from = 0; to = 1; break;
      case A_RECV: from = 1; to = 2; break;
      case A_FSCANF: from = 2; to = (int)args.size(); break;
      case A_SCANF: from = 1; to = (int)args.size(); break;
      default: break;
      }
      if (from >= 0) {
        // The bytes delivered now may be bytes delivered (or written by the program) before: a check of the new
        // data is a check of the old.  Everything read as unknown from now on (the destinations are erased, so
        // their contents are unknown loads) and the result of this call depend on every earlier stream read.
        for (int x : ioSyms) if (st.syms.count(x)) st.hid.insert(x);
        for (int i = from; i < to && i < (int)args.size(); ++i) writeThrough(st, args[i]);
        // fread / recv / read return a count and fgets returns null only at end of input: these depend on how much
        // input there is, not on what it contains; getc returns the data and the scanf family counts what parsed.
        bool countOnly = kind == A_FREAD || kind == A_RECV || kind == A_FGETS;
        if (!rt->isVoidTy()) st.regs[&CB] = countOnly ? top() : hidTop(st, {});
        return true;
      }
    }
    switch (kind) {
    case A_NORET: return false;
    case A_REPOS: {
      // ungetc / rewind always return to bytes already delivered.  A seek does so unless it only skips forward
      // (SEEK_CUR, constant offset >= 0), goes to an offset chosen freely by the input (an unchecked input value),
      // is relative to the end of the stream, or happens before anything was read in this context.
      bool back = true, pushed = name == "ungetc" || name == "ungetwc";  // a pushed-back character constrains the next read whoever read it
      if (name == "fseek" || name == "fseeko" || name == "lseek") {
        if (args.size() != 3) break;
        const AV &off = args[1], &wh = args[2];
        bool freeOff = off.k == AV::SYM && valid(st, off.sym) && st.syms.at(off.sym).c == st.syms.at(off.sym).c0;
        if (wh.k == AV::CONST && wh.c == 1 /* SEEK_CUR */ && ((off.k == AV::CONST && off.c >= 0) || freeOff)) back = false;
        else if (wh.k == AV::CONST && wh.c == 0 /* SEEK_SET */ && freeOff) back = false;
        else if (wh.k == AV::CONST && wh.c == 2 /* SEEK_END */ && (off.k == AV::CONST || freeOff)) back = false;
      }
      if (back && (st.reads || st.wrote || pushed)) { if (!st.repos) note("input repositioned: later reads are not independent input"); st.repos = true; }
      pureResult(st, CB, args); return true;
    }
    case A_ERR:
      if (rt->isVoidTy() && args.size() >= 2 && CB.getArgOperand(0)->getType()->isIntegerTy(32) && CB.getArgOperand(1)->getType()->isPointerTy()) return false;
      break;
    case A_ERROR:
      if (rt->isVoidTy() && args.size() >= 3 && CB.getArgOperand(0)->getType()->isIntegerTy(32) && CB.getArgOperand(1)->getType()->isIntegerTy(32) && args[0].k == AV::CONST) {
        if (args[0].c != 0) return false;
        pureResult(st, CB, args); return true;  // status 0: prints and returns
      }
      break;
    case A_PURE:
      if ((name == "abs" || name == "labs" || name == "llabs" || name == "imaxabs") && args.size() == 1 && args[0].k == AV::CONST && rt->isIntegerTy(args[0].w) && args[0].c != sminW(args[0].w)) {
        st.regs[&CB] = cst(args[0].c < 0 ? -args[0].c : args[0].c, args[0].w); return true;
      }
      pureResult(st, CB, args); return true;
    case A_FREE: return true;
    case A_ALLOC: case A_ALLOCNN: {
      for (const AV &a : args) escapeAV(st, a);
      // An allocation the program continues after has succeeded only for a size of at most PTRDIFF_MAX; the worlds
      // in which it was asked for more (and failed or threw) are not followed.
      if (name != "strdup" && name != "strndup") {
        I lim = P2(63) - 1; std::vector<const AV *> sz; int loc = sanOf(&CB, "the allocation succeeded (size at most PTRDIFF_MAX)");
        for (unsigned i = (name == "realloc" ? 1 : 0); i < args.size() && i < CB.arg_size(); ++i)
          if (CB.getArgOperand(i)->getType()->isIntegerTy(64)) sz.push_back(&args[i]);
        if (sz.size() == 1) refineView(st, *sz[0], 0, lim, loc);
        else if (sz.size() == 2) {
          if (sz[0]->k == AV::CONST && sz[0]->c > 0) refineView(st, *sz[1], 0, lim / sz[0]->c, loc);
          else if (sz[1]->k == AV::CONST && sz[1]->c > 0) refineView(st, *sz[0], 0, lim / sz[1]->c, loc);
          else { refineView(st, *sz[0], 0, P2(31) - 1, loc); refineView(st, *sz[1], 0, P2(31) - 1, loc); }
        }
      }
      if (name == "realloc" || name == "strdup" || name == "strndup") { pureResult(st, CB, args); st.regs[&CB] = top(); return true; }
      int o = newObj(O_HEAP, &CB, kind == A_ALLOCNN); st.regs[&CB] = ptrAV(o); return true;
    }
    case A_WRITE0: case A_WRITEALL: {
      std::vector<int> d; for (const AV &a : args) { addDeps(d, a); if (a.k == AV::PTR && objinfo[a.obj].kind != O_FUNC) { std::vector<int> c = contentDeps(st, a.obj); d.insert(d.end(), c.begin(), c.end()); } }
      for (int s : d) poison(st, s);
      for (unsigned i = 0; i < args.size(); ++i) if (kind == A_WRITEALL || i == 0) writeThrough(st, args[i]);
      if (!rt->isVoidTy()) st.regs[&CB] = hidTop(st, {});
      return true;
    }
    case A_RAND: case A_RANDL: {
      unsigned w = kind == A_RAND ? 32 : 64;
      if (!args.empty() || !intRet(w)) break;
      int g = newSym(st, w, ivc(0, P2(randMax) - 1), {}, name + "()"); syminfo[g].sgn = S_SIGNED;
      st.regs[&CB] = symAV(g); return true;
    }
    case A_FSCANF: if (args.size() < 2 || !intRet(32)) break; scanfModel(st, CB, args, 1, name); return true;
    case A_SCANF: if (args.size() < 1 || !intRet(32)) break; scanfModel(st, CB, args, 0, name); return true;
    case A_FGETS: {
      if (args.size() != 3 || !rt->isPointerTy()) break;
      if (!isC(1) || args[1].c < 2 || args[0].k != AV::PTR) { writeThrough(st, args[0]); st.regs[&CB] = top(); return true; }
      int rho = newSym(st, 64, ivc(0, 1), {}, "fgets() result"); ioSyms.push_back(rho);
      inputBuffer(st, args[0], (int64_t)args[1].c - 1, rho, IL{{1, 1}}, -1, 1, "bytes read by fgets()");
      if (args[0].k == AV::PTR && st.objs.count(args[0].obj) && st.objs[args[0].obj].beta >= 0) st.objs[args[0].obj].text = true;
      st.regs[&CB] = symAV(rho); return true;
    }
    case A_RECV: {
      if (args.size() < 3 || !intRet(64)) break;
      if (!isC(2) || args[2].c < 1 || args[2].c > P2(40) || args[1].k != AV::PTR) { writeThrough(st, args[1]); st.regs[&CB] = top(); return true; }
      int r = newSym(st, 64, ivc(-1, args[2].c), {}, "return value of " + name + "()"); ioSyms.push_back(r); syminfo[r].sgn = S_SIGNED;
      inputBuffer(st, args[1], (int64_t)args[2].c, r, IL{{1, args[2].c}}, r, 1, "bytes read by " + name + "()");
      // recv with MSG_PEEK (or unknown flags) leaves the bytes in the queue: the next read repeats them
      if (name == "recv" && !(args.size() == 4 && args[3].k == AV::CONST && (args[3].c & 2) == 0)) st.repos = true;
      st.regs[&CB] = symAV(r); return true;
    }
    case A_FREAD: {
      if (args.size() != 4 || !intRet(64)) break;
      if (!isC(1) || !isC(2) || args[1].c < 1 || args[2].c < 1 || mulSat(args[1].c, args[2].c) > P2(40) || args[0].k != AV::PTR) { writeThrough(st, args[0]); st.regs[&CB] = top(); return true; }
      int r = newSym(st, 64, ivc(0, args[2].c), {}, "return value of fread()"); ioSyms.push_back(r);
      inputBuffer(st, args[0], (int64_t)(args[1].c * args[2].c), r, IL{{1, args[2].c}}, r, (int64_t)args[1].c, "bytes read by fread()");
      st.regs[&CB] = symAV(r); return true;
    }
    case A_GETC: {
      if (args.size() > 1 || !intRet(32)) break;
      int g = newSym(st, 32, ivc(-1, 255), {}, name + "()"); ioSyms.push_back(g); syminfo[g].sgn = S_SIGNED;
      st.regs[&CB] = symAV(g); return true;
    }
    case A_ATOI: case A_ATOL: case A_STRTOL: {
      unsigned w = kind == A_ATOI ? 32 : 64; int64_t need = kind == A_ATOI ? 11 : 20;
      if (args.empty() || !intRet(w)) break;
      if (kind == A_STRTOL && args.size() != 3) break;
      // *endptr receives a pointer into the text: its value (and anything read through it) is correlated with the
      // text and with the converted value, so a check through it must invalidate both.
      bool endNull = kind != A_STRTOL || (args[1].k == AV::CONST && args[1].c == 0);
      bool endCell = kind == A_STRTOL && args[1].k == AV::PTR && args[1].offKnown && objinfo[args[1].obj].kind != O_FUNC && !(args[0].k == AV::PTR && args[0].obj == args[1].obj);
      auto setEnd = [&](std::vector<int> d) {
        if (endNull) return;
        if (args[0].k == AV::PTR && objinfo[args[0].obj].kind != O_FUNC) { std::vector<int> c = contentDeps(st, args[0].obj); d.insert(d.end(), c.begin(), c.end()); }
        addDeps(d, args[0]);
        if (endCell) store(st, args[1], topD(d), DL.getPointerSize());
        else { for (int x : d) poison(st, x); writeThrough(st, args[1]); }
      };
      bool unsignedConv = name.find("strtou") != std::string::npos;
      bool baseOk = kind != A_STRTOL || (isC(2) && (args[2].c == 10 || args[2].c == 0 || args[2].c == 16));
      const AV &p = args[0];
      if (p.k == AV::PTR && p.offKnown && baseOk && (endNull || endCell)) {
        auto it = st.objs.find(p.obj);
        if (it != st.objs.end() && it->second.beta >= 0 && it->second.conv >= 0 && it->second.convBy == name && it->second.boff == p.off) {
          int cv = it->second.conv; st.regs[&CB] = symAV(cv); setEnd({cv}); return true;  // the same text converted again: the same value
        }
        bool cells = false;  // bytes already read individually are correlated with the value
        for (auto ct = st.mem.lower_bound({p.obj, INT64_MIN}); ct != st.mem.end() && ct->first.first == p.obj; ++ct) cells = true;
        if (it != st.objs.end() && it->second.beta >= 0 && it->second.conv == -1 && !cells && it->second.boff == p.off && it->second.cap >= need && valid(st, it->second.beta)) {
          ObjState os = it->second; std::vector<Dep> deps;
          deps.push_back({os.beta, D_NEEDS, Content(), IL{{0, 0}}});
          if (os.lenSym >= 0) deps.push_back({os.lenSym, D_NEEDS, Content(), IL{{(I)((need + os.unit - 1) / os.unit), P2(62)}}});
          int s2 = newSym(st, w, ivc(sminW(w), smaxW(w)), deps, name + "() of " + syminfo[os.beta].origin);
          syminfo[s2].line = curLine; syminfo[s2].sgn = unsignedConv ? S_UNSIGNED : S_SIGNED;
          st.objs[p.obj].conv = s2; st.objs[p.obj].convBy = name;
          st.regs[&CB] = valid(st, s2) ? symAV(s2) : top(); setEnd({s2}); return true;
        }
      }
      pureResult(st, CB, {args[0]});
      { std::vector<int> d; auto rt2 = st.regs.find(&CB); if (rt2 != st.regs.end()) addDeps(d, rt2->second); setEnd(d); }
      return true;
    }
    case A_FDNEW: case A_ACCEPT: {
      if (!intRet(32)) break;
      if (kind == A_ACCEPT) for (unsigned i = 1; i < args.size(); ++i) writeThrough(st, args[i]);
      st.regs[&CB] = symAV(newSym(st, 32, ivc(-1, 1023), {}, "return value of " + name + "()")); return true;
    }
    case A_STATUS: {
      if (!intRet(32)) break;
      st.regs[&CB] = symAV(newSym(st, 32, ivc(-1, 0), {}, "return value of " + name + "()")); return true;
    }
    case A_TIME: if (!args.empty()) writeThrough(st, args[0]); if (!rt->isVoidTy()) st.regs[&CB] = top(); return true;
    case A_LISTHOOK: {
      // libstdc++: this->_M_next = pos; this->_M_prev = pos->_M_prev; pos->_M_prev->_M_next = this; pos->_M_prev = this;
      // (_List_node_base is { _M_next, _M_prev }: two pointers)
      if (args.size() != 2 || !rt->isVoidTy() || args[0].k != AV::PTR || args[1].k != AV::PTR || !args[0].offKnown || !args[1].offKnown) break;
      Type *pty = CB.getArgOperand(0)->getType(); unsigned ps = DL.getPointerSize();
      AV self = args[0], pos = args[1], selfPrev = self, posPrev = pos; selfPrev.off += ps; posPrev.off += ps;
      store(st, self, pos, ps);
      AV prev = load(st, posPrev, pty);
      store(st, selfPrev, prev, ps);
      store(st, prev, self, ps);
      store(st, posPrev, self, ps);
      return true;
    }
    case A_STREAMSTATE: {
      // end-of-file / error state is correlated with the outcome of every earlier read
      std::vector<int> d; for (int x : ioSyms) if (st.syms.count(x)) d.push_back(x);
      if (!rt->isVoidTy()) st.regs[&CB] = hidTop(st, d);
      return true;
    }
    }
    unknownCall(st, CB, args); return true;
  }
  bool intrinsic(State &st, const CallBase &CB, const Function &F, const std::vector<AV> &args) {
    switch (F.getIntrinsicID()) {
    case Intrinsic::dbg_declare: case Intrinsic::dbg_value: case Intrinsic::dbg_label: case Intrinsic::dbg_addr:
    case Intrinsic::lifetime_start: case Intrinsic::lifetime_end: case Intrinsic::donothing: case Intrinsic::assume: return true;
    case Intrinsic::trap: return false;
    case Intrinsic::expect: st.regs[&CB] = args[0]; return true;
    case Intrinsic::memcpy: case Intrinsic::memmove: {
      const AV &d = args[0], &s = args[1], &n = args[2];
      if (d.k == AV::PTR && d.offKnown && s.k == AV::PTR && s.offKnown && n.k == AV::CONST && n.c >= 0 && n.c < 4096 && objinfo[d.obj].kind != O_FUNC && objinfo[s.obj].kind != O_FUNC && d.obj != s.obj) {
        markDirty(st);  // destination bytes not covered by a copied cell become unknown without a trace in the state
        std::vector<std::pair<int64_t, Cell>> cp; std::vector<AV> lost; int64_t len = (int64_t)n.c;
        for (auto it = st.mem.lower_bound({s.obj, s.off - 64}); it != st.mem.end() && it->first.first == s.obj && it->first.second < s.off + len; ++it) {
          int64_t a = it->first.second, b = a + it->second.size; if (b <= s.off) continue;
          if (a >= s.off && b <= s.off + len) cp.push_back({a - s.off, it->second}); else lost.push_back(it->second.v);
        }
        for (const AV &v : lost) poisonDeps(st, v);
        dropBeta(st, s.obj);
        // clear the destination range
        for (auto it = st.mem.lower_bound({d.obj, d.off - 64}); it != st.mem.end() && it->first.first == d.obj && it->first.second < d.off + len;) {
          int64_t a = it->first.second, b = a + it->second.size; if (b <= d.off) { ++it; continue; }
          bool covered = a >= d.off && b <= d.off + len; AV old = it->second.v; it = st.mem.erase(it);
          if (!covered) { poisonDeps(st, old); escapeAV(st, old); }
        }
        dropBeta(st, d.obj);
        // bytes of the destination not covered by a copied cell are unknown: shadow them with one TOP cell each is not possible; keep only exact cells
        for (auto &c : cp) { st.mem[{d.obj, d.off + c.first}] = c.second; if (c.second.v.k == AV::PTR && escaped(st, d.obj)) escape(st, c.second.v.obj); }
        return true;
      }
      if (s.k == AV::PTR && objinfo[s.obj].kind != O_FUNC) { for (int x : contentDeps(st, s.obj)) poison(st, x); }
      poisonDeps(st, s); poisonDeps(st, n);  // which bytes are copied depends on the source address and the length
      writeThrough(st, d); return true;
    }
    case Intrinsic::memset: {
      const AV &d = args[0], &n = args[2];
      if (d.k == AV::PTR && d.offKnown && objinfo[d.obj].kind != O_FUNC && n.k == AV::CONST && n.c >= 1 && n.c <= 16 && args[1].w == 8) {
        for (int64_t i = 0; i < (int64_t)n.c; ++i) { AV p = d; p.off += i; store(st, p, args[1], 1); }  // a short fill is a sequence of byte stores
        return true;
      }
      poisonDeps(st, args[1]); poisonDeps(st, n);
      writeThrough(st, args[0]); return true;
    }
    case Intrinsic::vastart: case Intrinsic::vaend: writeThrough(st, args[0]); return true;
    case Intrinsic::vacopy: writeThrough(st, args[0]); return true;
    default: pureResult(st, CB, args); return true;
    }
  }

  FnInfo &info(const Function *F) {
    auto &p = finfo[F];
    if (!p) {
      p.reset(new FnInfo());
      p->DT.reset(new DominatorTree(*const_cast<Function *>(F)));
      p->LI.reset(new LoopInfo(*p->DT));
      // reverse post-order of a DFS that leaves a loop last: every block of a loop precedes the loop's exits
      LoopInfo &LI = *p->LI;
      auto succs = [&](const BasicBlock *B) {
        std::vector<std::pair<unsigned, const BasicBlock *>> v;
        for (const BasicBlock *S : successors(B)) {
          unsigned depth = 0;
          for (const Loop *L = LI.getLoopFor(B); L; L = L->getParentLoop()) if (L->contains(S)) { depth = L->getLoopDepth(); break; }
          v.push_back({depth, S});
        }
        std::stable_sort(v.begin(), v.end(), [](const std::pair<unsigned, const BasicBlock *> &x, const std::pair<unsigned, const BasicBlock *> &y) { return x.first < y.first; });
        return v;
      };
      std::vector<const BasicBlock *> post; DenseSet<const BasicBlock *> seenB;
      std::vector<std::pair<const BasicBlock *, std::pair<std::vector<std::pair<unsigned, const BasicBlock *>>, size_t>>> work;
      const BasicBlock *entry = &F->getEntryBlock(); seenB.insert(entry); work.push_back({entry, {succs(entry), 0}});
      while (!work.empty()) {
        auto &top = work.back();
        if (top.second.second < top.second.first.size()) {
          const BasicBlock *S = top.second.first[top.second.second++].second;
          if (seenB.insert(S).second) work.push_back({S, {succs(S), 0}});
        } else { post.push_back(top.first); work.pop_back(); }
      }
      for (auto it = post.rbegin(); it != post.rend(); ++it) { p->idx[*it] = p->rpo.size(); p->rpo.push_back(const_cast<BasicBlock *>(*it)); }
    }
    return *p;
  }
  bool loopEffects(FnInfo &fi, const Loop *L) {
    auto it = fi.effects.find(L); if (it != fi.effects.end()) return it->second;
    bool e = false;
    for (const BasicBlock *B : L->blocks()) for (const Instruction &In : *B) {
      if (isa<StoreInst>(In) || isa<AtomicRMWInst>(In) || isa<AtomicCmpXchgInst>(In)) e = true;
      else if (isa<CallBase>(In) && !isa<DbgInfoIntrinsic>(In)) e = true;
    }
    fi.effects[L] = e; return e;
  }

  // the result of this overflow-checked operation is (through extractvalue / select / casts) the size of an operator new
  static bool feedsAllocation(const CallBase &CB) {
    std::vector<const Value *> work{&CB}; std::set<const Value *> seenV;
    while (!work.empty() && seenV.size() < 32) {
      const Value *V = work.back(); work.pop_back(); if (!seenV.insert(V).second) continue;
      for (const User *U : V->users()) {
        if (auto *C2 = dyn_cast<CallBase>(U)) {
          const Function *G = dyn_cast<Function>(C2->getCalledOperand()->stripPointerCasts());
          if (G && (G->getName().startswith("_Znw") || G->getName().startswith("_Zna"))) return true;
        } else if (isa<ExtractValueInst>(U) || isa<SelectInst>(U) || isa<CastInst>(U) || isa<PHINode>(U)) work.push_back(U);
      }
    }
    return false;
  }
  // A modelled output function wrote to a stream or descriptor that the program may read back later (anything but
  // the standard output and error streams).
  void noteOutput(State &st, const CallBase &CB, const std::string &name) {
    static const std::map<std::string, int> streamArg = {{"fprintf", 0}, {"fwprintf", 0}, {"vfprintf", 0}, {"fputs", 1}, {"fputc", 1}, {"putc", 1}, {"fwrite", 3}};
    auto it = streamArg.find(name);
    if (it != streamArg.end() && (unsigned)it->second < CB.arg_size()) {
      const Value *V = CB.getArgOperand(it->second)->stripPointerCasts();
      if (auto *LI = dyn_cast<LoadInst>(V)) if (auto *GV = dyn_cast<GlobalVariable>(LI->getPointerOperand()->stripPointerCasts()))
        if (GV->isDeclaration() && (GV->getName() == "stderr" || GV->getName() == "stdout")) return;
      st.wrote = true;
    } else if ((name == "write" || name == "send") && CB.arg_size() >= 1) {
      auto *C = dyn_cast<ConstantInt>(CB.getArgOperand(0));
      if (!(C && (C->getZExtValue() == 1 || C->getZExtValue() == 2))) st.wrote = true;
    }
  }

  bool doCall(State &st, const CallBase &CB, int depth) {
    std::vector<AV> args; for (const Use &u : CB.args()) args.push_back(get(st, u));
    const Value *cv = CB.getCalledOperand()->stripPointerCasts();
    const Function *F = dyn_cast<Function>(cv);
    if (!F) { AV c = get(st, CB.getCalledOperand()); if (c.k == AV::PTR && objinfo[c.obj].kind == O_FUNC && c.offKnown && c.off == 0) F = cast<Function>(objinfo[c.obj].v); }
    if (!F) { unknownCall(st, CB, args); return !CB.doesNotReturn(); }
    if (F->isIntrinsic()) {
      // Lengths and addresses of memory intrinsics are uses.  So are operands of overflow-checked arithmetic (the
      // size computation of new T[n]): its check cannot see a wrap that happened before.  Other intrinsics compute.
      bool use = isa<MemIntrinsic>(CB);
      switch (F->getIntrinsicID()) {
      case Intrinsic::uadd_with_overflow: case Intrinsic::usub_with_overflow: case Intrinsic::umul_with_overflow:
      case Intrinsic::sadd_with_overflow: case Intrinsic::ssub_with_overflow: case Intrinsic::smul_with_overflow: use = true; break;
      default: break;
      }
      // new T[n]: the checked multiplication cannot see a wrap that happened before, and its result is an allocation size
      if (use) for (const AV &a : args) consume(st, a, isa<MemIntrinsic>(CB) || feedsAllocation(CB));
      return intrinsic(st, CB, *F, args);
    }
    if (!F->isDeclaration()) {
      // executed inline: the arguments stay tracked (passing a value to an analysed function is not yet a use)
      bool rec = std::find(stack.begin(), stack.end(), F) != stack.end();
      if (rec || depth >= 24 || aborted) { unknownCall(st, CB, args); return !F->doesNotReturn(); }
      // variable arguments are read through va_list, which is not modelled: the callee may inspect them
      for (unsigned i = F->arg_size(); i < args.size(); ++i) { consume(st, args[i], false); poisonDeps(st, args[i]); escapeAV(st, args[i]); }
      entered.insert(F);
      AV ret; if (!execFunction(F, args, st, ret, depth + 1)) return false;
      if (aborted) { unknownCall(st, CB, args); return true; }
      if (!CB.getType()->isVoidTy()) { st.regs[&CB] = ret; if (ret.k == AV::TOP) note("unknown value returned by", F); }
      return true;
    }
    std::string fname = F->getName().str();
    // a stream or descriptor opened after something was read or written may deliver the same bytes again (second
    // pass over a file, reading back what the program wrote); a stream opened for writing only delivers nothing
    if ((st.reads || st.wrote) && reopen.count(fname)) {
      StringRef mode; bool writeOnly = (fname == "fopen" || fname == "fopen64") && CB.arg_size() == 2 && getConstantStringInfo(CB.getArgOperand(1), mode) &&
                                       !mode.empty() && (mode[0] == 'w' || mode[0] == 'a') && mode.find('+') == StringRef::npos;
      if (!writeOnly) st.repos = true;
    }
    if (selfFed.count(fname)) st.repos = true;  // what is read from it is what the program wrote
    uint64_t sizeMask = 0; const ApiDef *def = CB.getFunctionType() == F->getFunctionType() ? apiOf(*F, &sizeMask) : nullptr;
    if (!def) { unknownCall(st, CB, args); return !F->doesNotReturn() && !CB.doesNotReturn(); }
    // value-inspecting functions return a function of their arguments (a later branch on it kills the claim): not a use
    if (!def->inspect) for (unsigned i = 0; i < args.size(); ++i) consume(st, args[i], i < 64 && ((sizeMask >> i) & 1));
    noteOutput(st, CB, fname);
    bool r = apiCall(st, CB, *F, def->kind, args);
    return r && !F->doesNotReturn();
  }

  // ------------------------------------------------------------ execution
  struct Tok { const BasicBlock *pred; State s; };
  static uint64_t weight(const State &s) { return (s.regs.size() + s.mem.size() + 4 * s.syms.size() * (1 + s.syms.size() / 16)) / 4; }

  void widen(State &s, FnInfo &fi, const Loop *L, const State &first) {
    for (const BasicBlock *B : L->blocks()) for (const Instruction &In : *B) s.regs.erase(&In);
    if (loopEffects(fi, L)) { s.mem.clear(); s.escFloor = objinfo.size(); for (auto &kv : s.objs) { kv.second.beta = -1; kv.second.lenSym = -1; } }
    s.syms.clear();
    s.stop.clear();  // every symbol a fork decided on is gone; the state can only meet others by agreement from here on
    s.dirty.clear(); s.hid.clear();
    std::set<std::pair<int, int>> P2_, U2; for (const auto &p : s.P) if (first.P.count(p)) P2_.insert(p);
    for (const auto &p : s.U) if (first.U.count(p)) U2.insert(p);
    s.W.clear(); s.W.insert(Leaf()); s.P.swap(P2_); s.U.swap(U2);
  }

  bool execFunction(const Function *F, const std::vector<AV> &args, State &st, AV &ret, int depth) {
    FnInfo &fi = info(F);
    std::map<const Value *, AV> saved; saved.swap(st.regs);
    unsigned i = 0; for (const Argument &A : F->args()) { if (i < args.size()) st.regs[&A] = args[i]; ++i; }
    stack.push_back(F);
    std::map<unsigned, std::vector<Tok>> pend; pend[0].push_back(Tok{nullptr, std::move(st)});
    std::vector<State> rets;
    DenseMap<const BasicBlock *, unsigned> visits; DenseSet<const BasicBlock *> widened; std::map<const BasicBlock *, State> firstFP;
    const unsigned K = 4, HARD = 24;
    while (!pend.empty()) {
      if (steps > maxSteps || std::chrono::steady_clock::now() > deadline) { aborted = true; break; }
      auto pit = pend.begin(); unsigned bi = pit->first; const BasicBlock *B = fi.rpo[bi];
      std::vector<Tok> toks = std::move(pit->second); pend.erase(pit);
      const Loop *L = fi.LI->getLoopFor(B); bool header = L && L->getHeader() == B; bool doWiden = false;
      if (header) {
        if (widened.count(B)) {
          std::vector<Tok> keep; for (Tok &t : toks) if (!t.pred || !L->contains(t.pred)) keep.push_back(std::move(t));
          toks.swap(keep); if (toks.empty()) continue;
          doWiden = true;
        }
        if (++visits[B] > K) doWiden = true;
        if (visits[B] > HARD) continue;
      } else if (++visits[B] > HARD) continue;
      std::vector<State> ins;
      for (Tok &t : toks) {
        if (t.pred) {
          std::vector<std::pair<const PHINode *, AV>> vals;
          for (const PHINode &PN : B->phis()) vals.push_back({&PN, get(t.s, PN.getIncomingValueForBlock(t.pred))});
          for (auto &pv : vals) t.s.regs[pv.first] = pv.second;
        }
        ins.push_back(std::move(t.s));
      }
      for (const State &x : ins) steps += weight(x);
      State s = joinAll(ins);
      steps += weight(s);
      if (header) {
        if (!firstFP.count(B)) { State f; f.P = s.P; f.U = s.U; firstFP[B] = f; }
        if (doWiden) { note("loop widened"); widen(s, fi, L, firstFP[B]); widened.insert(B); }
      }
      int key = ++serial; bool dead = false;
      const Instruction *term = B->getTerminator();
      for (const Instruction &In : *B) {
        if (isa<PHINode>(In)) continue;
        if (&In == term) break;
        ++steps;
        if (!step(s, In, depth)) { dead = true; break; }
      }
      if (dead) continue;
      ++steps;
      auto emit = [&](const BasicBlock *succ, State &&ns) {
        auto it = fi.idx.find(succ); if (it == fi.idx.end()) return;
        pend[it->second].push_back(Tok{B, std::move(ns)});
      };
      if (auto *II = dyn_cast<InvokeInst>(term)) {
        if (const DebugLoc &dl = II->getDebugLoc()) { curLine = dl.getLine(); curIns = II; }
        cur = &s;
        if (doCall(s, *II, depth)) emit(II->getNormalDest(), std::move(s));
      } else if (auto *RI = dyn_cast<ReturnInst>(term)) {
        AV rv = RI->getReturnValue() ? get(s, RI->getReturnValue()) : top();
        s.regs.clear(); s.regs[F] = rv; rets.push_back(std::move(s));
      } else if (auto *BI = dyn_cast<BranchInst>(term)) {
        if (!BI->isConditional()) emit(BI->getSuccessor(0), std::move(s));
        else {
          AV c = get(s, BI->getCondition());
          if (c.k == AV::SYM && c.w == 1 && c.ops.empty()) { c.k = AV::CMP; c.vw = 1; c.g = IL{{1, 1}}; }
          if (c.k == AV::CONST) emit(BI->getSuccessor(c.c != 0 ? 0 : 1), std::move(s));
          else if (BI->getSuccessor(0) == BI->getSuccessor(1)) { poisonDeps(s, c); emit(BI->getSuccessor(0), std::move(s)); }
          else {
            std::vector<Piece> ps; bool exact = c.k == AV::CMP && pieces(s, c, ps);
            IL tset, fset;
            if (exact) {
              IL ng = ilCompl(c.g, sminW(c.vw), smaxW(c.vw));
              for (const Piece &p : ps) {
                for (const Iv &gI : c.g) { I a = std::max(p.lo + p.d, gI.lo), b = std::min(p.hi + p.d, gI.hi); if (a <= b) tset.push_back({a - p.d, b - p.d}); }
                for (const Iv &gI : ng) { I a = std::max(p.lo + p.d, gI.lo), b = std::min(p.hi + p.d, gI.hi); if (a <= b) fset.push_back({a - p.d, b - p.d}); }
              }
              tset = norm(tset); fset = norm(fset);
            }
            bool det = c.k == AV::TOP && c.det;
            State s2 = s;
            if (exact && !tset.empty() && !fset.empty()) {
              forkSym[key] = c.sym;
              s.syms[c.sym].c = ilc(tset); s2.syms[c.sym].c = ilc(fset);
              {
                const Instruction *CI = dyn_cast<Instruction>(BI->getCondition());
                int loc = sanOf(CI && CI->getDebugLoc() ? CI : BI, "range check of the input");
                addRef(s, c.sym, loc); addRef(s2, c.sym, loc);
              }
              std::set<Leaf> w1, w2;
              for (Leaf l : s.W) { l.push_back({key, 0}); w1.insert(l); }
              for (Leaf l : s2.W) { l.push_back({key, 1}); w2.insert(l); }
              s.W.swap(w1); s2.W.swap(w2);
            } else if (exact) {
              // one outcome has no witness in the recorded set: nothing is known about the symbol there
              if (tset.empty()) poison(s, c.sym); else poison(s2, c.sym);
              s.P.insert({key, 0}); s2.P.insert({key, 1});
            } else {
              poisonDeps(s, c); poisonDeps(s2, c); s.P.insert({key, 0}); s2.P.insert({key, 1});
              if (det) { s.U.insert({key, 0}); s2.U.insert({key, 1}); }
            }
            emit(BI->getSuccessor(0), std::move(s)); emit(BI->getSuccessor(1), std::move(s2));
          }
        }
      } else if (auto *SI = dyn_cast<SwitchInst>(term)) {
        AV c = get(s, SI->getCondition());
        if (c.k == AV::CONST) {
          const BasicBlock *dst = SI->getDefaultDest();
          for (auto &cs : SI->cases()) if ((I)cs.getCaseValue()->getSExtValue() == c.c) dst = cs.getCaseSuccessor();
          emit(dst, std::move(s));
        } else {
          poisonDeps(s, c); bool det = c.k == AV::TOP && c.det;
          std::vector<const BasicBlock *> succs;
          for (unsigned k = 0; k < SI->getNumSuccessors(); ++k) if (std::find(succs.begin(), succs.end(), SI->getSuccessor(k)) == succs.end()) succs.push_back(SI->getSuccessor(k));
          for (unsigned k = 0; k < succs.size(); ++k) { State ns = s; ns.P.insert({key, (int)k}); if (det) ns.U.insert({key, (int)k}); emit(succs[k], std::move(ns)); }
        }
      }  // unreachable, resume, indirectbr...: the path is not followed
    }
    stack.pop_back();
    if (rets.empty() || aborted) { st = State(); st.regs.swap(saved); return !aborted && false; }
    State r = joinAll(rets);
    auto it = r.regs.find(F); ret = it == r.regs.end() ? top() : it->second;
    r.regs.clear(); r.regs.swap(saved);
    st = std::move(r); return true;
  }

  static bool isDet(const AV &v) { return v.k == AV::CONST || (v.k == AV::TOP && v.det); }
  bool step(State &st, const Instruction &In, int depth) {
    cur = &st;
    bool r = step0(st, In, depth);
    if (r && (isa<BinaryOperator>(In) || isa<CastInst>(In) || isa<CmpInst>(In) || isa<SelectInst>(In) || isa<UnaryOperator>(In))) {
      auto it = st.regs.find(&In);
      if (it != st.regs.end() && it->second.k == AV::TOP && it->second.deps.empty() && !it->second.det) {
        bool all = true; for (const Use &u : In.operands()) if (!isDet(get(st, u))) { all = false; break; }
        if (all) it->second.det = true;
      }
    }
    return r;
  }
  bool step0(State &st, const Instruction &In, int depth) {
    if (const DebugLoc &dl = In.getDebugLoc()) { curLine = dl.getLine(); curIns = &In; }
    switch (In.getOpcode()) {
    case Instruction::Alloca: st.regs[&In] = ptrAV(newObj(O_ALLOCA, &In, true)); return true;
    case Instruction::Load: {
      auto &LI = cast<LoadInst>(In); AV p = get(st, LI.getPointerOperand());
      if (LI.isVolatile()) { st.regs[&In] = topD(depsOf(p)); return true; }  // may change outside the program's control flow
      st.regs[&In] = load(st, p, LI.getType()); return true;
    }
    case Instruction::Store: {
      auto &SI = cast<StoreInst>(In); Type *ty = SI.getValueOperand()->getType();
      AV v = get(st, SI.getValueOperand());
      if (!(ty->isIntegerTy() || ty->isPointerTy())) { poisonDeps(st, v); escapeAV(st, v); v = top(); }
      AV ptr = get(st, SI.getPointerOperand()); uint64_t sz = DL.getTypeStoreSize(ty);
      if (sz > 16 && ptr.k == AV::PTR && objinfo[ptr.obj].kind != O_FUNC) { eraseObj(st, ptr.obj); return true; }  // whole-aggregate store
      store(st, ptr, v, sz); return true;
    }
    case Instruction::GetElementPtr: st.regs[&In] = gep(st, cast<GEPOperator>(In)); return true;
    case Instruction::Add: case Instruction::Sub: case Instruction::Mul: {
      auto &BO = cast<BinaryOperator>(In);
      if (!BO.getType()->isIntegerTy()) break;
      AV a = get(st, BO.getOperand(0)), b = get(st, BO.getOperand(1));
      if (a.k == AV::PTR || b.k == AV::PTR) {  // address arithmetic on ptrtoint values
        if (BO.getOpcode() == Instruction::Sub && a.k == AV::PTR && b.k == AV::PTR && a.obj == b.obj && a.offKnown && b.offKnown) { st.regs[&In] = cst((I)a.off - (I)b.off, 64); return true; }
        if (BO.getOpcode() != Instruction::Mul && a.k == AV::PTR && b.k == AV::CONST && a.offKnown) { AV r = a; r.off += (int64_t)(BO.getOpcode() == Instruction::Add ? b.c : -b.c); st.regs[&In] = r; return true; }
        break;
      }
      st.regs[&In] = arith(st, BO, a, b); return true;
    }
    case Instruction::And: case Instruction::Or: case Instruction::Xor: case Instruction::Shl: case Instruction::LShr: case Instruction::AShr:
    case Instruction::SDiv: case Instruction::UDiv: case Instruction::SRem: case Instruction::URem: {
      auto &BO = cast<BinaryOperator>(In);
      if (!BO.getType()->isIntegerTy()) break;
      st.regs[&In] = bitop(st, BO, get(st, BO.getOperand(0)), get(st, BO.getOperand(1))); return true;
    }
    case Instruction::Trunc: {
      AV a = get(st, In.getOperand(0));
      int pid = In.getType()->isIntegerTy() ? truncCheck(st, cast<TruncInst>(In), a) : 0;
      AV r = castOp(st, cast<CastInst>(In), a);
      if (pid && r.k == AV::SYM && a.k == AV::SYM) {
        if (r.sym == a.sym && !r.ops.empty() && r.ops.back().k == OP_TRUNC) r.ops.back().tag = pid;
        else if (r.sym != a.sym) syminfo[r.sym].pends.push_back({pid, a.sym});
      }
      st.regs[&In] = r; return true;
    }
    case Instruction::SExt: case Instruction::ZExt: case Instruction::BitCast: case Instruction::AddrSpaceCast:
      st.regs[&In] = castOp(st, cast<CastInst>(In), get(st, In.getOperand(0))); return true;
    case Instruction::PtrToInt: case Instruction::IntToPtr: {
      AV a = get(st, In.getOperand(0));
      bool full = In.getType()->isPointerTy() || In.getType()->isIntegerTy(64);
      if (full && In.getOperand(0)->getType()->getScalarSizeInBits() != 32 && (a.k == AV::PTR || (a.k == AV::CONST && a.w == 64))) { st.regs[&In] = a; return true; }
      break;
    }
    case Instruction::ICmp: {
      auto &IC = cast<ICmpInst>(In); AV a = get(st, IC.getOperand(0)), b = get(st, IC.getOperand(1));
      CmpInst::Predicate p = IC.getPredicate();
      std::vector<int> d = depsOf(a); addDeps(d, b); AV r = topD(d);
      if (a.k == AV::CONST && b.k != AV::CONST) { std::swap(a, b); p = CmpInst::getSwappedPredicate(p); }
      if (a.k == AV::CONST && b.k == AV::CONST && a.w == b.w) {
        r = cst(cmpI(p, a.c, b.c, a.w) ? 1 : 0, 1);
      } else if (a.k == AV::PTR && b.k == AV::CONST && b.c == 0 && IC.isEquality()) {
        if (objinfo[a.obj].nonnull && a.offKnown) r = cst(p == CmpInst::ICMP_NE, 1);
      } else if (a.k == AV::PTR && b.k == AV::PTR && IC.isEquality()) {
        if (a.obj == b.obj && a.offKnown && b.offKnown) r = cst((a.off == b.off) == (p == CmpInst::ICMP_EQ), 1);
        else if (a.obj != b.obj && a.offKnown && b.offKnown && a.off == 0 && b.off == 0) r = cst(p == CmpInst::ICMP_NE, 1);
      } else if (a.k == AV::PTR && b.k == AV::PTR && a.obj == b.obj && a.offKnown && b.offKnown) {
        r = cst(cmpI(p, a.off, b.off, 64) ? 1 : 0, 1);  // same object: ordered by offset
      } else if (a.k == AV::SYM && b.k == AV::CONST && a.w == b.w && a.w > 1) {
        r = AV(); r.k = AV::CMP; r.w = 1; r.sym = a.sym; r.ops = a.ops; r.vw = a.w; r.g = predSet(p, b.c, a.w);
      } else if (a.k == AV::CMP && a.w > 1 && b.k == AV::CONST && IC.isEquality() && (b.c == 0 || b.c == 1)) {
        r = a; r.w = 1; if ((b.c == 0) == (p == CmpInst::ICMP_EQ)) r.g = ilCompl(a.g, sminW(a.vw), smaxW(a.vw));
      } else if (a.k == AV::SYM && b.k == AV::SYM && !IC.isEquality()) postCheck(st, IC, a, b);
      st.regs[&In] = r; return true;
    }
    case Instruction::Select: {
      AV c = get(st, In.getOperand(0)), a = get(st, In.getOperand(1)), b = get(st, In.getOperand(2));
      if (c.k == AV::CONST) { st.regs[&In] = c.c ? a : b; return true; }
      if (a == b && a.k != AV::SYM && a.k != AV::CMP) { std::vector<int> d = depsOf(c); if (d.empty()) { st.regs[&In] = a; return true; } }
      std::vector<int> d = depsOf(c); addDeps(d, a); addDeps(d, b); escapeAV(st, a); escapeAV(st, b);
      st.regs[&In] = topD(d); return true;
    }
    case Instruction::Call: return doCall(st, cast<CallBase>(In), depth);
    case Instruction::AtomicRMW: case Instruction::AtomicCmpXchg: {
      AV p = get(st, In.getOperand(0));
      for (unsigned i = 1; i < In.getNumOperands(); ++i) { AV v = get(st, In.getOperand(i)); poisonDeps(st, v); escapeAV(st, v); }
      if (p.k == AV::PTR) { p.offKnown = false; store(st, p, top(), 1); } else store(st, p, top(), 1);
      st.regs[&In] = top(); return true;
    }
    default: break;
    }
    std::vector<int> d;
    for (const Use &u : In.operands()) { if (isa<BasicBlock>(u)) continue; AV v = get(st, u); addDeps(d, v); escapeAV(st, v); }
    if (!In.getType()->isVoidTy()) st.regs[&In] = topD(d);
    return true;
  }

  // ------------------------------------------------------------ module
  void prepare() {
    initApi();
    Triple T(M.getTargetTriple());
    randMax = T.isOSWindows() ? 15 : 31;
    longBits = (T.isOSWindows() || DL.getPointerSizeInBits(0) == 32) ? 32 : 64;
    for (GlobalVariable &G : M.globals()) gobj[&G] = newObj(O_GLOBAL, &G, true);
    for (Function &F : M) gobj[&F] = newObj(O_FUNC, &F, !F.hasExternalWeakLinkage());
    // The program is closed (its external globals are fully visible) only if the harness does not say otherwise
    // (LEESA_OPEN_PROGRAM: other units of the program are not part of the module), the module defines main, every
    // declared function it uses is a modelled library function, and no call goes through a pointer or inline
    // assembly (the target of such a call may be code outside the module that writes the globals).
    closed = M.getFunction("main") && !M.getFunction("main")->isDeclaration() && !getenv("LEESA_OPEN_PROGRAM");
    for (Function &F : M) {
      if (F.isDeclaration() && !F.use_empty() && !F.isIntrinsic() && !apiOf(F)) { closed = false; if (trace) errs() << "unknown external: " << F.getName() << "\n"; }
      for (BasicBlock &B : F) for (Instruction &In : B) if (auto *CB = dyn_cast<CallBase>(&In))
        if (!isa<Function>(CB->getCalledOperand()->stripPointerCasts())) { if (closed && trace) errs() << "indirect call in " << F.getName() << "\n"; closed = false; }
    }
    for (GlobalVariable &G : M.globals()) {
      if (!G.hasInitializer()) continue;
      if (G.isConstant()) { if (G.hasDefinitiveInitializer()) stable.insert(&G); continue; }
      if (!G.hasDefinitiveInitializer() || G.isThreadLocal()) continue;
      if (!G.hasLocalLinkage() && !closed) continue;
      bool ok = true;
      for (const User *U : G.users()) { auto *LI = dyn_cast<LoadInst>(U); if (!LI || LI->getPointerOperand() != &G) { ok = false; break; } }
      if (ok) stable.insert(&G);
    }
  }
  void run(double seconds) {
    auto start = std::chrono::steady_clock::now();
    auto total = start + std::chrono::milliseconds((long)(seconds * 1000));
    unsigned skipped = 0, cut = 0, cutTime = 0, demotedRoots = 0;
    // A function with internal linkage whose address is not taken and that has a caller exists in the program only
    // in the contexts of its (visible) callers: it is analysed inline there, not as a root with unknown parameters.
    auto inlineOnly = [](const Function &F) {
      if (!F.hasLocalLinkage() || F.use_empty()) return false;
      for (const User *U : F.users()) {
        const User *V = U;
        if (auto *CE = dyn_cast<ConstantExpr>(U)) { if (!CE->isCast() || !CE->hasOneUse()) return false; V = *CE->user_begin(); }
        auto *CB = dyn_cast<CallBase>(V);
        if (!CB || CB->getCalledOperand()->stripPointerCasts() != &F) return false;
        for (const Use &a : CB->args()) if (a.get()->stripPointerCasts() == &F) return false;
      }
      return true;
    };
    auto runRoot = [&](Function &F) {
      if (std::chrono::steady_clock::now() > total) { ++skipped; return; }
      State st; std::vector<AV> args; for (unsigned i = 0; i < F.arg_size(); ++i) args.push_back(top()); AV ret;
      steps = 0; aborted = false; stack.clear(); curLine = 0; curIns = nullptr;
      deadline = std::min(total, std::chrono::steady_clock::now() + std::chrono::milliseconds((long)(rootSeconds * 1000)));
      syminfo.clear(); ioSyms.clear(); forkSym.clear(); pendTab.clear();
      objinfo.resize(gobj.size());
      execFunction(&F, args, st, ret, 0);
      if (aborted) { ++cut; if (steps <= maxSteps) ++cutTime; }
    };
    std::vector<Function *> later;
    for (Function &F : M) {
      if (F.isDeclaration()) continue;
      if (!onlyRoot.empty() && F.getName().find(onlyRoot) == StringRef::npos) continue;
      if (inlineOnly(F)) { later.push_back(&F); continue; }
      runRoot(F);
    }
    // Internal functions that no analysed context reached (callers are dead, recursive or cut): analysed on their
    // own so that nothing is silently skipped, but a context that may not exist supports no must claim.
    demoteAll = true;
    for (Function *F : later) if (!entered.count(F)) { ++demotedRoots; runRoot(*F); }
    demoteAll = false;
    for (const std::string &m : mismatched) errs() << "typed-intover: prototype mismatch (treated as unknown function): " << m << "\n";
    errs() << "typed-intover: roots_cut_by_time=" << cutTime << " roots_cut=" << cut << " roots_skipped=" << skipped << " closed_program=" << (closed ? 1 : 0)
           << " internal_roots_without_context=" << demotedRoots << "\n";
  }
};

}  // namespace

int main(int argc, char **argv) {
  if (argc < 2) { errs() << "usage: typed-intover <module.bc> [--steps N] [--seconds S] [--trace]\n"; return 2; }
  LLVMContext Ctx; SMDiagnostic Err;
  std::unique_ptr<Module> M = parseIRFile(argv[1], Err, Ctx);
  if (!M) { Err.print(argv[0], errs()); return 1; }
  Engine E(*M); double seconds = 900;
  for (int i = 2; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--steps" && i + 1 < argc) E.maxSteps = std::stoull(argv[++i]);
    else if (a == "--seconds" && i + 1 < argc) seconds = std::stod(argv[++i]);
    else if (a == "--trace") E.trace = true;
    else if (a == "--root-seconds" && i + 1 < argc) E.rootSeconds = std::stod(argv[++i]);
    else if (a == "--loose-const") E.strictConst = false;  // experiment: keep *_const findings must under undecided branches
    else if (a == "--root" && i + 1 < argc) E.onlyRoot = argv[++i];  // debugging: analyse only roots whose name contains this
  }
  E.prepare();
  E.run(seconds);
  return 0;
}
