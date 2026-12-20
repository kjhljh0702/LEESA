// Typed injection checker for LLVM 10 bitcode (CWE-78/134/90/114/426/427/15/23/36).
//
// Build (from the LEESA root):
//   clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_injection.cpp -o build/typed-injection \
//       $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
//
// Usage: build/typed-injection <module.bc> [--steps N] [--depth N] [--stats]
// Output: one JSON object per line: {"file","line","kind","tier","detail"}.
//
// The tool is an abstract interpreter over the SSA bitcode of one program
// (opt -mem2reg). Calls to defined functions are analysed in the calling
// context (bounded inlining); memory is a set of objects (stack slots per
// calling context, globals, heap sites with a recency split, regions returned by
// input APIs) with known bytes, stored scalars and input labels. A function body
// is executed path-exactly as long as its branch conditions are constants and
// with a join-based fixpoint afterwards. It never executes the target program.
#include "typed_injection_apis.h"
#include "typed_injection_domain.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/PostOrderIterator.h"
#include "llvm/ADT/SCCIterator.h"
#include "llvm/ADT/Triple.h"
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/PostDominators.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ScalarEvolutionExpressions.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/raw_ostream.h"
#include <chrono>
#include <set>
#include <tuple>

using namespace llvm;
using namespace inj;

namespace {

enum ObjKind : uint8_t { O_ALLOCA, O_GLOBAL, O_HEAP, O_HEAPSUM, O_EXT, O_PARAM, O_FUNC };

struct ObjInfo {
  ObjKind kind;
  const Value *site;
  int ctx;
  uint64_t size;  // 0: unknown
  unsigned ew;    // element width of an integer array object, 0 otherwise
  bool constant;
  bool externVisible;
  bool unnamedAddr;
  int depth;      // PARAM: length of the load chain from the root argument / global
};

// What a branch outcome says about the tested integer value: it lies in `in` (when hasIn), not in
// `out`, and inside the signed range [lo, hi].
struct Cons {
  bool hasIn = false;
  std::vector<int64_t> in, out;
  int64_t lo = INT64_MIN, hi = INT64_MAX;
  bool any() const { return hasIn || !out.empty() || lo != INT64_MIN || hi != INT64_MAX; }
  void norm() {
    std::sort(in.begin(), in.end()); in.erase(std::unique(in.begin(), in.end()), in.end());
    std::sort(out.begin(), out.end()); out.erase(std::unique(out.begin(), out.end()), out.end());
  }
  static Cons meet(const Cons &a, const Cons &b) {
    Cons r;
    r.lo = std::max(a.lo, b.lo); r.hi = std::min(a.hi, b.hi);
    r.out = a.out; r.out.insert(r.out.end(), b.out.begin(), b.out.end());
    if (a.hasIn && b.hasIn) { r.hasIn = true; for (int64_t x : a.in) if (std::find(b.in.begin(), b.in.end(), x) != b.in.end()) r.in.push_back(x); }
    else if (a.hasIn) { r.hasIn = true; r.in = a.in; }
    else if (b.hasIn) { r.hasIn = true; r.in = b.in; }
    r.norm();
    return r;
  }
  // no integer satisfies the constraint
  bool empty() const {
    if (lo > hi) return true;
    if (hasIn) {
      for (int64_t x : in) if (x >= lo && x <= hi && std::find(out.begin(), out.end(), x) == out.end()) return false;
      return true;
    }
    if (lo == hi) return std::find(out.begin(), out.end(), lo) != out.end();
    return false;
  }
  std::string str() const {
    std::string s;
    if (hasIn) { s += "in{"; for (int64_t x : in) s += std::to_string(x) + ","; s += "}"; }
    if (!out.empty()) { s += "out{"; for (int64_t x : out) s += std::to_string(x) + ","; s += "}"; }
    if (lo != INT64_MIN) s += "ge" + std::to_string(lo);
    if (hi != INT64_MAX) s += "le" + std::to_string(hi);
    return s;
  }
};

// A fact that holds where a branch edge dominates: `c` constrains the expression `key`. If the tested
// value is loaded from memory, `ptr` is the address operand, so that the fact can be keyed by the
// memory cell it reads when the analysis knows it exactly.
// `dom` is the domain prefix of the key ("" for signed values, "u<width>[casts]:" for the unsigned view of the
// value at that bit width); the key is kept with its prefix when it is renamed after a memory cell.
struct Fact {
  std::string key;
  bool scoped;
  Cons c;
  const Value *ptr;
  std::string dom;
};

// Unsigned values at a bit width <= 64 mapped order-preservingly onto int64 (so that Cons can hold them).
inline int64_t umap(uint64_t u) { return (int64_t)(u ^ (1ull << 63)); }

struct LabelInfo {
  const Instruction *src;
  std::string api, cls, file;
  unsigned line;
  std::string var;  // environment variable name when it is a known constant
  std::map<std::string, Cons> pc;  // constraints on tested values that hold whenever the input call runs
  // the input call and the call sites of its calling context at creation, innermost first (function, instruction)
  std::vector<std::pair<const Function *, const Instruction *>> chain;
  bool tracked = false;  // the label has a label view in the states (see LabelMem)
  bool seen = false;
  // certain reachability: (activation context, instruction) of the input call and of the call sites of its calling
  // context, innermost first; multiCtx: the label was also created in another calling context
  std::vector<std::pair<int, const Instruction *>> cchain;
  bool multiCtx = false;
};

// A candidate value of a tested SSA value: a known integer, or "some non-null address".
struct Cand { bool known; bool nonzero; APInt v; };
// A test on a value: the value is computed from `base` by `ops` (casts, +-^&| by constants), then compared.
struct EdgeTest { const Value *base = nullptr; SmallVector<const Instruction *, 4> ops; CmpInst::Predicate pred = CmpInst::ICMP_EQ;
                  APInt k; bool kNull = false; bool isSwitch = false; SmallVector<APInt, 4> cases; bool caseDefault = false;
                  const BasicBlock *from = nullptr; };

struct FuncInfo {
  const Function *F;
  DenseMap<const Value *, unsigned> idx;
  unsigned n = 0;
  std::vector<const AllocaInst *> allocas;
  DenseMap<const BasicBlock *, SmallVector<const BasicBlock *, 2>> cd;  // transitive control dependences
  DenseMap<const BasicBlock *, SmallVector<const BasicBlock *, 2>> cdDom;  // those that dominate the block
  std::unique_ptr<DominatorTree> DT;
  std::unique_ptr<LoopInfo> LI;
  // constraints on tested values established by the branch edges that dominate the block: (key, activation scoped, constraint)
  DenseMap<const BasicBlock *, std::vector<Fact>> pcx;
  DenseMap<const BasicBlock *, unsigned> cyc;  // blocks on a CFG cycle -> number of their strongly connected component
  DenseMap<const BasicBlock *, unsigned> rpo;
  DenseSet<const Instruction *> testedLoads;  // loads whose value the terminator of their own block tests
  DenseSet<const Instruction *> remoteLoads;  // loads whose value the terminator of another block tests
  DenseSet<const Instruction *> shapeLoads;   // tested loads and loads that the function returns (getters)
  DenseSet<const PHINode *> watched;          // phis whose value the function returns (see recordPhis)
  DenseSet<const Instruction *> resultCalls;  // calls whose result a branch tests, is stored or returned (see viewsAtReturn)
  DenseSet<const BasicBlock *> watchedBlocks; // their blocks
  // certain reachability: loops whose single exiting block leaves after a constant number of back edges (counted)
  // and loops whose back edge is taken a bounded number of times (bounded), by LLVM's scalar evolution
  bool loopsDone = false;
  DenseMap<const Loop *, int64_t> counted;  // the most back edges the loop takes (the least constant exit count)
  DenseMap<std::pair<const Loop *, const BasicBlock *>, int64_t> exitAfter;  // exiting block with a constant exit count
  DenseSet<const Loop *> bounded;
};

struct FixCtx {
  DenseMap<const BasicBlock *, State> in;
  std::set<std::pair<unsigned, const BasicBlock *>> wl;
  DenseSet<std::pair<const BasicBlock *, const BasicBlock *>> edges;
};

struct Frame {
  FuncInfo *fi = nullptr;
  int ctx = 0;
  std::vector<AV> env;
  std::vector<AV> varargs;
  std::vector<AV> args;
  DenseMap<const BasicBlock *, Marks> condMarks;
  DenseMap<const BasicBlock *, bool> condStrict;  // condition is not a mere CR/LF / end-of-string / length test
  // ctl*: every condition the block is control dependent on (used for implicit flows and doubts);
  // guard*: only conditions evaluated on every path to the block (used to call a use / copy "checked")
  Marks inherited, inheritedStrict, dyn, ctl, ctlStrict;
  Marks inheritedGuard, inheritedGuardStrict, guard, guardStrict;
  Marks inheritedDctl, dctl, dynDef;                 // definite counterparts of inherited / ctl / dyn
  DenseMap<const BasicBlock *, Marks> condDM;        // definite labels of the block's branch condition
  DenseMap<const BasicBlock *, Marks> dynAt;  // exits of callees that depended on the input, by calling block
  // value of a tested load on the paths of each label view at its last execution: (label, view generation, value)
  DenseMap<const Instruction *, SmallVector<std::tuple<uint32_t, uint64_t, AV>, 2>> lstash;
  Frame *parent = nullptr;
  const Instruction *site = nullptr;
  const BasicBlock *curBB = nullptr;
  FixCtx *fix = nullptr;
  bool wantResult = false;  // the caller tests, stores or returns the result (the views record returned values)
  // path-exact phase: sequence number of each block's last execution, iteration of each loop (back edges taken since
  // its last entry), and the block in which the fixpoint phase began (see countedExit)
  DenseMap<const BasicBlock *, uint64_t> p1last;
  DenseMap<const Loop *, int64_t> p1iter;
  const BasicBlock *switchB = nullptr;
};

struct Finding {
  std::string file;
  unsigned line;
  std::string kind;
  bool must;
  json::Object detail;
  bool san = false;  // a record of a sanitizer that suppressed a claim (tier "sanitized"), never a warning
  // must candidates: the clean input labels and the use with its calling context (innermost first), for crCheck
  std::vector<uint32_t> crLabs;
  std::vector<std::pair<int, const Instruction *>> useChain;
};

// Doubts that a step of the program itself introduces to neutralise or validate the input: a test of
// its bytes, a modification, a filter, a replacement, an argument position that is not parsed.
const uint32_t SAN_BITS = W_CHECKED | W_GUARD | W_GUARDCOPY | W_OVERWRITE | W_FOUNDCHAR | W_TRANSFORM | W_FILTERED |
                          W_SELECTED | W_ARGPOS | W_NOTSHELL;

struct Ret {
  bool returns = false;
  AV val;
  Marks guard;     // conditions on which some return may depend
  Marks guardDef;  // conditions on which every return depends
};

struct Options {
  uint64_t steps = 3000000;       // per root
  uint64_t moduleSteps = 40000000;
  unsigned depth = 40;
  unsigned recursion = 3;
  unsigned detVisits = 64;
  double seconds = 120;
  bool stats = false;
};

class Analyzer {
public:
  Analyzer(Module &m, const Options &o) : M(m), DL(m.getDataLayout()), opt(o) {
    PS = DL.getPointerSize();
    windows = StringRef(M.getTargetTriple()).contains("windows") || StringRef(M.getTargetTriple()).contains("mingw");
    for (const Function &F : M) {
      StringRef n = F.getName();
      if (n == "SetDllDirectoryA" || n == "SetDllDirectoryW" || n == "SetDefaultDllDirectories" || n == "AddDllDirectory")
        dllSearchChanged = true;
      // the program changes its own environment (and so the PATH its commands are searched in)
      if ((n == "setenv" || n == "putenv" || n == "unsetenv" || n == "clearenv" || n == "_putenv" || n == "_wputenv" || n == "_putenv_s" ||
           n == "_wputenv_s" || n == "SetEnvironmentVariableA" || n == "SetEnvironmentVariableW") && !F.use_empty())
        envChanged = true;
      // ... or its current directory (searched first on Windows)
      if ((n == "chdir" || n == "_chdir" || n == "_wchdir" || n == "fchdir" || n == "SetCurrentDirectoryA" || n == "SetCurrentDirectoryW") && !F.use_empty())
        envChanged = true;
    }
    for (const GlobalVariable &G : M.globals()) {
      StringRef n = G.getName();
      bool direct = n == "environ" || n == "__environ" || n == "_environ" || n == "_wenviron";
      bool imported = n == "__imp__environ" || n == "__imp___environ" || n == "__imp__wenviron";   // mingw: through the import pointer
      if (!direct && !imported) continue;
      for (const User *u : G.users()) {
        if (auto *st = dyn_cast<StoreInst>(u)) if (st->getPointerOperand() == &G) envChanged = true;
        if (imported) if (auto *ld = dyn_cast<LoadInst>(u))
          for (const User *lu : ld->users()) if (auto *st = dyn_cast<StoreInst>(lu)) if (st->getPointerOperand() == ld) envChanged = true;
      }
    }
  }
  void run();
  void emit(raw_ostream &os);

private:
  Module &M;
  const DataLayout &DL;
  Options opt;
  unsigned PS;
  bool windows = false, dllSearchChanged = false, envChanged = false;
  std::vector<ObjInfo> objs;
  std::map<std::tuple<int, const Value *, int>, int> objIndex;
  std::map<std::pair<int, int64_t>, int> fieldIndex;
  std::vector<std::shared_ptr<ObjState>> defaults;
  std::map<std::pair<int, const Value *>, int> ctxIndex;
  std::vector<std::pair<int, const Value *>> ctxs;
  std::vector<LabelInfo> labels;
  std::map<std::pair<const Instruction *, std::string>, uint32_t> labelIndex;
  std::vector<std::string> prefixes;
  std::map<std::string, int> prefixIndex;
  std::map<std::string, int64_t> litIds;  // string literals compared against tested values
  DenseMap<const Function *, std::unique_ptr<FuncInfo>> finfo;
  std::vector<Frame *> frames;
  std::vector<const Function *> stack;
  DenseSet<const Function *> visited;
  bool mainRoot = false, aborted = false, openProgram = false;
  uint64_t steps = 0, totalSteps = 0;
  std::chrono::steady_clock::time_point started;
  std::map<std::pair<int, const Instruction *>, std::vector<Finding>> cur;  // last evaluation per context
  std::map<std::tuple<std::string, unsigned, std::string>, Finding> out;
  unsigned rootsRun = 0, rootsAborted = 0;
  // ---- sanitizer positions (only for the "sanitized" records; they never decide a tier)
  struct SanNote { uint32_t bit; std::string file; unsigned line, col; };
  std::map<uint32_t, std::vector<SanNote>> sanPos;  // label -> steps that put it in doubt, by doubt bit
  const Instruction *recI = nullptr;                // instruction being executed (for the notes)
  uint32_t callDoubt = 0;                           // doubt of the library call being modelled (W_COUNT)
  SmallVector<std::pair<int, TSet>, 4> touched;     // objects it changed, with their labels before the change
  void noteSan(uint32_t id, uint32_t bits, const Instruction *I) {
    bits &= SAN_BITS;
    if (!bits || !I) return;
    const DebugLoc &d = I->getDebugLoc();
    std::string file; unsigned line;
    if (!loc(*I, file, line)) return;
    unsigned col = d ? d.getCol() : 0;
    auto &v = sanPos[id];
    for (uint32_t b = 1; b; b <<= 1) {
      if (!(bits & b)) continue;
      unsigned n = 0; bool dup = false;
      for (const SanNote &x : v) if (x.bit == b) { ++n; dup |= x.line == line && x.file == file && x.col == col; }
      if (!dup && n < 4) v.push_back(SanNote{b, file, line, col});
    }
  }
  uint32_t notedBits(uint32_t id) const {
    auto it = sanPos.find(id);
    uint32_t b = 0;
    if (it != sanPos.end()) for (const SanNote &x : it->second) b |= x.bit;
    return b;
  }
  // After an instruction: the doubt bits it added to labels of the objects it changed are noted at it.
  void noteTouched(State &S) {
    for (auto &t : touched) {
      const TSet &now = get(S, t.first).taint;
      for (const TL &l : now) {
        auto o = std::find_if(t.second.begin(), t.second.end(), [&](const TL &x) { return x.id == l.id; });
        uint32_t add = l.why & SAN_BITS;
        if (o != t.second.end()) add &= ~o->why;
        else add &= ~notedBits(l.id);  // a label new to the object: only doubts it has not had anywhere
        if (add) noteSan(l.id, add, recI);
      }
    }
    touched.clear();
  }

  // ---- tables
  int ctxFor(int parent, const Value *site) {
    auto k = std::make_pair(parent, site);
    auto it = ctxIndex.find(k);
    if (it != ctxIndex.end()) return it->second;
    ctxs.push_back(k);
    return ctxIndex[k] = (int)ctxs.size() - 1;
  }
  static unsigned elemWidth(Type *T) {
    while (auto *A = dyn_cast<ArrayType>(T)) T = A->getElementType();
    if (auto *I = dyn_cast<IntegerType>(T)) { unsigned w = I->getBitWidth() / 8; return (w == 1 || w == 2 || w == 4) ? w : 0; }
    return 0;
  }
  int objFor(ObjKind k, const Value *site, int ctx) {
    auto key = std::make_tuple((int)k, site, ctx);
    auto it = objIndex.find(key);
    if (it != objIndex.end()) return it->second;
    ObjInfo o{k, site, ctx, 0, 0, false, false, false, 0};
    if (k == O_ALLOCA) {
      auto *A = cast<AllocaInst>(site);
      uint64_t n = 1;
      if (auto *C = dyn_cast<ConstantInt>(A->getArraySize())) n = C->getZExtValue(); else n = 0;
      o.size = n * DL.getTypeAllocSize(A->getAllocatedType());
      o.ew = elemWidth(A->getAllocatedType());
    } else if (k == O_GLOBAL) {
      auto *G = cast<GlobalVariable>(site);
      if (G->getValueType()->isSized()) o.size = DL.getTypeAllocSize(G->getValueType());
      o.ew = elemWidth(G->getValueType());
      o.constant = G->isConstant();
      o.externVisible = !G->hasLocalLinkage();
      o.unnamedAddr = G->hasGlobalUnnamedAddr();
    } else if (k == O_FUNC) {
      o.constant = true;
      o.unnamedAddr = cast<Function>(site)->hasGlobalUnnamedAddr();
    }
    objs.push_back(o);
    defaults.push_back(nullptr);
    return objIndex[key] = (int)objs.size() - 1;
  }
  int fieldObj(int parent, int64_t off) {
    if (off == UNK || objs[parent].depth >= 3) return -1;
    auto k = std::make_pair(parent, off);
    auto it = fieldIndex.find(k);
    if (it != fieldIndex.end()) return it->second;
    ObjInfo o{O_PARAM, objs[parent].site, objs[parent].ctx, 0, 0, false, false, false, objs[parent].depth + 1};
    objs.push_back(o);
    defaults.push_back(nullptr);
    return fieldIndex[k] = (int)objs.size() - 1;
  }
  bool strongObj(int id) const { ObjKind k = objs[id].kind; return k == O_ALLOCA || k == O_GLOBAL || k == O_HEAP; }
  bool summaryObj(int id) const { ObjKind k = objs[id].kind; return k == O_HEAPSUM || k == O_PARAM; }
  bool readOnlyObj(int id) const { return objs[id].kind == O_FUNC || (objs[id].kind == O_GLOBAL && objs[id].constant); }
  int prefixId(const std::string &s) {
    auto it = prefixIndex.find(s);
    if (it != prefixIndex.end()) return it->second;
    prefixes.push_back(s);
    return prefixIndex[s] = (int)prefixes.size() - 1;
  }
  bool loc(const Instruction &I, std::string &file, unsigned &line) {
    const DebugLoc &d = I.getDebugLoc();
    if (!d || !d.getLine()) return false;
    auto *scope = cast<DIScope>(d.getScope());
    StringRef fn = scope->getFilename();
    if (fn.empty()) return false;
    SmallString<256> path;
    if (!sys::path::is_absolute(fn)) path = scope->getDirectory();
    sys::path::append(path, fn);
    sys::path::remove_dots(path, true);
    file = path.str().str();
    line = d.getLine();
    return true;
  }
  std::map<std::string, Cons> pathCond(Frame &fr, const BasicBlock *B);
  // ---- infeasible input-to-use paths through flags (see infeasibleFlow)
  std::map<std::tuple<uint32_t, int, const Instruction *>, bool> infeasCache;
  bool decodeEdge(const BasicBlock *D, const BasicBlock *S, EdgeTest &t);
  void edgeTests(FuncInfo *fi, const BasicBlock *U, std::vector<EdgeTest> &out);
  static bool reaches(const BasicBlock *from, const BasicBlock *to);
  static bool reachesAvoiding(const Instruction *A, const BasicBlock *T, const BasicBlock *P);
  std::map<std::tuple<uint32_t, int, const Instruction *>, bool> loopCache;
  bool loopSeparatedAt(const LabelInfo &li, const Function *G, const BasicBlock *UB, const Instruction *UI);
  std::map<std::pair<const Function *, const Value *>, bool> globalWriters;
  bool writesGlobal(const Function *F, const GlobalVariable *G, unsigned depth);
  std::map<std::pair<const Function *, unsigned>, bool> paramWriters;
  bool paramWritesComputed(const Function *F, unsigned n, unsigned depth);
  bool loopWritten(const LoadInst *Ld, const Loop *L);
  bool counterRulesOut(FuncInfo *fi, const Instruction *A, const BasicBlock *X, const BasicBlock *UB, ArrayRef<const Loop *> both);
  bool loopSeparated(uint32_t lid, Frame &fr, const Instruction *useI);
  static bool testHolds(const EdgeTest &t, const Cand &c);
  Cand candOf(const Value *V);
  bool valueImpossible(const Value *X, const std::vector<const EdgeTest *> &tests, const Instruction *A, const LabelInfo &li, unsigned depth, const Instruction *useI = nullptr);
  static bool bypasses(const Instruction *A, const Instruction *U, const BasicBlock *T);
  bool infeasibleAt(const LabelInfo &li, const Function *G, const BasicBlock *U, const Instruction *useI);
  bool infeasibleFlow(uint32_t lid, Frame &fr, const Instruction *useI);
  const std::vector<Fact> &edgeFacts(FuncInfo *fi, const BasicBlock *B);
  void edgeConstraint(FuncInfo *fi, const BasicBlock *X, const BasicBlock *D, std::vector<Fact> &out);
  bool constText(const Value *V, std::string &out);
  std::string exprKey(FuncInfo *fi, const BasicBlock *tester, const Value *X, bool &scoped, unsigned depth);
  std::map<std::pair<const Value *, std::pair<int64_t, unsigned>>, int> paramCopies;
  int paramCopy(const AllocaInst *AI, int64_t off, const LoadInst *L);
  DenseMap<const Function *, bool> getterCache;
  bool getterLike(const Function *F);
  std::string valueKeyIn(Frame *q, const Value *V, const BasicBlock *at, unsigned depth);
  std::string resolveArgs(Frame *p, const std::string &k, unsigned depth);
  std::string factKey(Frame *p, const Fact &t);
  std::map<std::tuple<uint32_t, int, const BasicBlock *>, bool> predCache;
  bool correlatedByPreds(Frame &fr, const BasicBlock *B, uint32_t lid);
  bool benignCond(Frame &fr, const Value *cond, unsigned depth = 0);
  uint32_t labelFor(Frame &fr, const Instruction &I, const std::string &api, const std::string &cls) {
    std::map<std::string, Cons> pc = pathCond(fr, I.getParent());
    std::string ser;
    for (auto &kv : pc) ser += kv.first + "=" + kv.second.str() + ";";
    auto key = std::make_pair(&I, ser);
    std::vector<std::pair<int, const Instruction *>> cc{{fr.ctx, &I}};
    for (Frame *p = &fr; p && p->site && p->parent; p = p->parent) cc.push_back({p->parent->ctx, p->site});
    auto it = labelIndex.find(key);
    if (it != labelIndex.end()) {
      if (labels[it->second].cchain != cc) labels[it->second].multiCtx = true;
      justCreated.push_back(it->second);
      return it->second;
    }
    LabelInfo l{&I, api, cls, "", 0, "", pc, {}};
    l.cchain = cc;
    l.tracked = trackedLabels < 400;
    trackedLabels += l.tracked;
    l.chain.push_back({I.getFunction(), &I});
    for (Frame *p = &fr; p && p->site; p = p->parent) l.chain.push_back({p->site->getFunction(), p->site});
    loc(I, l.file, l.line);
    labels.push_back(l);
    justCreated.push_back((uint32_t)labels.size() - 1);
    return labelIndex[key] = (uint32_t)labels.size() - 1;
  }

  // ---- label views (see LabelMem, LabelView): memory on the paths on which a label was created
  std::vector<uint32_t> justCreated;  // labels created by the instruction being executed
  unsigned trackedLabels = 0;
  uint64_t genCounter = 0;
  bool preciseWrite = false;          // the object change being made is recorded exactly (no "dirty")
  const Value *storeSrc = nullptr;    // SSA value being stored by the store instruction being executed
  void createViews(State &S) {
    if (justCreated.empty()) return;
    // certain reachability: the input event happened on this path (for the first time, or again)
    Marks once;
    for (uint32_t l : justCreated) marksAdd(once, l);
    for (uint32_t l : once) {
      if (marksHas(S.created, l)) marksRemove(S.fresh, l);
      else { marksAdd(S.created, l); marksAdd(S.fresh, l); }
    }
    auto snap = std::make_shared<const ObjMap>(S.m);
    for (uint32_t l : justCreated) {
      if (!labels[l].tracked) continue;
      auto v = std::make_shared<LabelMem>();
      v->snaps.push_back(snap);
      v->gen = ++genCounter;
      LabelView lv;
      lv.alts.push_back(v);
      S.since[l] = std::move(lv);
    }
    justCreated.clear();
  }
  static LabelMem &own(std::shared_ptr<LabelMem> &p) {
    if (p.use_count() > 1) p = std::make_shared<LabelMem>(*p);
    return *p;
  }
  // a value that can decide a test: an integer constant, one of a few integers, a non-null address
  static bool decisive(const AV &v) {
    return v.isInt() || (v.k == AV::Top && !v.alts.empty()) || (v.isPtr() && !v.mayNull && !v.unk && !v.pts.empty());
  }
  // the value part of a decisive value (labels and marks do not decide tests)
  static AV bare(const AV &v) {
    AV r;
    r.k = v.k; r.iv = v.iv; r.alts = v.alts; r.pts = v.pts; r.mayNull = v.mayNull; r.unk = v.unk;
    return r;
  }
  static bool sameValue(const AV &a, const AV &b) {
    return a.k == b.k && a.iv == b.iv && a.alts == b.alts && a.pts == b.pts && a.mayNull == b.mayNull && a.unk == b.unk;
  }
  // ---- pseudo cells: the value of an SSA value of one activation (context) on the paths of a view alternative
  std::map<std::pair<int, const Value *>, int> pseudoIndex;
  std::vector<int> pseudoCtx;  // context of pseudo cell -(id + 1)
  int pseudoId(int ctx, const Value *V) {
    auto k = std::make_pair(ctx, V);
    auto it = pseudoIndex.find(k);
    if (it != pseudoIndex.end()) return it->second;
    pseudoCtx.push_back(ctx);
    return pseudoIndex[k] = -(int)pseudoCtx.size();
  }
  int pseudoFind(int ctx, const Value *V) const {
    auto it = pseudoIndex.find(std::make_pair(ctx, V));
    return it == pseudoIndex.end() ? 0 : it->second;
  }
  static std::tuple<int, int64_t, unsigned> pseudoKey(int pid) { return std::make_tuple(pid, (int64_t)0, 0u); }
  // sets (decisive v) or forgets the pseudo cell pid in alternative i of a view
  static void setPseudo(LabelView &LV, unsigned i, int pid, const AV &v) {
    auto key = pseudoKey(pid);
    const LabelMem &E = *LV.alts[i];
    auto w = E.wr.find(key);
    if (decisive(v)) {
      if (w != E.wr.end() && !w->second.second && sameValue(w->second.first, v)) return;
      own(LV.alts[i]).wr[key] = {bare(v), false};
    } else if (w != E.wr.end()) own(LV.alts[i]).wr.erase(key);
  }
  // alternatives are kept apart by the values of their pseudo cells
  static bool sameKey(const LabelMem &a, const LabelMem &b) {
    auto x = a.wr.begin(), y = b.wr.begin();
    for (;;) {
      while (x != a.wr.end() && std::get<0>(x->first) < 0 && x->second.second) ++x;
      while (y != b.wr.end() && std::get<0>(y->first) < 0 && y->second.second) ++y;
      bool ex = x == a.wr.end() || std::get<0>(x->first) >= 0, ey = y == b.wr.end() || std::get<0>(y->first) >= 0;
      if (ex || ey) return ex == ey;
      if (x->first != y->first || !sameValue(x->second.first, y->second.first)) return false;
      ++x; ++y;
    }
  }
  bool joinMem(std::shared_ptr<LabelMem> &a, const LabelMem &B);
  void collapseView(LabelView &LV) {
    LV.collapsed = true;
    while (LV.alts.size() > 1) { std::shared_ptr<LabelMem> b = LV.alts.back(); LV.alts.pop_back(); joinMem(LV.alts[0], *b); }
  }
  // merges alternatives with the same pseudo cell values (after pseudo cells changed)
  void canonView(LabelView &LV) {
    for (unsigned i = 0; i < LV.alts.size(); ++i)
      for (unsigned j = i + 1; j < LV.alts.size();) {
        if (LV.collapsed || sameKey(*LV.alts[i], *LV.alts[j])) { std::shared_ptr<LabelMem> b = LV.alts[j]; LV.alts.erase(LV.alts.begin() + j); joinMem(LV.alts[i], *b); }
        else ++j;
      }
    if (LV.alts.size() > VIEW_ALTS) collapseView(LV);
  }
  // object `id` was changed in a way the views do not record
  void viewsDirty(State &S, int id) {
    for (auto &kv : S.since)
      for (auto &ap : kv.second.alts) {
        const LabelMem &E = *ap;
        auto lo = E.wr.lower_bound(std::make_tuple(id, INT64_MIN, 0u));
        bool hasWr = lo != E.wr.end() && std::get<0>(lo->first) == id;
        if (E.isDirty(id) && !hasWr) continue;
        LabelMem &M = own(ap);
        auto it = std::lower_bound(M.dirty.begin(), M.dirty.end(), id);
        if (it == M.dirty.end() || *it != id) M.dirty.insert(it, id);
        auto a = M.wr.lower_bound(std::make_tuple(id, INT64_MIN, 0u));
        while (a != M.wr.end() && std::get<0>(a->first) == id) a = M.wr.erase(a);
      }
  }
  // exact store of v to [off, off+size) of object id. Only values that can decide a test (integer constants,
  // one of a few integers, non-null addresses) are recorded; any other value makes the object dirty without
  // forgetting the recorded cells it does not overlap (their values stay exactly known). The stored SSA value
  // (storeSrc) is evaluated on the paths of each alternative (a call result, a returned value).
  // (offset in its object, size) of every load that the terminator of its block tests, as written in the code
  std::set<std::pair<int64_t, unsigned>> flagShapes;
  bool flagShapesDone = false;
  bool flagShape(int64_t off, unsigned size) {
    if (!flagShapesDone) {
      flagShapesDone = true;
      for (const Function &F : M) {
        if (F.isDeclaration()) continue;
        for (const Instruction *L : info(&F)->shapeLoads) {
          auto *LI = cast<LoadInst>(L);
          if (!LI->getType()->isSized()) continue;
          APInt o(DL.getIndexSizeInBits(LI->getPointerAddressSpace()), 0);
          LI->getPointerOperand()->stripAndAccumulateConstantOffsets(DL, o, true);
          flagShapes.insert({o.getSExtValue(), (unsigned)DL.getTypeStoreSize(LI->getType())});
        }
      }
    }
    return flagShapes.count({off, size}) != 0;
  }
  void viewsRecord(Frame &fr, State &S, int id, int64_t off, unsigned size, const AV &v0) {
    // only a value that can decide a test, in a cell of the shape of a tested load, is recorded
    bool shape = flagShape(off, size);
    auto key = std::make_tuple(id, off, size);
    const Value *src = storeSrc;
    for (auto &kv : S.since)
      for (auto &ap : kv.second.alts) {
        AV v = v0;
        if (src && shape) { AV a = altValue(fr, kv.first, *ap, src, recI, 0); if (decisive(a)) v = a; }
        bool constant = shape && decisive(v);
        const LabelMem &E = *ap;
        bool overlap = false;
        for (auto a = E.wr.lower_bound(std::make_tuple(id, INT64_MIN, 0u)); a != E.wr.end() && std::get<0>(a->first) == id; ++a)
          if (std::get<1>(a->first) < off + (int64_t)size && std::get<1>(a->first) + (int64_t)std::get<2>(a->first) > off) { overlap = true; break; }
        if (constant) {
          auto w = E.wr.find(key);
          if (w != E.wr.end() && !w->second.second && sameValue(w->second.first, v)) continue;
        } else if (!overlap && E.isDirty(id)) continue;
        LabelMem &M = own(ap);
        bool partial = false;
        if (overlap) {
          auto a = M.wr.lower_bound(std::make_tuple(id, INT64_MIN, 0u));
          while (a != M.wr.end() && std::get<0>(a->first) == id) {
            int64_t o = std::get<1>(a->first); unsigned z = std::get<2>(a->first);
            if (o < off + (int64_t)size && o + (int64_t)z > off) {
              if (!(o >= off && o + (int64_t)z <= off + (int64_t)size)) partial = true;
              a = M.wr.erase(a);
            } else ++a;
          }
        }
        bool rec = constant && M.wr.size() < 64;
        if (partial || !rec) { auto it = std::lower_bound(M.dirty.begin(), M.dirty.end(), id); if (it == M.dirty.end() || *it != id) M.dirty.insert(it, id); }
        if (rec) M.wr[key] = {bare(v), false};
      }
  }
  static AV cellValue(const ObjState &os, int64_t off, unsigned size) {
    AV r;
    auto it = os.cells.find(off);
    if (it != os.cells.end() && it->second.size == size) r = it->second.v;
    else {
      for (auto &kv : os.cells) if (kv.first < off + (int64_t)size && kv.first + kv.second.size > off) return AV::top();
      r = absentValue(os, off, size, false);
    }
    if (!os.smash.isBot()) avJoin(r, os.smash);
    return r.isBot() ? AV::top() : r;
  }
  // value of a cell on the paths of a label view alternative (Top: not known)
  AV viewValue(const LabelMem &E, int id, int64_t off, unsigned size) {
    auto key = std::make_tuple(id, off, size);
    auto w = E.wr.find(key);
    if (w != E.wr.end() && !w->second.second) return w->second.first;
    if (id < 0) return AV::top();
    for (auto a = E.wr.lower_bound(std::make_tuple(id, INT64_MIN, 0u)); a != E.wr.end() && std::get<0>(a->first) == id; ++a)
      if (a->first != key && std::get<1>(a->first) < off + (int64_t)size && std::get<1>(a->first) + (int64_t)std::get<2>(a->first) > off) return AV::top();
    if (E.isDirty(id) || E.overflow || E.snaps.empty()) return AV::top();
    AV r = w != E.wr.end() ? w->second.first : AV();
    for (auto &sn : E.snaps) {
      auto it = sn->find(id);
      avJoin(r, cellValue(it == sn->end() ? *defaultState(id) : *it->second, off, size));
    }
    return r.isBot() ? AV::top() : bare(r);
  }
  AV altValue(Frame &fr, uint32_t lab, const LabelMem &E, const Value *V, const Instruction *at, unsigned depth);
  void recordPhis(Frame &fr, const BasicBlock *pred, const BasicBlock *succ, State &S);
  void viewsAtReturn(Frame &fr, State &S, const BasicBlock *B);
  bool joinMaps(ObjMap &a, const ObjMap &b);
  bool joinViews(State &a, const State &b);

  // ---- state access
  void materialise(ObjState &s, const Constant *C, int64_t off);
  const std::shared_ptr<ObjState> &defaultState(int id) {
    if (!defaults[id]) {
      auto s = std::make_shared<ObjState>();
      if (objs[id].kind == O_GLOBAL) {
        auto *G = cast<GlobalVariable>(objs[id].site);
        if (G->hasInitializer() && (G->isConstant() || (mainRoot && (!openProgram || G->hasLocalLinkage()))) && !G->isInterposable()) materialise(*s, G->getInitializer(), 0);
        else s->vague = true;
      } else if (objs[id].kind != O_ALLOCA && objs[id].kind != O_HEAP) s->vague = true;
      defaults[id] = s;
    }
    return defaults[id];
  }
  bool uninitDefault(int id) const { return objs[id].kind == O_ALLOCA || objs[id].kind == O_HEAP; }
  const ObjState &get(const State &S, int id) {
    auto it = S.m.find(id);
    return it == S.m.end() ? *defaultState(id) : *it->second;
  }
  ObjState &mut(State &S, int id) {
    if (!preciseWrite && !S.since.empty()) viewsDirty(S, id);
    if (recI && std::find_if(touched.begin(), touched.end(), [&](const std::pair<int, TSet> &t) { return t.first == id; }) == touched.end()) {
      auto it = S.m.find(id);
      touched.push_back({id, it == S.m.end() || !it->second ? defaultState(id)->taint : it->second->taint});
    }
    auto &p = S.m[id];
    if (!p) p = std::make_shared<ObjState>(*defaultState(id));
    else if (p.use_count() > 1) p = std::make_shared<ObjState>(*p);
    p->alts.clear();  // any change ends the validity of per-path contents recorded at the last merge
    return *p;
  }
  bool joinState(State &a, const State &b) {
    bool c = marksJoin(a.checked, b.checked);
    if ((a.unknownSeen | b.unknownSeen) != a.unknownSeen) { a.unknownSeen |= b.unknownSeen; c = true; }
    // certain reachability (every continuation): input bytes that one side of the merge holds while the other side,
    // on which the same input event happened, lacks them, doubts them or holds them at another position
    std::vector<std::pair<int, uint32_t>> flag;
    if (!a.created.empty() || !b.created.empty()) somePathFlags(a, b, flag);
    {
      Marks nf;
      for (uint32_t x : a.fresh) if (marksHas(b.fresh, x) || !marksHas(b.created, x)) marksAdd(nf, x);
      for (uint32_t x : b.fresh) if (!marksHas(a.created, x)) marksAdd(nf, x);
      c |= marksJoin(a.created, b.created);
      if (!(nf == a.fresh)) { a.fresh = std::move(nf); c = true; }
    }
    c |= joinMaps(a.m, b.m);
    c |= joinViews(a, b);
    for (auto &f : flag) { bool n = setSomePath(a, f.first, f.second); if (n && getenv("LEESA_DBG_SP")) errs() << "SOMEPATH obj " << f.first << " kind " << (int)objs[f.first].kind << " lab " << f.second << " at " << (recI ? where(recI) : std::string("?")) << "\n"; c |= n; }
    return c;
  }
  // Labels to mark W_SOMEPATH when b is joined into a (see joinState).
  void somePathFlags(const State &a, const State &b, std::vector<std::pair<int, uint32_t>> &flag) {
    auto differ = [&](const TL &x, const TL *y, const Marks &yCreated) {
      if (!y) return marksHas(yCreated, x.id);
      if ((x.why | y->why) & W_SOMEPATH) return false;  // sticky in tlMerge: the merge keeps it
      if ((x.why == 0) != (y->why == 0)) return true;
      if (x.why != 0) return false;                      // doubtful on both sides: the merge is doubtful
      if (x.from != y->from || x.conn != y->conn) return true;
      if (x.prefix != y->prefix) {
        if (x.prefix < 0 || y->prefix < 0) return true;
        // two known texts before the input: the operand reaches the input on both paths when neither holds a NUL
        if (prefixes[x.prefix].find('\0') != std::string::npos || prefixes[y->prefix].find('\0') != std::string::npos) return true;
      }
      return false;
    };
    auto find = [](const TSet &t, uint32_t id) -> const TL * { for (const TL &l : t) if (l.id == id) return &l; return nullptr; };
    auto visit = [&](int id) {
      const ObjState &oa = get(a, id), &ob = get(b, id);
      if (&oa == &ob || (oa.taint.empty() && ob.taint.empty())) return;
      for (const TL &x : oa.taint) if (differ(x, find(ob.taint, x.id), b.created)) {
        flag.push_back({id, x.id});
        if (getenv("LEESA_DBG_SP")) { const TL *y = find(ob.taint, x.id); errs() << " x why " << x.why << " from " << x.from << " pfx " << x.prefix << " end " << x.end << " conn " << x.conn;
          if (y) errs() << " | y why " << y->why << " from " << y->from << " pfx " << y->prefix << " end " << y->end << " conn " << y->conn; else errs() << " | y absent"; errs() << "\n"; }
      }
      for (const TL &y : ob.taint) if (!find(oa.taint, y.id) && marksHas(a.created, y.id)) { flag.push_back({id, y.id}); if (getenv("LEESA_DBG_SP")) errs() << " a lacks; a.inmap " << a.m.count(id) << " oa.taint " << oa.taint.size() << " y why " << y.why << " from " << y.from << "\n"; }
    };
    for (auto &kv : a.m) visit(kv.first);
    for (auto &kv : b.m) if (!a.m.count(kv.first)) visit(kv.first);
  }
  bool setSomePath(State &S, int id, uint32_t lab) {
    auto it = S.m.find(id);
    if (it == S.m.end() || !it->second) return false;
    bool need = false;
    for (const TL &l : it->second->taint) if (l.id == lab && !(l.why & W_SOMEPATH)) need = true;
    if (!need) return false;
    if (it->second.use_count() > 1) it->second = std::make_shared<ObjState>(*it->second);
    for (TL &l : it->second->taint) if (l.id == lab) l.why |= W_SOMEPATH;
    return true;
  }
  // The same for a value merged from x (on paths that created xc) and y (yc): its labels that one side lacks
  // while that side's paths created them, or that one side holds doubtfully.
  static void flagValueJoin(AV &r, const AV &x, const AV &y, const Marks &xc, const Marks &yc) {
    if (r.taint.empty() || x.isBot() || y.isBot()) return;
    auto find = [](const TSet &t, uint32_t id) -> const TL * { for (const TL &l : t) if (l.id == id) return &l; return nullptr; };
    for (TL &l : r.taint) {
      if (l.why & W_SOMEPATH) continue;
      const TL *px = find(x.taint, l.id), *py = find(y.taint, l.id);
      if ((px && !py && marksHas(yc, l.id)) || (!px && py && marksHas(xc, l.id)) || (px && py && (px->why == 0) != (py->why == 0))) l.why |= W_SOMEPATH;
    }
  }

  // ---- values
  AV shifted(AV a, int64_t d) {
    if (a.isPtr()) {
      for (PT &p : a.pts) p.off = (p.off == UNK || d == UNK) ? UNK : p.off + d;
      ptsNormalise(a.pts);
    } else if (a.isInt()) {
      if (d == UNK) { AV t = AV::top(); t.taint = a.taint; t.marks = a.marks; t.dm = a.dm; return t; }
      a.iv += d;
    }
    return a;
  }
  AV evalConst(const Constant *C);
  AV eval(Frame &fr, const Value *V) {
    if (auto *C = dyn_cast<Constant>(V)) return evalConst(C);
    auto it = fr.fi->idx.find(V);
    if (it == fr.fi->idx.end()) return AV::top();
    const AV &v = fr.env[it->second];
    return v.isBot() ? AV::top() : v;
  }
  void setVal(Frame &fr, const Value *V, AV v);
  void notifyUsers(Frame &fr, const Value *V);
  static bool exactPT(const AV &a, PT &p) {
    if (!a.isPtr() || a.pts.size() != 1 || a.unk || a.pts[0].off == UNK) return false;
    p = a.pts[0];
    return true;
  }
  bool exactStrong(const AV &a, PT &p) { return exactPT(a, p) && strongObj(p.obj); }

  // ---- memory
  AV readObj(State &S, int id, int64_t off, unsigned size, bool isPtrTy);
  AV memLoad(State &S, const AV &p, unsigned size, bool isPtrTy);
  AV loadTyped(State &S, const AV &p, Type *T);
  void writeObj(Frame &fr, State &S, int id, int64_t off, unsigned size, const AV &v, bool exact, bool byteLike, const AV &p);
  void memStore(Frame &fr, State &S, const AV &p, unsigned size, const AV &v, bool byteLike, bool isPtrTy);
  void storeTyped(Frame &fr, State &S, const AV &p, Type *T, const AV &v);
  void aliasWrite(State &S, unsigned size, bool isPtrTy);
  void unknownCall(State &S, ArrayRef<AV> args, bool internal);
  void havocReach(State &S, std::vector<int> work);
  void renameObj(State &S, int from, int to);
  bool kbBytes(const ObjState &s, int64_t lo, int64_t hi, std::string &out) {
    out.clear();
    if (lo < 0 || hi < lo) return false;
    for (int64_t i = lo; i < hi; ++i) { int b = s.kbAt(i); if (b < 0) return false; out.push_back((char)b); }
    return true;
  }
  bool strlenAt(const ObjState &s, int64_t off, unsigned w, int64_t &units) {
    if (off < 0) return false;
    for (units = 0; units < 4096; ++units) {
      bool zero = true;
      for (unsigned i = 0; i < w; ++i) { int b = s.kbAt(off + units * w + i); if (b < 0) return false; zero &= b == 0; }
      if (zero) return true;
    }
    return false;
  }
  // constant C string at an exactly known address; out holds the raw bytes without the terminator
  bool readCStr(State &S, const AV &p, unsigned w, std::string &out) {
    PT t;
    if (!exactPT(p, t) || p.mayNull) return false;
    if (!strongObj(t.obj)) return false;
    const ObjState &s = get(S, t.obj);
    if (!s.smash.isBot()) return false;
    int64_t n;
    if (!strlenAt(s, t.off, w, n)) return false;
    return kbBytes(s, t.off, t.off + n * w, out);
  }
  // Constant strings the operand holds: on every analysed path (all = true, one entry), or each on
  // at least one path into the last merge / for one of several constant targets (all = false).
  std::vector<std::string> constStrings(State &S, const AV &p, unsigned w, bool &all, bool *maybeChanged = nullptr) {
    std::vector<std::string> out;
    std::string raw;
    all = false;
    // a global still at its initializer after a call that could change it (see State::unknownSeen)
    if (p.isPtr() && maybeChanged)
      for (const PT &t : p.pts) {
        const ObjInfo &o = objs[t.obj];
        if (o.kind == O_GLOBAL && !o.constant && !S.m.count(t.obj) && ((S.unknownSeen & 2) || ((S.unknownSeen & 1) && o.externVisible))) *maybeChanged = true;
      }
    if (readCStr(S, p, w, raw)) { all = true; out.push_back(narrow(raw, w)); return out; }
    if (!p.isPtr() || p.unk || p.mayNull) return out;
    for (const PT &t : p.pts) {
      if (t.off == UNK || !strongObj(t.obj)) continue;
      const ObjState &s = get(S, t.obj);
      if (!s.smash.isBot()) continue;
      std::vector<std::string> c = s.alts;
      if (c.empty()) { int64_t n; std::string b; if (strlenAt(s, t.off, w, n) && kbBytes(s, t.off, t.off + n * w, b)) out.push_back(narrow(b, w)); continue; }
      for (const std::string &x : c) {
        // the alternative must contain a complete string starting at t.off
        std::string b;
        bool done = false;
        for (size_t i = (size_t)t.off; i + w <= x.size(); i += w) {
          bool zero = true;
          for (unsigned j = 0; j < w; ++j) zero &= x[i + j] == 0;
          if (zero) { done = true; break; }
          b.append(x, i, w);
        }
        if (done && t.off >= 0) out.push_back(narrow(b, w));
      }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
  }
  // true if no branch decides whether the block runs, here and in every calling frame
  bool unconditional(Frame &fr, const BasicBlock *B) {
    const BasicBlock *blk = B;
    for (Frame *p = &fr; p; p = p->parent) {
      auto it = p->fi->cd.find(blk);
      if (it != p->fi->cd.end() && !it->second.empty()) return false;
      if (!p->site) break;
      blk = p->site->getParent();
    }
    return true;
  }
  static std::string narrow(const std::string &raw, unsigned w) {
    if (w <= 1) return raw;
    std::string r;
    for (size_t i = 0; i + w <= raw.size(); i += w) {
      bool hi = false;
      for (unsigned j = 1; j < w; ++j) hi |= raw[i + j] != 0;
      r.push_back(hi || (raw[i] & 0x80) ? '?' : raw[i]);
    }
    return r;
  }
  Marks objMarks(State &S, const AV &p) {
    Marks m = p.marks;
    if (p.isPtr()) for (const PT &t : p.pts) { const ObjState &o = get(S, t.obj); marksJoin(m, tsIds(o.taint)); marksJoin(m, o.marks); }
    return m;
  }
  Marks objDM(State &S, const AV &p) {
    Marks m = p.dm;
    if (p.isPtr()) for (const PT &t : p.pts) { const ObjState &o = get(S, t.obj); marksJoin(m, tsIds(o.taint)); marksJoin(m, o.dm); }
    return m;
  }
  void derive(State &S, AV &r, const AV &p) { marksJoin(r.marks, objMarks(S, p)); marksJoin(r.dm, objDM(S, p)); }
  void ctlWrite(Frame &fr, State &S, const AV &d, const AV *src) {
    // contents written under input-dependent control (or copied from such contents) depend on the input
    if (!d.isPtr()) return;
    Marks m = fr.ctl, dm = fr.dctl;
    if (src && src->isPtr()) for (const PT &t : src->pts) { marksJoin(m, get(S, t.obj).marks); marksJoin(dm, get(S, t.obj).dm); }
    if (m.empty() && dm.empty()) return;
    for (const PT &t : d.pts) if (!readOnlyObj(t.obj)) {
      bool need = false;
      for (uint32_t x : m) need |= !marksHas(get(S, t.obj).marks, x);
      for (uint32_t x : dm) need |= !marksHas(get(S, t.obj).dm, x);
      if (need) { ObjState &o = mut(S, t.obj); marksJoin(o.marks, m); marksJoin(o.dm, dm); }
    }
  }
  // endCap: exclusive upper bound of the destination offsets the copy can write; 0: the operation has no
  // limit of its own; -1: it has a limit that is not known
  // how: 0 the bytes keep their distance from the source position sp; 1 the input starts exactly at pos (a scanned
  // token); 2 the input lies somewhere in the one string that the operation writes from pos on
  void addLabels(Frame &fr, ObjState &D, int dobj, bool definite, int64_t pos, const std::string *dpfx, const PT &sp, const TSet &st, uint32_t extra, const AV *srcv, int64_t endCap = 0, int how = 0);
  uint32_t reach(const ObjState &os, int obj, const PT &t, unsigned w, const TL &l, bool &skip);
  // Labels of the source object that a string copy starting at target t of s can carry: if the source
  // is a completely known constant string (its terminator lies in known bytes), input that starts at
  // or after that terminator is not part of the copied string.
  TSet copiedLabels(State &S, const AV &s, const PT &t, unsigned w, const AV *limit) {
    (void)limit;
    const ObjState &os = get(S, t.obj);
    TSet st;
    std::string raw;
    bool known = !os.taint.empty() && readCStr(S, s, w, raw);
    int64_t end = known ? t.off + (int64_t)raw.size() : 0;
    for (const TL &l0 : os.taint) {
      if (known && l0.prefix != -2 && l0.from >= end) continue;  // behind the terminator of a completely known string
      bool skip = false;
      uint32_t doubt = reach(os, t.obj, t, w, l0, skip);
      if (skip) continue;  // the input lies entirely before the start of the copied string
      // a start at an offset computed from the input itself (b + strlen(b), a scanning loop) may be its end
      if (t.off == UNK && marksHas(s.marks, l0.id)) doubt |= W_POS;
      TL l = l0;
      l.why |= doubt;
      if (!doubt && l.prefix == -1 && t.off != UNK && t.off >= 0 && t.off < l.from && l.from - t.off < 4096) {
        // the bytes between the start of the copy and the input are known now: hand them on as the text
        // that precedes the input in the copy (only the part from t.off on is ever used)
        std::string text((size_t)t.off, 'x'), gap;
        if (kbBytes(os, t.off, l.from, gap)) l.prefix = prefixId(text + gap);
      }
      st.push_back(l);
    }
    return st;
  }
  void strCopy(Frame &fr, State &S, const AV &d, const AV &s, bool cat, unsigned w, const AV *limit, bool pad);
  void memCopy(Frame &fr, State &S, const AV &d, const AV &s, const AV &n);
  void memSet(Frame &fr, State &S, const AV &d, const AV &c, const AV &n);
  // bytes: the most bytes the input API can store (UNK: a size that is not known; 0: the API has no limit)
  void taintWrite(Frame &fr, State &S, const AV &d, uint32_t label, uint32_t extra, int64_t bytes = UNK);
  void forgetFrom(State &S, const AV &d);

  // ---- calls
  AV handleCall(Frame &fr, State &S, const CallBase &CB, bool &dead);
  AV callDefined(Frame &fr, State &S, const CallBase &CB, const Function *F, ArrayRef<AV> args, bool &returns);
  AV callExternal(Frame &fr, State &S, const CallBase &CB, const Function *F, ArrayRef<AV> args, bool &returns);
  AV newHeap(Frame &fr, State &S, const CallBase &CB, const AV &size, bool mayNull, bool zeroed);
  bool cxxModel(Frame &fr, State &S, const CallBase &CB, const std::string &name, ArrayRef<AV> args, AV &ret);
  bool rbInsert(State &S, ArrayRef<AV> args);
  bool rbStep(State &S, const AV &x, bool inc, AV &ret);
  AV fmtCall(Frame &fr, State &S, const CallBase &CB, const FmtApi &api, const std::string &name, ArrayRef<AV> args);
  void sinkCall(Frame &fr, State &S, const CallBase &CB, const SinkApi &api, const std::string &name, ArrayRef<AV> args);

  // ---- findings
  struct Verdict {
    bool any = false, must = false, allEnv = true;
    uint32_t why = 0;
    json::Array sources;
    std::vector<std::pair<uint32_t, uint32_t>> labs;  // doubtful contributing labels and their doubts
    std::vector<uint32_t> mustLabs;                     // labels established without doubt (must)
    std::string prefix, rawPrefix;  // constant text before the input: decoded at the buffer's element width / raw bytes
    bool prefixKnown = false;
    int64_t from = -1;
  };
  // conv: 0 none, 1 the operand is a path, 2 the operand names the program to run, 3 the operand is the value
  // of the environment variable convVar
  Verdict taintOf(Frame &fr, State &S, const AV &p, unsigned w, int conv = 0, const std::string &convVar = std::string());
  // The constant prefix as an API with character width aw reads it; cut: a zero character of the
  // prefix ends the API's string before the input.
  static std::string apiPrefix(const Verdict &v, unsigned aw, bool &cut) {
    std::string out;
    cut = false;
    for (size_t i = 0; i + aw <= v.rawPrefix.size(); i += aw) {
      bool zero = true, hi = false;
      for (unsigned j = 0; j < aw; ++j) { zero &= v.rawPrefix[i + j] == 0; if (j) hi |= v.rawPrefix[i + j] != 0; }
      if (zero) { cut = true; break; }
      out.push_back(hi || (v.rawPrefix[i] & 0x80) ? '?' : v.rawPrefix[i]);
    }
    return out;
  }
  void report(Frame &fr, const CallBase &CB, const std::string &kind, bool must, json::Object detail, const AV *operand = nullptr, bool san = false);
  // A "sanitized" record: the flow of v to this operand would be a `kind` finding, but steps of the program that
  // validate, filter, replace or neutralise the input (sanBits) keep it from being established.
  void reportSanitized(Frame &fr, const CallBase &CB, const std::string &kind, const Verdict &v, uint32_t sanBits, uint32_t otherBits,
                       const std::string &api, int operand, const AV *opv);
  static std::string sanText(uint32_t bits);
  void reportTaint(Frame &fr, const CallBase &CB, const char *base, Verdict &v, const std::string &api, int operand, uint32_t extraWhy, json::Object extra, const AV *opv = nullptr);
  std::set<std::string> primaryFiles;
  static json::Array whyList(uint32_t why);
  unsigned charWidth(const CallBase &CB, unsigned i, bool wide) {
    if (!wide) return 1;
    if (i < CB.arg_size()) {
      Type *T = CB.getArgOperand(i)->getType();
      if (auto *P = dyn_cast<PointerType>(T)) if (auto *I = dyn_cast<IntegerType>(P->getElementType())) {
        unsigned w = I->getBitWidth() / 8;
        if (w == 2 || w == 4) return w;
      }
    }
    return windows ? 2 : 4;
  }

  // ---- functions
  FuncInfo *info(const Function *F);
  Marks ctlOf(Frame &fr, const BasicBlock *B, bool local, bool strict = false);
  Marks defOf(Frame &fr, const BasicBlock *B, bool local, bool domOnly, bool strict);
  Ret analyze(const Function *F, int ctx, ArrayRef<AV> args, State &S, Frame *parent, const Instruction *site, Frame *caller);
  bool execBlock(Frame &fr, State &S, const BasicBlock *B, SmallVectorImpl<const BasicBlock *> &succs, bool &isRet, AV &retVal);
  AV execInst(Frame &fr, State &S, const Instruction &I, bool &dead);
  void arrive(Frame &fr, const BasicBlock *pred, const BasicBlock *succ, const State &S);
  void stashLoad(Frame &fr, State &S, const LoadInst &L);
  bool killViews(Frame &fr, const BasicBlock *pred, const BasicBlock *succ, const State &S, State &out);
  bool viewTestable(Frame &fr, const Value *X, const BasicBlock *B, unsigned depth);
  void forgetPseudo(Frame &fr, State &S, const Value *V);
  void recordLoad(Frame &fr, State &S, const LoadInst &L);
  AV phiIncoming(Frame &fr, const PHINode &P, const BasicBlock *pred);
  bool countedExit(Frame &fr, const BasicBlock *B, SmallVectorImpl<const BasicBlock *> &succs);
  bool tick() {
    if (aborted) return false;
    ++steps;
    if (steps > opt.steps || totalSteps + steps > opt.moduleSteps) { aborted = true; return false; }
    if ((steps & 0xfff) == 0) {
      double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count();
      if (el > opt.seconds) { aborted = true; return false; }
    }
    return true;
  }
  void runRoot(const Function *F, bool isMain);
  void stickyAfter(Frame &fr, const State &before, State &S);

  // ---- certain reachability (CR, see crCheck): what the analysis saw in each activation context
  struct CallRec { SmallVector<const Function *, 2> targets; bool unknown = false, unanalysed = false, returned = false; };
  DenseMap<std::pair<int, const BasicBlock *>, SmallVector<const BasicBlock *, 2>> brSeen;  // successors followed
  std::map<std::pair<int, const Instruction *>, CallRec> callSeen;
  DenseSet<int> ctxRan;  // activation contexts that were analysed
  // activation contexts every analysis of which followed one path to a return with every branch condition a constant
  // (no fixpoint phase): the concrete activation follows that path, so it returns when the calls on it return
  DenseMap<int, bool> ctxExact;
  // success outcome of an input call (the call's result when it read input) or of an allocation / open: a non-null
  // pointer, or an integer in [lo, hi]
  struct SuccRange { bool ptr = false, alloc = false; APInt lo, hi; };
  std::map<std::pair<int, const Instruction *>, SuccRange> succRanges;
  const State *callState = nullptr;  // state of the library call being modelled (for reportTaint)
  void recordSucc(Frame &fr, const CallBase &CB, const std::string &name, ArrayRef<AV> args);
  void recordScanSucc(Frame &fr, const CallBase &CB, int64_t first, int64_t count);
  const CallBase *failureEdge(int ctx, const BasicBlock *pred, const BasicBlock *succ, bool &alloc);
  bool stalePtr(Frame &fr, const State &S, const Value *V, unsigned depth);
  bool randOnly(const Function *F, unsigned depth);
  DenseMap<const Function *, bool> randCache;
  bool freshRandBranch(const BasicBlock *B);
  void loopFacts(FuncInfo *fi);
  enum { CR_FAIL = 0, CR_NEUTRAL = 1, CR_OK = 2 };
  struct CRR { int v = CR_FAIL; std::string why; const Instruction *at = nullptr; SmallVector<unsigned, 2> deps; };
  struct CRState { const BasicBlock *B = nullptr; const Instruction *from = nullptr; uint8_t phase = 0; SmallVector<std::pair<const Loop *, int64_t>, 2> it; };
  struct CRRun {
    int ctx = -1; bool known = false; const Function *F = nullptr; FuncInfo *fi = nullptr;
    const Instruction *target = nullptr, *input = nullptr;
    std::map<std::string, CRR> memo;
    std::vector<std::pair<std::string, unsigned>> stack;
    std::map<std::string, size_t> onStack;
    std::vector<const BasicBlock *> stackBlocks;
    std::set<unsigned> active;
    unsigned serial = 0;
  };
  uint64_t crSteps = 0;
  std::set<std::string> crConds;
  std::map<std::pair<int, const Function *>, CRR> crRetMemo;
  std::set<std::pair<int, const Function *>> crRetBusy;
  unsigned crNest = 0;
  struct CRResult { bool ok = false; std::string why; const Instruction *at = nullptr; std::set<std::string> conds; };
  std::map<std::pair<uint32_t, std::vector<std::pair<int, const Instruction *>>>, CRResult> crCache;
  static CRR crFail(const std::string &why, const Instruction *at) { CRR r; r.v = CR_FAIL; r.why = why; r.at = at; return r; }
  std::string crKey(const CRState &st);
  CRR crVisit(CRRun &run, const CRState &st, unsigned depth);
  CRR crBlock(CRRun &run, const CRState &st, unsigned depth);
  CRR crCall(CRRun &run, const CallBase &CB);
  CRR crReturns(int ctx, bool known, const Function *F);
  CRR crFrom(CRRun &run, const Instruction *after);
  CRState crStep(const CRState &st, const BasicBlock *from, const BasicBlock *to, FuncInfo *fi);
  CRResult crCheck(uint32_t lab, const std::vector<std::pair<int, const Instruction *>> &use);
  void crApply(Finding &f);
  std::string where(const Instruction *I) { std::string f; unsigned l; if (I && loc(*I, f, l)) return baseName(f) + ":" + std::to_string(l); return "?"; }
  std::vector<uint32_t> crPending;  // clean labels of the must verdict being reported (see reportTaint)
};

// ------------------------------------------------------------------ constants

AV Analyzer::evalConst(const Constant *C) {
  if (auto *CI = dyn_cast<ConstantInt>(C)) {
    if (CI->getBitWidth() > 64) return AV::top();
    return AV::integer(CI->getBitWidth() == 1 ? (int64_t)CI->getZExtValue() : CI->getSExtValue());
  }
  if (isa<ConstantPointerNull>(C)) return AV::integer(0);
  if (auto *F = dyn_cast<Function>(C)) return AV::ptr(objFor(O_FUNC, F, 0), 0);
  if (auto *G = dyn_cast<GlobalVariable>(C)) return AV::ptr(objFor(O_GLOBAL, G, 0), 0);
  if (auto *GA = dyn_cast<GlobalAlias>(C)) return evalConst(GA->getAliasee());
  if (auto *CE = dyn_cast<ConstantExpr>(C)) {
    switch (CE->getOpcode()) {
    case Instruction::BitCast: case Instruction::AddrSpaceCast: case Instruction::PtrToInt: case Instruction::IntToPtr:
      return evalConst(CE->getOperand(0));
    case Instruction::GetElementPtr: {
      AV b = evalConst(CE->getOperand(0));
      APInt off(DL.getIndexSizeInBits(cast<GEPOperator>(CE)->getPointerAddressSpace()), 0);
      if (cast<GEPOperator>(CE)->accumulateConstantOffset(DL, off)) return shifted(b, off.getSExtValue());
      return shifted(b, UNK);
    }
    default: return AV::top();
    }
  }
  if (isa<UndefValue>(C)) return AV::top();
  if (C->getType()->isAggregateType()) {
    unsigned n = 0;
    if (auto *ST = dyn_cast<StructType>(C->getType())) n = ST->getNumElements();
    else if (auto *AT = dyn_cast<ArrayType>(C->getType())) n = AT->getNumElements();
    if (n > 0 && n <= 16) {
      AV r; r.k = AV::Agg; r.agg = std::make_shared<std::vector<AV>>();
      for (unsigned i = 0; i < n; ++i) { Constant *e = C->getAggregateElement(i); r.agg->push_back(e ? evalConst(e) : AV::top()); }
      return r;
    }
  }
  return AV::top();
}

void Analyzer::materialise(ObjState &s, const Constant *C, int64_t off) {
  Type *T = C->getType();
  if (!T->isSized()) return;
  uint64_t sz = DL.getTypeAllocSize(T);
  if (isa<ConstantAggregateZero>(C)) {
    for (uint64_t i = 0; i < sz && off + i < KB_CAP; ++i) s.kbSet(off + i, 0);
    return;
  }
  if (auto *CDS = dyn_cast<ConstantDataSequential>(C)) {
    StringRef raw = CDS->getRawDataValues();
    for (size_t i = 0; i < raw.size() && off + i < KB_CAP; ++i) s.kbSet(off + i, (uint8_t)raw[i]);
    return;
  }
  if (auto *CA = dyn_cast<ConstantArray>(C)) {
    uint64_t es = DL.getTypeAllocSize(CA->getType()->getElementType());
    for (unsigned i = 0; i < CA->getNumOperands(); ++i) materialise(s, CA->getOperand(i), off + i * es);
    return;
  }
  if (auto *CS = dyn_cast<ConstantStruct>(C)) {
    const StructLayout *SL = DL.getStructLayout(CS->getType());
    for (unsigned i = 0; i < CS->getNumOperands(); ++i) materialise(s, CS->getOperand(i), off + SL->getElementOffset(i));
    return;
  }
  if (isa<UndefValue>(C)) return;
  if (!T->isIntegerTy() && !T->isPointerTy()) return;
  uint64_t ss = DL.getTypeStoreSize(T);
  if (ss > 8) return;
  AV v = evalConst(C);
  if (v.isInt()) { for (unsigned i = 0; i < ss; ++i) s.kbSet(off + i, (int)(((uint64_t)v.iv >> (8 * i)) & 0xff)); }
  else if (!v.isBot()) s.cells[off] = Cell{v, (uint8_t)ss};
}

// ------------------------------------------------------------------ memory

bool Analyzer::joinMaps(ObjMap &am, const ObjMap &bm) {
  bool c = false;
  for (auto &kv : bm) {
    auto it = am.find(kv.first);
    const ObjState *pa = it == am.end() ? defaultState(kv.first).get() : it->second.get();
    if (pa == kv.second.get()) continue;
    ObjState j = *pa;
    if (objJoin(j, *kv.second, uninitDefault(kv.first))) { am[kv.first] = std::make_shared<ObjState>(std::move(j)); c = true; }
  }
  for (auto &kv : am) {
    if (bm.count(kv.first)) continue;
    const ObjState *d = defaultState(kv.first).get();
    if (kv.second.get() == d) continue;
    ObjState j = *kv.second;
    if (objJoin(j, *d, uninitDefault(kv.first))) { kv.second = std::make_shared<ObjState>(std::move(j)); c = true; }
  }
  return c;
}

// Join of two alternatives of a label view (into a): snapshots are joined, dirty objects united, and a cell
// recorded on one side only is "maybe old" (its snapshot value also counts) unless the other side changed the
// object unrecorded. Returns whether a changed.
bool Analyzer::joinMem(std::shared_ptr<LabelMem> &ap, const LabelMem &B) {
  if (ap.get() == &B) return false;
  const LabelMem &A0 = *ap;
  if (A0.sameAs(B)) return false;  // (copies with the same contents)
  LabelMem M = A0;
  M.overflow |= B.overflow;
  if (M.snaps.empty() || B.snaps.empty() || M.overflow) { M.snaps.clear(); M.overflow = true; }
  else if (M.snaps[0] != B.snaps[0]) {
    ObjMap j = *M.snaps[0];
    if (joinMaps(j, *B.snaps[0])) M.snaps[0] = std::make_shared<const ObjMap>(std::move(j));
  }
  std::vector<int> d;
  std::set_union(A0.dirty.begin(), A0.dirty.end(), B.dirty.begin(), B.dirty.end(), std::back_inserter(d));
  std::map<std::tuple<int, int64_t, unsigned>, std::pair<AV, bool>> w;
  for (auto &x : A0.wr) {
    auto y = B.wr.find(x.first);
    if (y != B.wr.end()) w[x.first] = {bare(avJoined(x.second.first, y->second.first)), x.second.second || y->second.second};
    else if (std::get<0>(x.first) < 0 || !B.isDirty(std::get<0>(x.first))) w[x.first] = {x.second.first, true};
  }
  for (auto &y : B.wr) if (!A0.wr.count(y.first) && (std::get<0>(y.first) < 0 || !A0.isDirty(std::get<0>(y.first)))) w[y.first] = {y.second.first, true};
  // two recorded cells of one object that overlap without being the same cell: the object is not known
  std::set<int> bad;
  for (auto x = w.begin(); x != w.end(); ++x) {
    auto y = std::next(x);
    if (y != w.end() && std::get<0>(x->first) >= 0 && std::get<0>(y->first) == std::get<0>(x->first) &&
        std::get<1>(y->first) < std::get<1>(x->first) + (int64_t)std::get<2>(x->first)) bad.insert(std::get<0>(x->first));
  }
  for (int o : bad) {
    for (auto x = w.begin(); x != w.end();) if (std::get<0>(x->first) == o) x = w.erase(x); else ++x;
    auto p = std::lower_bound(d.begin(), d.end(), o);
    if (p == d.end() || *p != o) d.insert(p, o);
  }
  M.dirty = std::move(d);
  M.wr = std::move(w);
  if (M.sameAs(A0)) return false;
  M.gen = A0.gen == B.gen ? A0.gen : ++genCounter;
  ap = std::make_shared<LabelMem>(std::move(M));
  return true;
}

// Join of the label views: a view that is dead (no path of the label reaches the merge) or missing on one side
// is the other side's; otherwise the alternatives are united, those with the same pseudo cell values joined
// (see joinMem), and more than VIEW_ALTS of them merged into one.
bool Analyzer::joinViews(State &a, const State &b) {
  bool c = false;
  for (auto &kv : b.since) {
    auto it = a.since.find(kv.first);
    if (it == a.since.end()) { a.since[kv.first] = kv.second; c = true; continue; }
    const LabelView &B = kv.second;
    LabelView &A = it->second;
    if (B.dead()) continue;
    if (A.dead()) { A = B; c = true; continue; }
    if (A.collapsed == B.collapsed && A.alts == B.alts) continue;
    LabelView R = A;
    bool ch = false;
    if (B.collapsed && !R.collapsed) { collapseView(R); ch = true; }
    for (const auto &bp : B.alts) {
      bool done = false;
      for (auto &ap : R.alts) {
        if (ap == bp) { done = true; break; }
        if (R.collapsed || sameKey(*ap, *bp)) { ch |= joinMem(ap, *bp); done = true; break; }
      }
      if (!done) { R.alts.push_back(bp); ch = true; }
    }
    if (!R.collapsed && R.alts.size() > VIEW_ALTS) { collapseView(R); ch = true; }
    if (!ch) continue;
    A = std::move(R);
    c = true;
  }
  return c;
}

AV Analyzer::readObj(State &S, int id, int64_t off, unsigned size, bool isPtrTy) {
  const ObjState &os = get(S, id);
  AV r;
  auto tainted = [&](int64_t at) {
    AV t = AV::top();
    if (!isPtrTy) for (const TL &l : os.taint) if (at == UNK || (at + (int64_t)size > l.from && (l.end <= 0 || at < l.end))) { tsAdd(t.taint, l); marksAdd(t.marks, l.id); marksAdd(t.dm, l.id); }
    return t;
  };
  if (off == UNK) {
    for (auto &kv : os.cells) if (kv.second.size == size) avJoin(r, kv.second.v);
    avJoin(r, tainted(UNK));
  } else {
    auto it = os.cells.find(off);
    bool overlap = false;
    if (it == os.cells.end() || it->second.size != size) {
      for (auto &kv : os.cells) if (kv.first < off + (int64_t)size && kv.first + kv.second.size > off) { overlap = true; break; }
    }
    if (it != os.cells.end() && it->second.size == size) r = it->second.v;
    else if (!overlap && size <= 8 && os.kbKnown(off, size)) r = absentValue(os, off, size, false);
    else {
      r = tainted(off);
      if (isPtrTy && !overlap && (objs[id].kind == O_PARAM || (objs[id].kind == O_GLOBAL && !objs[id].constant)) && os.smash.isBot()) {
        // unknown pointer held by caller-provided memory: a summary object per (holder, offset)
        int f = fieldObj(id, off);
        if (f >= 0) { r = AV::ptr(f, UNK); r.unk = true; }
      }
    }
  }
  avJoin(r, os.smash);
  if (!os.marks.empty() || !os.dm.empty()) { if (r.isBot()) r = AV::top(); marksJoin(r.marks, os.marks); marksJoin(r.dm, os.dm); }
  return r;
}

AV Analyzer::memLoad(State &S, const AV &p, unsigned size, bool isPtrTy) {
  AV r;
  if (p.isPtr()) {
    for (const PT &t : p.pts) avJoin(r, readObj(S, t.obj, t.off, size, isPtrTy));
    if (p.unk) avJoin(r, AV::top());
  } else r = AV::top();
  if (r.isBot()) r = AV::top();
  marksJoin(r.marks, p.marks);
  marksJoin(r.dm, p.dm);
  return r;
}

AV Analyzer::loadTyped(State &S, const AV &p, Type *T) {
  if (auto *ST = dyn_cast<StructType>(T)) {
    if (ST->getNumElements() > 16 || !ST->isSized()) return AV::top();
    const StructLayout *SL = DL.getStructLayout(ST);
    AV r; r.k = AV::Agg; r.agg = std::make_shared<std::vector<AV>>();
    for (unsigned i = 0; i < ST->getNumElements(); ++i) r.agg->push_back(loadTyped(S, shifted(p, SL->getElementOffset(i)), ST->getElementType(i)));
    return r;
  }
  if (auto *AT = dyn_cast<ArrayType>(T)) {
    if (AT->getNumElements() > 16) return AV::top();
    uint64_t es = DL.getTypeAllocSize(AT->getElementType());
    AV r; r.k = AV::Agg; r.agg = std::make_shared<std::vector<AV>>();
    for (unsigned i = 0; i < AT->getNumElements(); ++i) r.agg->push_back(loadTyped(S, shifted(p, i * es), AT->getElementType()));
    return r;
  }
  if (!T->isSized() || T->isVectorTy()) return AV::top();
  AV r = memLoad(S, p, DL.getTypeStoreSize(T), T->isPointerTy());
  if (!T->isIntegerTy() && !T->isPointerTy() && !r.isPtr()) { AV t = AV::top(); t.marks = r.marks; t.dm = r.dm; return t; }
  if (r.isInt() && T->isIntegerTy() && T->getIntegerBitWidth() == 1) r.iv &= 1;
  return r;
}

void Analyzer::writeObj(Frame &fr, State &S, int id, int64_t off, unsigned size, const AV &v, bool exact, bool byteLike, const AV &p) {
  if (readOnlyObj(id)) return;
  bool rec = exact && off != UNK && size <= 8 && !S.since.empty();
  preciseWrite = rec;
  ObjState &os = mut(S, id);
  preciseWrite = false;
  if (rec) viewsRecord(fr, S, id, off, size, v);
  marksJoin(os.marks, v.marks);
  marksJoin(os.marks, fr.ctl);
  marksJoin(os.dm, v.dm);
  marksJoin(os.dm, fr.dctl);
  if (byteLike) {
    if (!v.taint.empty()) {
      bool definite = p.isPtr() && p.pts.size() == 1 && !p.unk && strongObj(id);
      for (const TL &t : v.taint) {
        TL n = t;
        n.from = off == UNK ? 0 : off;
        n.prefix = off == UNK ? -2 : -1;
        n.end = off == UNK ? -1 : off + (int64_t)size;
        n.conn = false;
        if (!definite) n.why |= W_WEAKDST;
        if (marksHas(fr.guardStrict, t.id)) n.why |= W_GUARDCOPY;
        // which value is stored (the input byte or a replacement) was decided by the input's contents
        if (v.foundBad) n.why |= W_GUARDCOPY | W_STICKY;
        if (summaryObj(id)) n.why |= W_SUMMARY;
        for (auto it = os.taint.begin(); it != os.taint.end(); ++it) {
          if (it->id != n.id) continue;
          if ((it->why == 0) == (n.why == 0)) {
            // same label already present: keep the earlier start
            // the earliest position decides where the input starts (a store at an unknown offset has the lower bound 0)
            if (it->from <= n.from) { n.from = it->from; n.prefix = it->prefix; n.conn = it->conn; }
            n.end = endJoin(it->end, n.end);
            n.why |= it->why;
            os.taint.erase(it);
          }
          break;
        }
        tsAdd(os.taint, n);
      }
      // an input byte stored in front of another input changes the text that was recorded before that input
      for (TL &l : os.taint) {
        bool stored = false;
        for (const TL &t : v.taint) stored |= t.id == l.id;
        if (!stored && l.prefix >= 0 && (off == UNK || off < l.from)) l.prefix = -1;
      }
    } else if (!os.taint.empty()) {
      if (v.isNull()) {
        // a terminator placed by a content-dependent decision may be a neutralisation; unconditional
        // terminators and CR/LF / end-of-string trimming are not
        bool cut = p.foundBad;
        for (TL &l : os.taint) if (cut || marksHas(fr.ctlStrict, l.id)) l.why |= W_FOUNDCHAR;
        if (cut) {}
        else if (exact && !(objs[id].size && (uint64_t)off + size >= objs[id].size)) {
          // a terminator at or before the first input byte cuts the input off the string
          TSet keep;
          for (const TL &l : os.taint) {
            if (l.from >= off) continue;
            TL k = l;
            if (l.prefix == -2) k.why |= W_OVERWRITE;
            keep.push_back(k);
          }
          os.taint = keep;
        }
      } else {
        // a byte that is not input replaces a byte of the buffer
        for (TL &l : os.taint) {
          if (exact && l.end > 0 && off >= l.end) continue;  // a byte behind the input's extent (another field of the object)
          if (marksHas(fr.ctl, l.id) || marksHas(p.marks, l.id) || marksHas(v.marks, l.id)) l.why |= W_OVERWRITE;  // chosen by the input's contents
          else if (!exact) l.why |= W_OVERWRITE | W_STICKY;       // somewhere in the buffer, possibly repeatedly (overwriting loop)
          else if (l.prefix != -2 && off == l.from) { l.from += size; if (l.prefix >= 0) l.prefix = -1; }  // the first input byte is replaced
          else if (l.prefix != -2 && off < l.from) { if (l.prefix >= 0) l.prefix = -1; }                   // constant part changed
          else l.why |= W_OVERWRITE | W_STICKY;
        }
      }
    }
  }
  if (off == UNK) {
    avJoin(os.smash, v);
    os.kb.clear();
    os.vague = true;
  } else if (exact) {
    os.eraseCells(off, off + size);
    if (v.isInt() && size <= 8) { for (unsigned i = 0; i < size; ++i) os.kbSet(off + i, (int)(((uint64_t)v.iv >> (8 * i)) & 0xff)); }
    else { os.kbForget(off, off + size); os.cells[off] = Cell{v, (uint8_t)size}; }
  } else {
    auto it = os.cells.find(off);
    AV curv = (it != os.cells.end() && it->second.size == size) ? it->second.v : absentValue(os, off, size, uninitDefault(id));
    AV j = avJoined(curv, v);
    if (!(j.isInt() && os.kbKnown(off, size) && it == os.cells.end())) {
      os.kbForget(off, off + size);
      os.cells[off] = Cell{j, (uint8_t)size};
    }
  }
}

void Analyzer::memStore(Frame &fr, State &S, const AV &p, unsigned size, const AV &v, bool byteLike, bool isPtrTy) {
  if (!p.isPtr()) {
    if (!p.isNull()) aliasWrite(S, byteLike ? size : 8, isPtrTy);
    return;
  }
  PT t;
  bool exact = exactStrong(p, t);
  bool alias = p.unk;
  for (const PT &q : p.pts) {
    writeObj(fr, S, q.obj, q.off, size, v, exact, byteLike, p);
    if (objs[q.obj].kind == O_PARAM) alias = true;
  }
  if (alias) aliasWrite(S, byteLike ? size : 8, isPtrTy);
}

void Analyzer::storeTyped(Frame &fr, State &S, const AV &p, Type *T, const AV &v) {
  if (auto *ST = dyn_cast<StructType>(T)) {
    if (ST->getNumElements() <= 16 && ST->isSized()) {
      const StructLayout *SL = DL.getStructLayout(ST);
      for (unsigned i = 0; i < ST->getNumElements(); ++i)
        storeTyped(fr, S, shifted(p, SL->getElementOffset(i)), ST->getElementType(i), (v.k == AV::Agg && v.agg && i < v.agg->size()) ? (*v.agg)[i] : AV::top());
      return;
    }
  } else if (auto *AT = dyn_cast<ArrayType>(T)) {
    if (AT->getNumElements() <= 16) {
      uint64_t es = DL.getTypeAllocSize(AT->getElementType());
      for (unsigned i = 0; i < AT->getNumElements(); ++i)
        storeTyped(fr, S, shifted(p, i * es), AT->getElementType(), (v.k == AV::Agg && v.agg && i < v.agg->size()) ? (*v.agg)[i] : AV::top());
      return;
    }
  }
  if (!T->isSized()) return;
  uint64_t sz = DL.getTypeStoreSize(T);
  if (sz > 255 || T->isAggregateType() || T->isVectorTy()) {  // large blob: forget
    forgetFrom(S, p);
    return;
  }
  memStore(fr, S, p, sz, v, T->isIntegerTy() && sz <= 4, T->isPointerTy());
}

void Analyzer::forgetFrom(State &S, const AV &d) {
  if (!d.isPtr()) { if (!d.isNull()) aliasWrite(S, 1, true); return; }
  for (const PT &t : d.pts) {
    if (readOnlyObj(t.obj)) continue;
    ObjState &o = mut(S, t.obj);
    if (t.off == UNK) { o.kb.clear(); for (auto &kv : o.cells) if (kv.second.v.isPtr()) kv.second.v.unk = true; else kv.second.v = AV::top(); }
    else { o.kbForget(t.off, UNK); o.eraseCells(t.off, UNK); }
    o.vague = true;
    for (TL &l : o.taint) if (t.off == UNK || l.from >= t.off || l.prefix == -2) l.why |= W_OVERWRITE | W_STICKY;
  }
  if (d.unk) aliasWrite(S, 1, true);
}

// A write through a pointer whose target is not tracked may hit any object that
// such a pointer can address: globals, caller memory and objects whose address escaped.
void Analyzer::aliasWrite(State &S, unsigned size, bool isPtrTy) {
  std::vector<int> ids;
  for (auto &kv : S.m) {
    const ObjInfo &o = objs[kv.first];
    bool aliasable = o.kind == O_PARAM || o.kind == O_EXT || o.kind == O_HEAPSUM || (o.kind == O_GLOBAL && !o.constant) || kv.second->escaped;
    if (!aliasable) continue;
    bool bytes = !isPtrTy && (size == 1 || o.ew == 0 || o.ew == size);
    bool need = false;
    if (bytes) need = !kv.second->kb.empty() || !kv.second->vague || std::any_of(kv.second->taint.begin(), kv.second->taint.end(), [](const TL &l) { return !(l.why & W_ALIAS); });
    if (isPtrTy || size == 1) for (auto &c : kv.second->cells) if (c.second.v.isPtr() && !c.second.v.unk) need = true;
    if (need) ids.push_back(kv.first);
  }
  for (int id : ids) {
    const ObjInfo &o = objs[id];
    ObjState &s = mut(S, id);
    if (!isPtrTy && (size == 1 || o.ew == 0 || o.ew == size)) {
      s.kb.clear();
      s.vague = true;
      for (TL &l : s.taint) l.why |= W_ALIAS;
    }
    if (isPtrTy || size == 1) for (auto &c : s.cells) if (c.second.v.isPtr()) c.second.v.unk = true;
  }
}

void Analyzer::havocReach(State &S, std::vector<int> work) {
  std::set<int> seen;
  while (!work.empty()) {
    int id = work.back();
    work.pop_back();
    if (!seen.insert(id).second || readOnlyObj(id)) continue;
    const ObjState &c = get(S, id);
    auto push = [&](const AV &v) { if (v.isPtr()) for (const PT &t : v.pts) work.push_back(t.obj); };
    for (auto &kv : c.cells) push(kv.second.v);
    push(c.smash);
    bool need = !c.escaped || !c.kb.empty() || !c.vague;
    for (const TL &l : c.taint) need |= !(l.why & W_ESCAPE);
    for (auto &kv : c.cells) need |= kv.second.v.isPtr() && !kv.second.v.unk;
    if (!need) continue;
    ObjState &o = mut(S, id);
    o.escaped = true;
    o.kb.clear();
    o.vague = true;
    for (TL &l : o.taint) l.why |= W_ESCAPE;
    for (auto &kv : o.cells) { if (kv.second.v.isPtr()) kv.second.v.unk = true; else if (!kv.second.v.isBot()) { AV t = AV::top(); t.marks = kv.second.v.marks; t.dm = kv.second.v.dm; kv.second.v = t; } }
  }
}

// Effect of a call whose body is not analysed: it may read, overwrite or retain
// everything reachable from its pointer arguments, from globals it can name and
// from objects whose address escaped earlier.
void Analyzer::unknownCall(State &S, ArrayRef<AV> args, bool internal) {
  S.unknownSeen |= internal ? 3 : 1;
  std::vector<int> work;
  std::function<void(const AV &)> push = [&](const AV &v) {
    if (v.isPtr()) for (const PT &t : v.pts) work.push_back(t.obj);
    if (v.k == AV::Agg && v.agg) for (const AV &e : *v.agg) push(e);
  };
  for (const AV &a : args) push(a);
  for (auto &kv : S.m) {
    const ObjInfo &o = objs[kv.first];
    if (kv.second->escaped || (o.kind == O_GLOBAL && !o.constant && (internal || o.externVisible)) || o.kind == O_PARAM) work.push_back(kv.first);
  }
  havocReach(S, work);
}

void Analyzer::renameObj(State &S, int from, int to) {
  std::function<bool(AV &)> fix = [&](AV &v) {
    bool c = false;
    if (v.isPtr()) {
      for (PT &t : v.pts) if (t.obj == from) { t.obj = to; c = true; }
      if (c) ptsNormalise(v.pts);
    } else if (v.k == AV::Agg && v.agg) {
      bool any = false;
      std::vector<AV> copy = *v.agg;
      for (AV &e : copy) any |= fix(e);
      if (any) { v.agg = std::make_shared<std::vector<AV>>(std::move(copy)); c = true; }
    }
    return c;
  };
  auto refs = [&](const AV &v) {
    std::function<bool(const AV &)> r = [&](const AV &x) {
      if (x.isPtr()) for (const PT &t : x.pts) if (t.obj == from) return true;
      if (x.k == AV::Agg && x.agg) for (const AV &e : *x.agg) if (r(e)) return true;
      return false;
    };
    return r(v);
  };
  std::vector<int> ids;
  for (auto &kv : S.m) {
    bool any = refs(kv.second->smash);
    for (auto &c : kv.second->cells) any |= refs(c.second.v);
    if (any) ids.push_back(kv.first);
  }
  for (int id : ids) {
    ObjState &o = mut(S, id);
    fix(o.smash);
    for (auto &c : o.cells) fix(c.second.v);
  }
  for (Frame *f : frames) {
    for (AV &v : f->env) fix(v);
    for (AV &v : f->varargs) fix(v);
  }
}

// Whether the string that starts at t (characters of w bytes) contains the input l of object obj.
// skip: the input lies entirely before t. Result 0: established - t is inside the exactly placed
// input, or every byte between t and the input's start is a known non-zero constant, or the object
// is input as a whole. W_CUT: a known zero character ends the string before the input, or the
// bytes in between are not known. W_POS: the position of the input relative to t is not known.
uint32_t Analyzer::reach(const ObjState &os, int obj, const PT &t, unsigned w, const TL &l, bool &skip) {
  skip = false;
  if (objs[obj].kind == O_EXT) return 0;
  // an operand somewhere in the buffer: established only if the input may fill the buffer from its first byte on
  if (t.off == UNK) return (l.prefix != -2 && l.from == 0 && (l.end == 0 || (l.end > 0 && objs[obj].size && (uint64_t)l.end >= objs[obj].size))) ? 0 : W_POS;
  if (l.end > 0 && t.off >= l.end) { skip = true; return 0; }
  bool exactStart = l.prefix != -2;
  // inside the input: only if it was written contiguously from its exactly known start
  if (t.off > l.from) return exactStart && l.end >= 0 ? 0 : W_POS;
  if (!exactStart && !l.conn) return W_POS;
  if (t.off == l.from) return 0;
  if (t.off < 0) return W_POS;
  // the gap [t.off, from): the snapshot taken when the input arrived if it is still valid, else the bytes known now
  const std::string *snap = (l.prefix >= 0 && (int64_t)prefixes[l.prefix].size() == l.from) ? &prefixes[l.prefix] : nullptr;
  for (int64_t i = t.off; i < l.from; i += w) {
    bool zero = true, known = true;
    for (unsigned j = 0; j < w && i + j < l.from; ++j) {
      int bv = snap ? (uint8_t)(*snap)[i + j] : os.kbAt(i + j);
      if (bv < 0) known = false;
      zero &= bv == 0;
    }
    if (!known || zero) return W_CUT;
  }
  return 0;
}

void Analyzer::addLabels(Frame &fr, ObjState &D, int dobj, bool definite, int64_t pos, const std::string *dpfx, const PT &sp, const TSet &st, uint32_t extra, const AV *srcv, int64_t endCap, int how) {
  for (const TL &L : st) {
    TL n = L;
    if (srcv) {
      // which string is copied was decided by the input: the source pointer was found by a search in it or
      // was selected under a condition on its contents (validated value or default)
      if (srcv->foundBad) n.why |= W_SELECTED | W_STICKY;
    }
    bool srcExact = L.prefix != -2 && sp.off != UNK;
    n.end = pos == UNK ? -1 : 0;
    n.conn = false;
    if (pos != UNK && how != 0) {
      n.from = pos;
      n.prefix = how == 1 ? -1 : -2;
      n.conn = how == 2;
      n.end = endCap;
    } else if (pos != UNK) {
      int64_t rel = sp.off == UNK ? 0 : std::max<int64_t>(0, L.from - sp.off);
      n.from = pos + rel;
      n.prefix = srcExact ? -1 : -2;
      // the copy keeps the order of the bytes: input that ends at L.end in the source ends at the same distance
      if (L.end > 0 && sp.off != UNK && L.end > sp.off) n.end = pos + (L.end - sp.off);
      else if (L.end < 0) n.end = -1;
      if (endCap < 0) n.end = -1;
      else if (endCap != 0 && n.end >= 0) n.end = n.end == 0 ? endCap : std::min(n.end, endCap);
      if (n.end > 0 && n.end <= n.from) continue;
      if (dpfx && srcExact) {
        if (rel == 0) n.prefix = prefixId(*dpfx);
        else if (L.prefix >= 0 && (int64_t)prefixes[L.prefix].size() == L.from && sp.off <= L.from)
          n.prefix = prefixId(*dpfx + prefixes[L.prefix].substr(sp.off, rel));
      }
    } else { n.from = 0; n.prefix = -2; }
    n.why |= extra | callDoubt;
    if (!definite) n.why |= W_WEAKDST;
    if (marksHas(fr.guardStrict, L.id)) n.why |= W_GUARDCOPY;
    if (summaryObj(dobj)) n.why |= W_SUMMARY;
    tsAdd(D.taint, n);
  }
}

// Effect of overwriting [lo, hi) (hi == UNK: a string written from lo, terminated) on the labels of D.
// from is a lower bound of the first input byte; it is exact unless prefix == -2.
static void overwriteLabels(ObjState &D, int64_t lo, int64_t hi, bool mayCut) {
  TSet keep;
  for (const TL &l : D.taint) {
    bool exact = l.prefix != -2;
    TL k = l;
    if (hi != UNK && l.end > 0 && lo <= l.from && hi >= l.end) continue;  // every byte that may hold the input is overwritten
    if (hi != UNK && l.end > 0 && lo >= l.end) { keep.push_back(k); continue; }  // the write lies behind the input's extent
    if (hi == UNK) {
      if (l.from >= lo) continue;                    // the input is replaced entirely
      if (!exact) k.why |= W_OVERWRITE;              // exact: input bytes before lo stay
    } else if (l.from >= hi) {
      if (mayCut) k.why |= W_OVERWRITE;              // a terminator may now precede the input
      if (k.prefix >= 0) k.prefix = -1;
    } else if (l.from >= lo) k.why |= W_OVERWRITE;   // the start of the input is overwritten
    else if (!exact) k.why |= W_OVERWRITE;
    keep.push_back(k);
  }
  D.taint = keep;
}

// strcpy / strncpy / strcat / strncat (and wide forms). limit is in characters.
void Analyzer::strCopy(Frame &fr, State &S, const AV &d, const AV &s, bool cat, unsigned w, const AV *limit, bool pad) {
  if (!d.isPtr()) { if (!d.isNull()) aliasWrite(S, 1, false); return; }
  if (limit && limit->isInt() && limit->iv <= 0) return;  // a count of zero copies no character
  ctlWrite(fr, S, d, &s);
  struct Src { PT pt; TSet taint; };
  SmallVector<Src, 2> srcs;
  std::string sbytes;
  bool sknown = readCStr(S, s, w, sbytes);
  if (s.isPtr()) for (const PT &t : s.pts) srcs.push_back({t, copiedLabels(S, s, t, w, limit)});
  PT dt;
  bool exactD = exactStrong(d, dt);
  bool definite = d.pts.size() == 1 && !d.unk && strongObj(d.pts[0].obj);
  bool alias = d.unk;
  for (const PT &dp : d.pts) {
    if (readOnlyObj(dp.obj)) continue;
    if (objs[dp.obj].kind == O_PARAM) alias = true;
    ObjState &D = mut(S, dp.obj);
    int64_t pos = dp.off;
    if (cat && pos != UNK) { int64_t l; pos = (D.smash.isBot() && strlenAt(D, pos, w, l)) ? pos + l * (int64_t)w : UNK; }
    bool ex = exactD && pos != UNK;
    std::string dpfx;
    bool dk = ex && kbBytes(D, 0, pos, dpfx);
    if (!cat) {
      if (ex) overwriteLabels(D, pos, UNK, true);
      else for (TL &l : D.taint) l.why |= W_OVERWRITE | W_STICKY;
    }
    bool wrote = false;
    if (ex && sknown) {
      std::string b = sbytes;
      bool term = true, ok = true;
      if (limit) {
        if (limit->isInt() && limit->iv >= 0) {
          uint64_t units = b.size() / w, n = (uint64_t)limit->iv;
          if (n < units) { b.resize(n * w); term = cat; }
          else if (pad && !cat) { uint64_t extra = std::min<uint64_t>((n - units) * w, KB_CAP); b.append(extra, '\0'); term = false; }
        } else ok = false;
      }
      if (ok) {
        D.eraseCells(pos, pos + b.size() + w);
        for (size_t i = 0; i < b.size(); ++i) D.kbSet(pos + i, (uint8_t)b[i]);
        if (term) for (unsigned i = 0; i < w; ++i) D.kbSet(pos + b.size() + i, 0);
        wrote = true;
      }
    }
    if (!wrote) {
      if (ex) { D.kbForget(pos, UNK); D.eraseCells(pos, UNK); }
      else if (exactD) D.kbForget(dp.off, UNK);
      else D.kb.clear();
      D.vague = true;
    }
    // at most `limit` characters and a terminator are written from pos on
    int64_t cap = !limit ? 0 : (ex && limit->isInt() && limit->iv > 0 && limit->iv < (int64_t)1 << 40) ? pos + (limit->iv + 1) * (int64_t)w : -1;
    // an append behind a string of unknown length: the input lies in the one string that starts at dp.off
    bool appended = !ex && exactD && cat && dp.off != UNK;
    for (const Src &x : srcs) addLabels(fr, D, dp.obj, definite, ex ? pos : appended ? dp.off : UNK, dk ? &dpfx : nullptr, x.pt, x.taint, 0, &s, cap, appended ? 2 : 0);
  }
  if (alias) aliasWrite(S, 1, false);
}

void Analyzer::memCopy(Frame &fr, State &S, const AV &d, const AV &s, const AV &n) {
  if (!d.isPtr()) { if (!d.isNull()) aliasWrite(S, 1, false); return; }
  if (n.isInt() && n.iv == 0) return;
  ctlWrite(fr, S, d, &s);
  if (!n.marks.empty() && d.isPtr()) for (const PT &t : d.pts) if (!readOnlyObj(t.obj)) { marksJoin(mut(S, t.obj).marks, n.marks); marksJoin(mut(S, t.obj).dm, n.dm); }
  struct Src { PT pt; std::shared_ptr<ObjState> st; };
  SmallVector<Src, 2> srcs;
  if (s.isPtr()) for (const PT &t : s.pts) srcs.push_back({t, std::make_shared<ObjState>(get(S, t.obj))});
  PT dt, st;
  bool exactD = exactStrong(d, dt), exactS = exactPT(s, st);
  bool alias = d.unk;
  bool srcTainted = false;
  for (const Src &x : srcs) srcTainted |= !x.st->taint.empty();
  bool definite = d.pts.size() == 1 && !d.unk && strongObj(d.pts[0].obj);
  if (exactD && exactS && n.isInt() && n.iv > 0 && !readOnlyObj(dt.obj)) {
    const ObjState &src = *srcs[0].st;
    ObjState &D = mut(S, dt.obj);
    int64_t len = n.iv;
    std::string dpfx;
    bool dk = kbBytes(D, 0, dt.off, dpfx);
    {
      bool mayCut = false;
      for (int64_t i = 0; i < len; ++i) { int b = src.kbAt(st.off + i); if (b <= 0) { mayCut = true; break; } }
      overwriteLabels(D, dt.off, dt.off + len, mayCut);
    }
    D.eraseCells(dt.off, dt.off + len);
    for (int64_t i = 0; i < len && dt.off + i < (int64_t)KB_CAP; ++i) D.kbSet(dt.off + i, src.kbAt(st.off + i));
    if (dt.off + len > (int64_t)KB_CAP) D.kbForget(KB_CAP, UNK);
    for (auto &kv : src.cells) if (kv.first >= st.off && kv.first + kv.second.size <= st.off + len) D.cells[dt.off + (kv.first - st.off)] = kv.second;
    if (!src.smash.isBot()) avJoin(D.smash, src.smash);
    if (src.vague) D.vague = true;
    TSet in;
    for (const TL &l : src.taint) if (l.from < st.off + len && (l.end <= 0 || l.end > st.off)) in.push_back(l);
    addLabels(fr, D, dt.obj, true, dt.off, dk ? &dpfx : nullptr, st, in, 0, &s, dt.off + len);
    // the label views learn the copied values of cells of the shape of a tested load (a struct assignment)
    if (!S.since.empty() && len <= 256) {
      flagShape(0, 0);
      for (auto it = flagShapes.lower_bound({dt.off, 0u}); it != flagShapes.end() && it->first < dt.off + len; ++it) {
        if (it->first + (int64_t)it->second > dt.off + len || it->second > 8) continue;
        AV v = cellValue(get(S, dt.obj), it->first, it->second);
        if (decisive(v)) viewsRecord(fr, S, dt.obj, it->first, it->second, v);
      }
    }
    return;
  }
  for (const PT &dp : d.pts) {
    if (readOnlyObj(dp.obj)) continue;
    if (objs[dp.obj].kind == O_PARAM) alias = true;
    ObjState &D = mut(S, dp.obj);
    bool ex = exactD && dp.off != UNK;
    std::string dpfx;
    bool dk = ex && kbBytes(D, 0, dp.off, dpfx);
    // the bytes written replace what the buffer held there, also when they come from (another part of) an input
    if (ex) overwriteLabels(D, dp.off, n.isInt() ? dp.off + n.iv : dp.off + 1, true); else for (TL &l : D.taint) l.why |= W_OVERWRITE | W_STICKY;
    (void)srcTainted;
    for (const Src &x : srcs) {
      if (dp.off != UNK && x.pt.off != UNK) {
        for (auto &kv : x.st->cells) {
          if (kv.first < x.pt.off || (n.isInt() && kv.first + kv.second.size > x.pt.off + n.iv)) continue;
          int64_t at = dp.off + (kv.first - x.pt.off);
          auto it = D.cells.find(at);
          AV curv = (it != D.cells.end() && it->second.size == kv.second.size) ? it->second.v : absentValue(D, at, kv.second.size, uninitDefault(dp.obj));
          D.cells[at] = Cell{avJoined(curv, kv.second.v), kv.second.size};
        }
      } else for (auto &kv : x.st->cells) avJoin(D.smash, kv.second.v);
      avJoin(D.smash, x.st->smash);
      addLabels(fr, D, dp.obj, definite && srcs.size() == 1 && !s.unk, ex ? dp.off : UNK, dk ? &dpfx : nullptr, x.pt, x.st->taint, 0, &s,
                (ex && n.isInt() && n.iv > 0 && n.iv < (int64_t)1 << 40) ? dp.off + n.iv : -1);
    }
    if (ex) D.kbForget(dp.off, n.isInt() ? dp.off + n.iv : UNK); else D.kb.clear();
    D.vague = true;
  }
  if (alias) aliasWrite(S, 1, true);
}

void Analyzer::memSet(Frame &fr, State &S, const AV &d, const AV &c, const AV &n) {
  if (!d.isPtr()) { if (!d.isNull()) aliasWrite(S, 1, false); return; }
  if (n.isInt() && n.iv == 0) return;
  ctlWrite(fr, S, d, nullptr);
  if ((!n.marks.empty() || !c.marks.empty()) && d.isPtr()) for (const PT &t : d.pts) if (!readOnlyObj(t.obj)) { ObjState &o = mut(S, t.obj); marksJoin(o.marks, n.marks); marksJoin(o.marks, c.marks); marksJoin(o.dm, n.dm); marksJoin(o.dm, c.dm); }
  PT dt;
  bool exactD = exactStrong(d, dt);
  bool alias = d.unk;
  for (const PT &dp : d.pts) {
    if (readOnlyObj(dp.obj)) continue;
    if (objs[dp.obj].kind == O_PARAM) alias = true;
    ObjState &D = mut(S, dp.obj);
    if (exactD && n.isInt() && n.iv > 0) {
      int64_t len = n.iv;
      D.eraseCells(dp.off, dp.off + len);
      if (c.isInt()) { for (int64_t i = 0; i < len && dp.off + i < (int64_t)KB_CAP; ++i) D.kbSet(dp.off + i, (int)(c.iv & 0xff)); if (dp.off + len > (int64_t)KB_CAP) D.kbForget(KB_CAP, UNK); }
      else { D.kbForget(dp.off, dp.off + len); D.vague = true; }
      if (c.isInt() && c.iv == 0) {
        // zero fill: the string ends at dp.off unless the input starts earlier
        TSet keep;
        for (const TL &l : D.taint) { if (l.from >= dp.off) continue; TL k = l; if (l.prefix == -2) k.why |= W_OVERWRITE; keep.push_back(k); }
        D.taint = keep;
      } else overwriteLabels(D, dp.off, dp.off + len, !c.isInt());
    } else {
      if (dp.off == UNK || !exactD) D.kb.clear(); else D.kbForget(dp.off, UNK);
      D.vague = true;
      if (dp.off == UNK) { for (auto &kv : D.cells) if (kv.second.v.isPtr()) kv.second.v.unk = true; }
      else D.eraseCells(dp.off, n.isInt() ? dp.off + n.iv : UNK);
      for (TL &l : D.taint) l.why |= W_OVERWRITE | W_STICKY;
    }
  }
  if (alias) aliasWrite(S, 1, true);
}

// An input API stores external bytes at d.
void Analyzer::taintWrite(Frame &fr, State &S, const AV &d, uint32_t label, uint32_t extra, int64_t bytes) {
  if (!d.isPtr()) { if (!d.isNull()) aliasWrite(S, 1, false); return; }
  ctlWrite(fr, S, d, nullptr);
  PT dt;
  bool exactD = exactStrong(d, dt);
  bool alias = d.unk;
  for (const PT &dp : d.pts) {
    if (readOnlyObj(dp.obj)) continue;
    if (objs[dp.obj].kind == O_PARAM) alias = true;
    ObjState &D = mut(S, dp.obj);
    TL n{label, extra | callDoubt, 0, -2, 0};
    if (exactD) {
      std::string pfx;
      n.from = dp.off;
      n.prefix = kbBytes(D, 0, dp.off, pfx) ? prefixId(pfx) : -1;
      // the input occupies at most [dp.off, hi); without a known size it may reach the end of the object
      int64_t hi = bytes != UNK && bytes > 0 ? dp.off + bytes : UNK;
      n.end = hi != UNK ? hi : bytes == 0 ? 0 : -1;
      for (auto it = D.taint.begin(); it != D.taint.end(); ++it) if (it->id == label) { D.taint.erase(it); break; }
      overwriteLabels(D, dp.off, hi, true);
      D.kbForget(dp.off, hi);
      D.eraseCells(dp.off, hi);
    } else {
      // one target object, position inside it unknown: the write itself is definite
      bool oneStrong = d.pts.size() == 1 && !d.unk && strongObj(dp.obj);
      if (!oneStrong) n.why |= W_WEAKDST;
      n.end = -1;
      D.kb.clear();
    }
    if (summaryObj(dp.obj)) n.why |= W_SUMMARY;
    D.vague = true;
    tsAdd(D.taint, n);
  }
  if (alias) aliasWrite(S, 1, false);
}


// ------------------------------------------------------------------ infeasible flows through flags
// A flow from an input call to a use is not established when every CFG path from the input to the use must
// take a branch edge whose test cannot hold after the input: the tested value is a phi whose incoming
// values on all edges reachable from the input fail the test (flag = 1 when the input was read, use under
// flag == 0), a call result whose returns reachable from the input all fail it, or a truth value that is
// constrained by the edges dominating the input in a contradictory way.

// Whether the terminator of block T can be reached from instruction A without entering block P (A's own block
// counts as left once A has run; A in T itself reaches T's terminator directly).
bool Analyzer::reachesAvoiding(const Instruction *A, const BasicBlock *T, const BasicBlock *P) {
  const BasicBlock *AB = A->getParent();
  if (AB == T) return true;
  SmallVector<const BasicBlock *, 16> work;
  SmallPtrSet<const BasicBlock *, 32> seen;
  for (const BasicBlock *X : successors(AB)) if (X != P && seen.insert(X).second) work.push_back(X);
  while (!work.empty()) {
    const BasicBlock *B = work.pop_back_val();
    if (B == T) return true;
    for (const BasicBlock *X : successors(B)) if (X != P && seen.insert(X).second) work.push_back(X);
  }
  return false;
}

// Whether U can be reached from A without executing the terminator of block T.
bool Analyzer::bypasses(const Instruction *A, const Instruction *U, const BasicBlock *T) {
  const BasicBlock *AB = A->getParent(), *UB = U->getParent();
  if (AB == UB) { for (const Instruction &I : *AB) { if (&I == A) return true; if (&I == U) break; } }
  if (AB == T) return false;  // T's terminator follows A before the block is left
  SmallVector<const BasicBlock *, 16> work;
  SmallPtrSet<const BasicBlock *, 32> seen;
  for (const BasicBlock *X : successors(AB)) if (seen.insert(X).second) work.push_back(X);
  while (!work.empty()) {
    const BasicBlock *B = work.pop_back_val();
    if (B == UB) return true;
    if (B == T) continue;
    for (const BasicBlock *X : successors(B)) if (seen.insert(X).second) work.push_back(X);
  }
  return false;
}

// Downgrade for loop-carried state (see W_LOOPSTATE): in a frame of the use's calling context, the input (or the
// call that leads to it) and the use (or the call that leads to it) lie in one loop, every path from the input to
// the use crosses a back edge of a loop containing both, and the use is control dependent on a branch inside such
// a loop whose condition is computed from loop-carried state: (1) for a branch that stays in the loop, a header
// phi of such a loop, a value loaded from a stack slot or global that the loop changes other than by storing
// constants (a non-constant store, a call given its address, a call of an analysed function that stores to the
// global), or a call of an analysed function on such values; (2) for a branch that leaves the loop, a counter (a
// header phi that starts at constants and only changes by +/- constant steps without signed overflow) whose
// values after the first iteration all take the branch's other edge.
// A value that is one of a few constants (a constant, or a phi / select / cast of such): the label views follow
// it when it is stored (see viewsRecord), so it is no state the loop rule needs to assume.
static bool constantChoice(const Value *V, unsigned depth) {
  if (isa<Constant>(V)) return true;
  if (depth > 4) return false;
  if (auto *C = dyn_cast<CastInst>(V)) return constantChoice(C->getOperand(0), depth + 1);
  if (auto *S = dyn_cast<SelectInst>(V)) return constantChoice(S->getTrueValue(), depth + 1) && constantChoice(S->getFalseValue(), depth + 1);
  if (auto *P = dyn_cast<PHINode>(V)) {
    if (P->getNumIncomingValues() > 8) return false;
    for (const Value *x : P->incoming_values()) if (x != P && !constantChoice(x, depth + 1)) return false;
    return true;
  }
  return false;
}

// Whether an analysed function stores through its pointer parameter n (or passes it on) anything but one of a
// few constants (which the label views follow, see viewsRecord).
bool Analyzer::paramWritesComputed(const Function *F, unsigned n, unsigned depth) {
  if (!F || F->isDeclaration() || n >= F->arg_size() || depth > 6) return true;
  auto key = std::make_pair(F, n);
  auto it = paramWriters.find(key);
  if (it != paramWriters.end()) return it->second;
  paramWriters[key] = true;  // (recursion)
  bool r = false;
  SmallVector<const Value *, 8> work{F->getArg(n)};
  SmallPtrSet<const Value *, 16> seen;
  while (!work.empty() && !r) {
    const Value *P = work.pop_back_val();
    if (!seen.insert(P).second) continue;
    for (const User *U : P->users()) {
      if (isa<LoadInst>(U)) continue;
      if (auto *S = dyn_cast<StoreInst>(U)) { if (S->getValueOperand() == P || !constantChoice(S->getValueOperand(), 0)) r = true; continue; }
      if (isa<GetElementPtrInst>(U) || isa<BitCastInst>(U)) { work.push_back(U); continue; }
      if (auto *C = dyn_cast<CallBase>(U)) {
        auto *H = dyn_cast<Function>(C->getCalledOperand()->stripPointerCasts());
        for (unsigned i = 0; i < C->arg_size() && !r; ++i) if (C->getArgOperand(i) == P) r = paramWritesComputed(H, i, depth + 1);
        continue;
      }
      r = true;
    }
  }
  return paramWriters[key] = r;
}

bool Analyzer::writesGlobal(const Function *F, const GlobalVariable *G, unsigned depth) {
  auto key = std::make_pair(F, (const Value *)G);
  auto it = globalWriters.find(key);
  if (it != globalWriters.end()) return it->second;
  globalWriters[key] = false;  // (recursion)
  bool r = false;
  for (const BasicBlock &B : *F) {
    for (const Instruction &I : B) {
      if (auto *S = dyn_cast<StoreInst>(&I)) { if (S->getPointerOperand()->stripInBoundsOffsets() == G && !constantChoice(S->getValueOperand(), 0)) r = true; }
      else if (auto *C = dyn_cast<CallBase>(&I)) {
        auto *H = dyn_cast<Function>(C->getCalledOperand()->stripPointerCasts());
        for (unsigned i = 0; i < C->arg_size(); ++i)
          if (C->getArgOperand(i)->getType()->isPointerTy() && C->getArgOperand(i)->stripInBoundsOffsets() == G && paramWritesComputed(H, i, 0)) r = true;
        if (!H) r = true;  // an indirect call
        else if (!H->isDeclaration() && depth < 8 && writesGlobal(H, G, depth + 1)) r = true;
      }
      if (r) break;
    }
    if (r) break;
  }
  return globalWriters[key] = r;
}

bool Analyzer::loopWritten(const LoadInst *Ld, const Loop *L) {
  const Value *base = Ld->getPointerOperand()->stripInBoundsOffsets();
  auto *G = dyn_cast<GlobalVariable>(base);
  if (!isa<AllocaInst>(base) && !G) return false;
  for (const BasicBlock *B : L->blocks())
    for (const Instruction &I : *B) {
      if (auto *S = dyn_cast<StoreInst>(&I)) {
        if (S->getPointerOperand()->stripInBoundsOffsets() == base && !constantChoice(S->getValueOperand(), 0)) return true;
        continue;
      }
      auto *C = dyn_cast<CallBase>(&I);
      if (!C) continue;
      auto *H = dyn_cast<Function>(C->getCalledOperand()->stripPointerCasts());
      for (unsigned i = 0; i < C->arg_size(); ++i)
        if (C->getArgOperand(i)->getType()->isPointerTy() && C->getArgOperand(i)->stripInBoundsOffsets() == base && paramWritesComputed(H, i, 0)) return true;
      if (G && H && !H->isDeclaration() && writesGlobal(H, G, 0)) return true;
    }
  return false;
}

// The values the header phi P of loop L can have after at least one back edge since L was entered: [lo, hi]
// (signed), when P starts at constants and every incoming value from inside L is P +/- a constant step of one
// sign without signed overflow.
static bool laterRange(const PHINode *P, const Loop *L, APInt &lo, APInt &hi) {
  if (!P->getType()->isIntegerTy() || P->getType()->getIntegerBitWidth() > 64 || P->getParent() != L->getHeader()) return false;
  unsigned w = P->getType()->getIntegerBitWidth();
  bool init = false;
  int sign = 0;
  APInt cmin(w, 0), cmax(w, 0), smin(w, 0), smax(w, 0);
  for (unsigned i = 0; i < P->getNumIncomingValues(); ++i) {
    const Value *v = P->getIncomingValue(i);
    if (!L->contains(P->getIncomingBlock(i))) {
      auto *K = dyn_cast<ConstantInt>(v);
      if (!K) return false;
      APInt k = K->getValue();
      if (!init) { cmin = cmax = k; init = true; }
      else { if (k.slt(cmin)) cmin = k; if (k.sgt(cmax)) cmax = k; }
      continue;
    }
    auto *BO = dyn_cast<BinaryOperator>(v);
    if (!BO || BO->getOperand(0) != P || !BO->hasNoSignedWrap() || !isa<ConstantInt>(BO->getOperand(1))) return false;
    APInt s = cast<ConstantInt>(BO->getOperand(1))->getValue();
    if (BO->getOpcode() == Instruction::Sub) s = -s;
    else if (BO->getOpcode() != Instruction::Add) return false;
    if (s.isNullValue()) return false;
    int sg = s.isNegative() ? -1 : 1;
    if (sign && sg != sign) return false;
    if (!sign) smin = smax = s;
    else { if (s.slt(smin)) smin = s; if (s.sgt(smax)) smax = s; }
    sign = sg;
  }
  if (!init || !sign) return false;
  bool ov = false;
  if (sign > 0) { lo = cmin.sadd_ov(smin, ov); hi = APInt::getSignedMaxValue(w); }
  else { hi = cmax.sadd_ov(smax, ov); lo = APInt::getSignedMinValue(w); }
  return !ov;
}

static bool icmpEval(CmpInst::Predicate p, const APInt &a, const APInt &b);

// Whether the edge test t fails for every value of its base in [lo, hi] (signed).
static bool rangeFails(const EdgeTest &t, const APInt &lo0, const APInt &hi0) {
  APInt lo = lo0, hi = hi0;
  for (const Instruction *I : t.ops) {
    if (!isa<SExtInst>(I)) return false;  // only an order preserving widening
    unsigned dw = I->getType()->getIntegerBitWidth();
    lo = lo.sext(dw); hi = hi.sext(dw);
  }
  if (t.isSwitch) {
    if (t.caseDefault) return false;
    for (const APInt &k : t.cases) if (k.getBitWidth() == lo.getBitWidth() && k.sge(lo) && k.sle(hi)) return false;
    return true;
  }
  if (t.kNull || t.k.getBitWidth() != lo.getBitWidth()) return false;
  const APInt &k = t.k;
  switch (t.pred) {
  case CmpInst::ICMP_EQ: return k.slt(lo) || k.sgt(hi);
  case CmpInst::ICMP_NE: return lo == hi && lo == k;
  case CmpInst::ICMP_SGT: case CmpInst::ICMP_SGE: case CmpInst::ICMP_SLT: case CmpInst::ICMP_SLE:
    return !icmpEval(t.pred, lo, k) && !icmpEval(t.pred, hi, k);
  case CmpInst::ICMP_UGT: case CmpInst::ICMP_UGE: case CmpInst::ICMP_ULT: case CmpInst::ICMP_ULE:
    // on non-negative values the unsigned order is the signed one
    if (lo.isNegative() || k.isNegative()) return false;
    return !icmpEval(t.pred, lo, k) && !icmpEval(t.pred, hi, k);
  default: return false;
  }
}

bool Analyzer::counterRulesOut(FuncInfo *fi, const Instruction *A, const BasicBlock *X, const BasicBlock *UB, ArrayRef<const Loop *> both) {
  const BasicBlock *AB = A->getParent();
  for (const Loop *L : both) {
    if (!L->contains(X)) continue;
    const BasicBlock *H = L->getHeader();
    // the input cannot re-enter L from outside before the use (which would restart the counter)
    bool reenter = false;
    for (const BasicBlock *P : predecessors(H)) if (!L->contains(P) && reaches(AB, P)) reenter = true;
    if (reenter) continue;
    // within one iteration (no edge back to H): which successors of X reach the use, and does every path from H
    // to the use pass X
    auto within = [&](const BasicBlock *from, const BasicBlock *avoid) {
      if (from == UB) return true;
      SmallVector<const BasicBlock *, 16> work{from};
      SmallPtrSet<const BasicBlock *, 32> seen{from};
      while (!work.empty()) {
        const BasicBlock *B = work.pop_back_val();
        for (const BasicBlock *Y : successors(B)) {
          if (Y == H || Y == avoid || !L->contains(Y)) continue;
          if (Y == UB) return true;
          if (seen.insert(Y).second) work.push_back(Y);
        }
      }
      return false;
    };
    if (X != H && within(H, X)) continue;
    const BasicBlock *useSide = nullptr;
    bool several = false;
    for (const BasicBlock *Y : successors(X)) {
      if (!L->contains(Y) || Y == H || !within(Y, nullptr)) continue;
      if (useSide && useSide != Y) several = true;
      useSide = Y;
    }
    if (!useSide || several) continue;
    // every path from the input to the use goes around L
    {
      bool direct = false;  // (in the use's own block, the use precedes the input: see loopSeparatedAt)
      SmallVector<const BasicBlock *, 16> work;
      SmallPtrSet<const BasicBlock *, 32> seen;
      for (const BasicBlock *Y : successors(AB)) if (!(Y == H && L->contains(AB)) && seen.insert(Y).second) work.push_back(Y);
      while (!work.empty() && !direct) {
        const BasicBlock *B = work.pop_back_val();
        if (B == UB) { direct = true; break; }
        for (const BasicBlock *Y : successors(B)) if (!(Y == H && L->contains(B)) && seen.insert(Y).second) work.push_back(Y);
      }
      if (direct) continue;
    }
    EdgeTest t;
    if (!decodeEdge(X, useSide, t)) continue;
    auto *P = dyn_cast<PHINode>(t.base);
    APInt lo, hi;
    if (!P || !laterRange(P, L, lo, hi)) continue;
    if (rangeFails(t, lo, hi)) return true;
  }
  return false;
}

bool Analyzer::loopSeparatedAt(const LabelInfo &li, const Function *G, const BasicBlock *UB, const Instruction *UI) {
  const Instruction *A = nullptr;
  for (auto &c : li.chain) if (c.first == G) { A = c.second; break; }
  if (!A || A == UI) return false;
  FuncInfo *fi = info(G);
  const BasicBlock *AB = A->getParent();
  SmallVector<const Loop *, 4> both;
  for (const Loop *L = fi->LI->getLoopFor(AB); L; L = L->getParentLoop()) if (L->contains(UB)) both.push_back(L);
  if (both.empty()) return false;
  auto isBack = [&](const BasicBlock *X, const BasicBlock *Y) {
    for (const Loop *L : both) if (L->getHeader() == Y && L->contains(X)) return true;
    return false;
  };
  if (AB == UB) for (const Instruction &I : *AB) { if (&I == A) return false; if (&I == UI) break; }
  {
    SmallVector<const BasicBlock *, 16> work;
    SmallPtrSet<const BasicBlock *, 32> seen;
    auto push = [&](const BasicBlock *X, const BasicBlock *Y) { if (!isBack(X, Y) && seen.insert(Y).second) work.push_back(Y); };
    for (const BasicBlock *Y : successors(AB)) push(AB, Y);
    while (!work.empty()) {
      const BasicBlock *B = work.pop_back_val();
      if (B == UB) return false;
      for (const BasicBlock *Y : successors(B)) push(B, Y);
    }
  }
  std::function<bool(const Value *, unsigned)> fromHeaderPhi = [&](const Value *V, unsigned d) -> bool {
    auto *I = dyn_cast<Instruction>(V);
    if (!I || I->getFunction() != G || d > 8) return false;
    if (auto *P = dyn_cast<PHINode>(I)) { for (const Loop *L : both) if (L->getHeader() == P->getParent()) return true; }
    if (auto *Ld = dyn_cast<LoadInst>(I)) {
      for (const Loop *L : both) if (L->contains(Ld->getParent()) && loopWritten(Ld, L)) return true;
      return false;
    }
    if (auto *CB = dyn_cast<CallBase>(I)) {
      auto *F = dyn_cast<Function>(CB->getCalledOperand()->stripPointerCasts());
      if (!F || F->isDeclaration()) return false;
      for (const Use &U : CB->args()) if (fromHeaderPhi(U.get(), d + 1)) return true;
      return false;
    }
    if (isa<AllocaInst>(I)) return false;
    for (const Use &U : I->operands()) if (fromHeaderPhi(U.get(), d + 1)) return true;
    return false;
  };
  auto cd = fi->cd.find(UB);
  if (cd == fi->cd.end()) return false;
  for (const BasicBlock *X : cd->second) {
    const Loop *in = nullptr;
    for (const Loop *L : both) if (L->contains(X)) { in = L; break; }
    if (!in) continue;
    bool leaves = false;
    for (const BasicBlock *Y : successors(X)) leaves |= !in->contains(Y);
    if (leaves) { if (counterRulesOut(fi, A, X, UB, both)) return true; continue; }
    const Instruction *T = X->getTerminator();
    const Value *C = nullptr;
    if (auto *Br = dyn_cast<BranchInst>(T)) { if (Br->isConditional()) C = Br->getCondition(); }
    else if (auto *Sw = dyn_cast<SwitchInst>(T)) C = Sw->getCondition();
    if (C && fromHeaderPhi(C, 0)) return true;
  }
  return false;
}

bool Analyzer::loopSeparated(uint32_t lid, Frame &fr, const Instruction *useI) {
  auto key = std::make_tuple(lid, fr.ctx, useI);
  auto it = loopCache.find(key);
  if (it != loopCache.end()) return it->second;
  bool r = false;
  const LabelInfo &li = labels[lid];
  const BasicBlock *U = useI->getParent();
  const Instruction *UI = useI;
  for (Frame *p = &fr; p && !r; p = p->parent) {
    r = loopSeparatedAt(li, p->fi->F, U, UI);
    if (!p->site) break;
    UI = p->site;
    U = p->site->getParent();
  }
  return loopCache[key] = r;
}

bool Analyzer::reaches(const BasicBlock *from, const BasicBlock *to) {
  if (from == to) return true;
  SmallVector<const BasicBlock *, 16> work{from};
  SmallPtrSet<const BasicBlock *, 32> seen{from};
  while (!work.empty()) {
    const BasicBlock *B = work.pop_back_val();
    for (const BasicBlock *X : successors(B)) {
      if (X == to) return true;
      if (seen.insert(X).second) work.push_back(X);
    }
  }
  return false;
}

static bool icmpEval(CmpInst::Predicate p, const APInt &a, const APInt &b) {
  switch (p) {
  case CmpInst::ICMP_EQ: return a == b;
  case CmpInst::ICMP_NE: return a != b;
  case CmpInst::ICMP_SGT: return a.sgt(b);
  case CmpInst::ICMP_SGE: return a.sge(b);
  case CmpInst::ICMP_SLT: return a.slt(b);
  case CmpInst::ICMP_SLE: return a.sle(b);
  case CmpInst::ICMP_UGT: return a.ugt(b);
  case CmpInst::ICMP_UGE: return a.uge(b);
  case CmpInst::ICMP_ULT: return a.ult(b);
  case CmpInst::ICMP_ULE: return a.ule(b);
  default: return true;
  }
}

// The test the edge D -> S puts on a value (only when S is reached from D by that edge alone).
bool Analyzer::decodeEdge(const BasicBlock *D, const BasicBlock *S, EdgeTest &t) {
  const Instruction *T = D->getTerminator();
  const Value *X = nullptr;
  if (auto *Br = dyn_cast<BranchInst>(T)) {
    if (!Br->isConditional() || Br->getSuccessor(0) == Br->getSuccessor(1)) return false;
    bool taken = Br->getSuccessor(0) == S;
    const Value *C = Br->getCondition();
    if (auto *IC = dyn_cast<ICmpInst>(C)) {
      const Value *a = IC->getOperand(0), *b = IC->getOperand(1);
      CmpInst::Predicate p = IC->getPredicate();
      if (isa<Constant>(a) && !isa<Constant>(b)) { std::swap(a, b); p = CmpInst::getSwappedPredicate(p); }
      if (auto *K = dyn_cast<ConstantInt>(b)) { if (K->getBitWidth() > 64) return false; t.k = K->getValue(); }
      else if (isa<ConstantPointerNull>(b)) { t.kNull = true; t.k = APInt(64, 0); }
      else return false;
      t.pred = taken ? p : CmpInst::getInversePredicate(p);
      X = a;
    } else {
      if (!C->getType()->isIntegerTy(1)) return false;
      X = C;
      t.pred = CmpInst::ICMP_EQ;
      t.k = APInt(1, taken ? 1 : 0);
    }
  } else if (auto *Sw = dyn_cast<SwitchInst>(T)) {
    t.isSwitch = true;
    X = Sw->getCondition();
    if (X->getType()->getIntegerBitWidth() > 64) return false;
    bool isDefault = Sw->getDefaultDest() == S;
    for (auto &cs : Sw->cases()) {
      if (cs.getCaseSuccessor() == S) t.cases.push_back(cs.getCaseValue()->getValue());
      else if (isDefault) t.cases.push_back(cs.getCaseValue()->getValue());
    }
    t.caseDefault = isDefault;  // default edge: the value is none of the listed cases
    if (isDefault && Sw->getNumSuccessors() > 1) {
      // a case successor equal to the default: those values also reach S
      SmallVector<APInt, 4> keep;
      for (auto &cs : Sw->cases()) if (cs.getCaseSuccessor() != S) keep.push_back(cs.getCaseValue()->getValue());
      t.cases = keep;
    }
  } else return false;
  // strip value transformations by constants down to the tested base value
  for (unsigned guard = 0; guard < 8; ++guard) {
    auto *I = dyn_cast<Instruction>(X);
    if (!I) break;
    if (isa<ZExtInst>(I) || isa<SExtInst>(I) || isa<TruncInst>(I)) { t.ops.push_back(I); X = I->getOperand(0); continue; }
    if (auto *B = dyn_cast<BinaryOperator>(I)) {
      unsigned op = B->getOpcode();
      if ((op == Instruction::Add || op == Instruction::Sub || op == Instruction::Xor || op == Instruction::And || op == Instruction::Or) && isa<ConstantInt>(B->getOperand(1))) {
        t.ops.push_back(I); X = B->getOperand(0); continue;
      }
    }
    // a truth value of a comparison with a constant: keep the comparison as the base (a phi / call under it is
    // still handled through it in valueImpossible)
    break;
  }
  std::reverse(t.ops.begin(), t.ops.end());  // innermost first
  t.base = X;
  return true;
}

bool Analyzer::testHolds(const EdgeTest &t, const Cand &c) {
  if (!c.known) {
    if (!c.nonzero) return true;
    // some non-null address: only (in)equality with null is decided, and only without transformations
    if (!t.kNull || !t.ops.empty() || t.isSwitch) return true;
    if (t.pred == CmpInst::ICMP_EQ) return false;
    return true;
  }
  APInt v = c.v;
  for (const Instruction *I : t.ops) {
    unsigned dw = I->getType()->getIntegerBitWidth();
    if (dw > 64) return true;
    if (isa<ZExtInst>(I)) v = v.zextOrTrunc(dw);
    else if (isa<SExtInst>(I)) v = v.sextOrTrunc(dw);
    else if (isa<TruncInst>(I)) v = v.trunc(dw);
    else {
      APInt k = cast<ConstantInt>(I->getOperand(1))->getValue();
      if (k.getBitWidth() != v.getBitWidth()) v = v.sextOrTrunc(k.getBitWidth());
      switch (I->getOpcode()) {
      case Instruction::Add: v = v + k; break;
      case Instruction::Sub: v = v - k; break;
      case Instruction::Xor: v = v ^ k; break;
      case Instruction::And: v = v & k; break;
      case Instruction::Or: v = v | k; break;
      default: return true;
      }
    }
  }
  if (t.isSwitch) {
    bool in = false;
    for (const APInt &k : t.cases) if (k.getBitWidth() == v.getBitWidth() && k == v) in = true;
    return t.caseDefault ? !in : in;
  }
  APInt k = t.k;
  if (k.getBitWidth() != v.getBitWidth()) { if (t.kNull) k = APInt(v.getBitWidth(), 0); else return true; }
  return icmpEval(t.pred, v, k);
}

Cand Analyzer::candOf(const Value *V) {
  if (auto *K = dyn_cast<ConstantInt>(V)) { if (K->getBitWidth() <= 64) return Cand{true, false, K->getValue()}; return Cand{false, false, APInt()}; }
  if (isa<ConstantPointerNull>(V)) return Cand{true, false, APInt(64, 0)};
  if (V->getType()->isPointerTy()) {
    const Value *b = V->stripInBoundsOffsets();
    if (isa<AllocaInst>(b) || (isa<GlobalVariable>(b) && !cast<GlobalVariable>(b)->hasExternalWeakLinkage())) return Cand{false, true, APInt()};
  }
  return Cand{false, false, APInt()};
}

// Whether X cannot satisfy all `tests` on any path from A on (A: the input call or the call site that leads to it).
bool Analyzer::valueImpossible(const Value *X, const std::vector<const EdgeTest *> &tests, const Instruction *A, const LabelInfo &li, unsigned depth, const Instruction *useI) {
  if (depth > 3) return false;
  auto allHold = [&](const Cand &c) { for (const EdgeTest *t : tests) if (!testHolds(*t, c)) return false; return true; };
  if (auto *P = dyn_cast<PHINode>(X)) {
    if (P->getFunction() != A->getFunction()) return false;
    const BasicBlock *PB = P->getParent();
    bool cyclic = reaches(PB, A->getParent());
    if (cyclic) {
      // The merge lies on a cycle with the input (a flag set in a loop that reads the input). The value tested
      // is that of the merge's latest execution; it follows the input when every path from the input to each
      // test enters the merge block (then only incoming edges reachable from the input count). Other phis
      // among the incoming values are not followed.
      // Each test must also lie on every path from the input to the use (else the use may follow the input in
      // the same iteration, after a test made before the input).
      if (depth > 0 || !useI) return false;
      for (const EdgeTest *t : tests) if (!t->from || reachesAvoiding(A, t->from, PB) || bypasses(A, useI, t->from)) return false;
    }
    for (unsigned i = 0; i < P->getNumIncomingValues(); ++i) {
      const BasicBlock *pred = P->getIncomingBlock(i);
      if (!reaches(A->getParent(), pred)) continue;
      const Value *iv = P->getIncomingValue(i);
      if (auto *Q = dyn_cast<PHINode>(iv)) { if (!cyclic && Q != P && valueImpossible(Q, tests, A, li, depth + 1)) continue; return false; }
      if (auto *Q = dyn_cast<CallInst>(iv)) { if (!cyclic && Q == A && valueImpossible(Q, tests, A, li, depth + 1)) continue; return false; }
      if (allHold(candOf(iv))) return false;
    }
    return true;
  }
  if (auto *CI = dyn_cast<CallInst>(X)) {
    const Function *F2 = CI->getCalledFunction();
    if (!F2 || F2->isDeclaration() || CI != A) return false;
    // the input lies inside this call: anchor in the callee
    const Instruction *A2 = nullptr;
    for (auto &c : li.chain) if (c.first == F2) { A2 = c.second; break; }
    if (!A2) return false;
    for (const BasicBlock &B : *F2) {
      auto *R = dyn_cast<ReturnInst>(B.getTerminator());
      if (!R || !R->getReturnValue()) continue;
      if (!reaches(A2->getParent(), &B)) continue;
      const Value *rv = R->getReturnValue();
      if (auto *Q = dyn_cast<PHINode>(rv)) { if (valueImpossible(Q, tests, A2, li, depth + 1)) continue; return false; }
      // the result of the call inside the callee that leads to the input
      if (auto *Q = dyn_cast<CallInst>(rv)) { if (Q == A2 && valueImpossible(Q, tests, A2, li, depth + 1)) continue; return false; }
      if (allHold(candOf(rv))) return false;
    }
    return true;
  }
  return false;
}

void Analyzer::edgeTests(FuncInfo *fi, const BasicBlock *U, std::vector<EdgeTest> &out) {
  DomTreeNode *N = fi->DT->getNode(U);
  if (!N) return;
  const BasicBlock *child = U;
  for (DomTreeNode *D = N->getIDom(); D; D = D->getIDom()) {
    const BasicBlock *DB = D->getBlock();
    for (const BasicBlock *S : successors(DB)) {
      if (!fi->DT->dominates(BasicBlockEdge(DB, S), U)) continue;
      EdgeTest t;
      if (decodeEdge(DB, S, t)) { t.from = DB; out.push_back(std::move(t)); }
      break;
    }
    child = DB;
  }
  (void)child;
}

bool Analyzer::infeasibleAt(const LabelInfo &li, const Function *G, const BasicBlock *U, const Instruction *useI) {
  const Instruction *A = nullptr;
  for (auto &c : li.chain) if (c.first == G) { A = c.second; break; }
  if (!A || A == useI) return false;
  FuncInfo *fi = info(G);
  std::vector<EdgeTest> atU, atA;
  edgeTests(fi, U, atU);
  if (atU.empty()) return false;
  // group the tests at the use by their base value
  std::map<const Value *, std::vector<const EdgeTest *>> byBase;
  for (const EdgeTest &t : atU) byBase[t.base].push_back(&t);
  bool aTests = false;
  for (auto &kv : byBase) {
    const Value *X = kv.first;
    if (valueImpossible(X, kv.second, A, li, 0, useI)) return true;
    // a truth value (or a small value) tested both on the way to the input and on the way to the use
    auto *XI = dyn_cast<Instruction>(X);
    if (!XI || XI->getFunction() != G || fi->cyc.count(XI->getParent()) || !X->getType()->isIntegerTy(1)) continue;
    if (!aTests) { edgeTests(fi, A->getParent(), atA); aTests = true; }
    std::vector<const EdgeTest *> both = kv.second;
    for (const EdgeTest &t : atA) if (t.base == X) both.push_back(&t);
    if (both.size() == kv.second.size()) continue;
    bool any = false;
    for (int c = 0; c < 2 && !any; ++c) {
      Cand k{true, false, APInt(1, c)};
      bool ok = true;
      for (const EdgeTest *t : both) ok &= testHolds(*t, k);
      any = ok;
    }
    if (!any) return true;
  }
  return false;
}

bool Analyzer::infeasibleFlow(uint32_t lid, Frame &fr, const Instruction *useI) {
  auto key = std::make_tuple(lid, fr.ctx, useI);
  auto it = infeasCache.find(key);
  if (it != infeasCache.end()) return it->second;
  bool r = false;
  const LabelInfo &li = labels[lid];
  // the use in its function, then each call site of the calling context in its caller
  const BasicBlock *U = useI->getParent();
  const Instruction *UI = useI;
  for (Frame *p = &fr; p && !r; p = p->parent) {
    r = infeasibleAt(li, p->fi->F, U, UI);
    if (!p->site) break;
    UI = p->site;
    U = p->site->getParent();
  }
  return infeasCache[key] = r;
}

// ------------------------------------------------------------------ certain reachability
// A must claim is conditional: if the input event executes (in the reported calling context) and the program continues
// normally, the use executes with input bytes in its operand. crCheck establishes the control part: from the input
// event every continuation - followed through returns to the callers and through every callee entered on the way, which
// must return - reaches the use, where a branch is followed only along the outcome(s) the analysis saw in that
// activation when that is a single one (constants), only along its success outcome when it tests the result of the
// input call itself (the first time it ran) or of an allocation / open, along the outcome toward the use when it tests a
// fresh nondeterministic value (rand) nothing else tests, along the iteration's outcome at the exit test of a loop whose
// trip count is a known constant, and along every outcome otherwise. A continuation that returns before the use, calls a
// function that may not return, reaches an unresolved indirect call or unknown control transfer, or loops back through a
// loop whose trip count is not bounded breaks it; so does any bound of the search. The data part (the bytes stay input
// on every followed path) is W_SOMEPATH, set at the merges of the analysis (see joinState).

// Success outcomes of input calls (the event is the call returning input) and of allocations / opens.
void Analyzer::recordSucc(Frame &fr, const CallBase &CB, const std::string &name, ArrayRef<AV> args) {
  Type *RT = CB.getType();
  SuccRange r;
  auto intRange = [&](int64_t lo, int64_t hi) {
    if (!RT->isIntegerTy() || RT->getIntegerBitWidth() > 64 || RT->getIntegerBitWidth() < 8 || hi < lo) return false;
    unsigned w = RT->getIntegerBitWidth();
    APInt mx = APInt::getSignedMaxValue(w);
    r.lo = APInt(w, (uint64_t)lo, true);
    r.hi = (hi == INT64_MAX || (w < 64 && hi > mx.getSExtValue())) ? mx : APInt(w, (uint64_t)hi, true);
    return r.lo.sle(r.hi);
  };
  auto count = [&](unsigned i) -> int64_t { return i < args.size() && args[i].isInt() && args[i].iv > 0 ? args[i].iv : INT64_MAX; };
  static const std::set<std::string> ptrIn = {"fgets", "fgetws", "fgets_unlocked", "gets", "gets_s", "_getws", "getenv", "_wgetenv", "secure_getenv",
                                              "__secure_getenv"};
  static const std::set<std::string> ptrAlloc = {"malloc", "calloc", "realloc", "reallocarray", "valloc", "aligned_alloc", "memalign", "strdup",
                                                 "_strdup", "__strdup", "strndup", "wcsdup", "_wcsdup", "_ZnwmRKSt9nothrow_t", "_ZnamRKSt9nothrow_t",
                                                 "HeapAlloc", "HeapReAlloc", "LocalAlloc", "GlobalAlloc", "fopen", "fopen64", "_wfopen", "freopen",
                                                 "freopen64", "fdopen", "tmpfile", "opendir", "fdopendir", "ldap_init", "ldap_initA", "ldap_initW",
                                                 "ldap_open", "ldap_openA", "ldap_openW", "ldap_sslinit", "ldap_sslinitA", "ldap_sslinitW"};
  // acquisitions that report success by a status: 0 (a connection, a socket set-up, the socket library) or a descriptor
  static const std::set<std::string> zeroOk = {"ldap_connect", "ldap_bind_s", "ldap_bind_sA", "ldap_bind_sW", "ldap_simple_bind_s",
                                               "ldap_simple_bind_sA", "ldap_simple_bind_sW", "connect", "bind", "listen", "WSAStartup"};
  static const std::set<std::string> descOk = {"socket", "accept", "open", "open64", "_open", "_wopen", "openat", "creat", "dup", "dup2"};
  bool ok = false;
  if (RT->isPointerTy() && ptrIn.count(name)) { r.ptr = true; ok = true; }
  else if (RT->isPointerTy() && ptrAlloc.count(name)) { r.ptr = true; r.alloc = true; ok = true; }
  else if (zeroOk.count(name)) { ok = intRange(0, 0); r.alloc = true; }
  else if (descOk.count(name)) { ok = intRange(0, INT64_MAX); r.alloc = true; }
  else if (name == "recv" || name == "recvfrom" || name == "read" || name == "_read" || name == "pread" || name == "pread64") ok = intRange(1, count(2));
  else if (name == "fread" || name == "fread_unlocked") ok = intRange(1, count(2));
  else if (name == "ReadFile" || name == "ReadConsoleA" || name == "ReadConsoleW") ok = intRange(1, INT64_MAX);
  else if (name == "GetEnvironmentVariableA" || name == "GetEnvironmentVariableW") { int64_t n = count(2); ok = intRange(1, n == INT64_MAX ? n : n - 1); }
  else if (name == "getline" || name == "getdelim" || name == "__getdelim") ok = intRange(1, INT64_MAX);
  else if (name == "getchar" || name == "fgetc" || name == "getc" || name == "_IO_getc") ok = intRange(0, 255);
  else if (name == "fgetwc" || name == "getwc" || name == "getwchar") ok = intRange(0, 0x10FFFF);
  if (ok) succRanges[{fr.ctx, &CB}] = r;
}

void Analyzer::recordScanSucc(Frame &fr, const CallBase &CB, int64_t first, int64_t count) {
  Type *RT = CB.getType();
  if (!RT->isIntegerTy() || RT->getIntegerBitWidth() > 64 || RT->getIntegerBitWidth() < 8) return;
  unsigned w = RT->getIntegerBitWidth();
  APInt mx = APInt::getSignedMaxValue(w);
  if (count >= 0 && count < first) return;
  SuccRange r;
  r.lo = APInt(w, (uint64_t)first, true);
  r.hi = count < 0 ? mx : APInt(w, (uint64_t)count, true);
  succRanges[{fr.ctx, &CB}] = r;
}

// Whether the edge test t fails for every value of its base in [lo, hi] (signed), after casts that keep those values.
static bool rangeFailsOps(const EdgeTest &t0, APInt lo, APInt hi) {
  for (const Instruction *I : t0.ops) {
    if (!I->getType()->isIntegerTy()) return false;
    unsigned dw = I->getType()->getIntegerBitWidth();
    if (isa<SExtInst>(I)) { lo = lo.sext(dw); hi = hi.sext(dw); }
    else if (isa<ZExtInst>(I)) { if (lo.isNegative()) return false; lo = lo.zext(dw); hi = hi.zext(dw); }
    else if (isa<TruncInst>(I)) {
      unsigned sw = lo.getBitWidth();
      if (lo.slt(APInt::getSignedMinValue(dw).sext(sw)) || hi.sgt(APInt::getSignedMaxValue(dw).sext(sw))) return false;
      lo = lo.trunc(dw); hi = hi.trunc(dw);
    } else return false;
  }
  EdgeTest t = t0;
  t.ops.clear();
  return rangeFails(t, lo, hi);
}

// The edge pred -> succ is taken only when the call whose result its branch tests did not succeed (an input call that
// read nothing, an allocation / open that failed). Returns that call (alloc: it is an allocation / open).
const CallBase *Analyzer::failureEdge(int ctx, const BasicBlock *pred, const BasicBlock *succ, bool &alloc) {
  if (succRanges.empty()) return nullptr;
  EdgeTest t;
  if (!decodeEdge(pred, succ, t) || !t.base) return nullptr;
  auto *C = dyn_cast<CallBase>(t.base->stripPointerCasts());
  if (!C) return nullptr;
  auto it = succRanges.find({ctx, C});
  if (it == succRanges.end()) return nullptr;
  const SuccRange &r = it->second;
  bool fails = r.ptr ? (t.kNull && t.ops.empty() && !t.isSwitch && t.pred == CmpInst::ICMP_EQ) : (!t.kNull && rangeFailsOps(t, r.lo, r.hi));
  if (!fails) return nullptr;
  alloc = r.alloc;
  return C;
}

// The operand pointer V (or a pointer it was loaded through) was loaded from a global still at its initializer
// after a call the analysis does not follow that may have changed it (an unmodelled external function for a global
// of external linkage, an unanalysed call for any global).
bool Analyzer::stalePtr(Frame &fr, const State &S, const Value *V, unsigned depth) {
  if (!V || depth > 6) return false;
  auto changeable = [&](int id) {
    const ObjInfo &o = objs[id];
    return o.kind == O_GLOBAL && !o.constant && !S.m.count(id) && ((S.unknownSeen & 2) || ((S.unknownSeen & 1) && o.externVisible));
  };
  for (unsigned g = 0; g < 16; ++g) {
    V = V->stripPointerCasts();
    if (auto *GEP = dyn_cast<GEPOperator>(V)) { V = GEP->getPointerOperand(); continue; }
    break;
  }
  if (auto *L = dyn_cast<LoadInst>(V)) {
    AV pv = eval(fr, L->getPointerOperand());
    if (pv.isPtr()) for (const PT &t : pv.pts) if (changeable(t.obj)) return true;
    return stalePtr(fr, S, L->getPointerOperand(), depth + 1);
  }
  if (auto *P = dyn_cast<PHINode>(V)) { for (const Value *iv : P->incoming_values()) if (stalePtr(fr, S, iv, depth + 1)) return true; return false; }
  if (auto *Se = dyn_cast<SelectInst>(V)) return stalePtr(fr, S, Se->getTrueValue(), depth + 1) || stalePtr(fr, S, Se->getFalseValue(), depth + 1);
  if (auto *A = dyn_cast<Argument>(V)) {
    if (!fr.parent || !fr.site) return false;
    auto *site = cast<CallBase>(fr.site);
    return A->getArgNo() < site->arg_size() && stalePtr(*fr.parent, S, site->getArgOperand(A->getArgNo()), depth + 1);
  }
  if (auto *C = dyn_cast<CallBase>(V)) {
    const Function *F = dyn_cast<Function>(C->getCalledOperand()->stripPointerCasts());
    if (!F || F->isDeclaration()) return false;
    for (const BasicBlock &B : *F)
      if (auto *R = dyn_cast<ReturnInst>(B.getTerminator()))
        if (const Value *rv = R->getReturnValue()) {
          const Value *x = rv->stripPointerCasts();
          if (auto *L = dyn_cast<LoadInst>(x))
            if (auto *G = dyn_cast<GlobalVariable>(L->getPointerOperand()->stripPointerCasts()))
              if (changeable(objFor(O_GLOBAL, G, 0))) return true;
        }
  }
  return false;
}

// An analysed function whose result derives only from rand() / random() (and constants): it reads no other memory
// than its own stack slots, writes none, uses no parameter and calls nothing else.
bool Analyzer::randOnly(const Function *F, unsigned depth) {
  if (!F || F->isDeclaration() || depth > 3) return false;
  auto c = randCache.find(F);
  if (c != randCache.end()) return c->second;
  randCache[F] = false;
  bool ok = true, any = false;
  for (const Argument &A : F->args()) if (!A.use_empty()) ok = false;
  for (const BasicBlock &B : *F) for (const Instruction &I : B) {
    if (!ok) break;
    if (isa<DbgInfoIntrinsic>(I)) continue;
    if (auto *CB = dyn_cast<CallBase>(&I)) {
      const Function *G = dyn_cast<Function>(CB->getCalledOperand()->stripPointerCasts());
      if (!G) { ok = false; break; }
      if (G->isIntrinsic() && (G->getIntrinsicID() == Intrinsic::lifetime_start || G->getIntrinsicID() == Intrinsic::lifetime_end)) continue;
      if (G->isDeclaration() && (G->getName() == "rand" || G->getName() == "random")) { any = true; continue; }
      if (randOnly(G, depth + 1)) { any = true; continue; }
      ok = false;
      break;
    }
    if (auto *L = dyn_cast<LoadInst>(&I)) { if (!isa<AllocaInst>(L->getPointerOperand()->stripPointerCasts())) ok = false; continue; }
    if (auto *St = dyn_cast<StoreInst>(&I)) { if (!isa<AllocaInst>(St->getPointerOperand()->stripPointerCasts())) ok = false; continue; }
    if (isa<AllocaInst>(I) || isa<BinaryOperator>(I) || isa<ICmpInst>(I) || isa<CastInst>(I) || isa<SelectInst>(I) || isa<PHINode>(I) ||
        isa<BranchInst>(I) || isa<SwitchInst>(I) || isa<ReturnInst>(I)) continue;
    ok = false;
  }
  return randCache[F] = ok && any;
}

// The branch of B tests a fresh nondeterministic value that nothing else tests: the condition is computed (by casts,
// comparisons and arithmetic with constants, each value used once) from one call of rand() / random() or of a function
// whose result derives only from them (randOnly).
bool Analyzer::freshRandBranch(const BasicBlock *B) {
  const Instruction *T = B->getTerminator();
  const Value *V = nullptr;
  if (auto *Br = dyn_cast<BranchInst>(T)) { if (Br->isConditional()) V = Br->getCondition(); }
  else if (auto *Sw = dyn_cast<SwitchInst>(T)) V = Sw->getCondition();
  for (unsigned g = 0; V && g < 12; ++g) {
    if (!V->hasOneUse()) return false;
    if (auto *IC = dyn_cast<ICmpInst>(V)) {
      if (isa<Constant>(IC->getOperand(1))) { V = IC->getOperand(0); continue; }
      if (isa<Constant>(IC->getOperand(0))) { V = IC->getOperand(1); continue; }
      return false;
    }
    if (auto *C = dyn_cast<CastInst>(V)) { V = C->getOperand(0); continue; }
    if (auto *BO = dyn_cast<BinaryOperator>(V)) { if (isa<Constant>(BO->getOperand(1))) { V = BO->getOperand(0); continue; } return false; }
    if (auto *CB = dyn_cast<CallBase>(V)) {
      const Function *F = dyn_cast<Function>(CB->getCalledOperand()->stripPointerCasts());
      if (!F) return false;
      if (F->isDeclaration()) return F->getName() == "rand" || F->getName() == "random";
      return randOnly(F, 0);
    }
    return false;
  }
  return false;
}

void Analyzer::loopFacts(FuncInfo *fi) {
  if (fi->loopsDone) return;
  fi->loopsDone = true;
  if (fi->LI->empty()) return;
  Function &F = const_cast<Function &>(*fi->F);
  TargetLibraryInfoImpl TLII(Triple(M.getTargetTriple()));
  TargetLibraryInfo TLI(TLII);
  AssumptionCache AC(F);
  ScalarEvolution SE(F, TLI, AC, *fi->DT, *fi->LI);
  SmallVector<Loop *, 8> work(fi->LI->begin(), fi->LI->end());
  while (!work.empty()) {
    Loop *L = work.pop_back_val();
    for (Loop *C : *L) work.push_back(C);
    if (auto *c = dyn_cast<SCEVConstant>(SE.getConstantMaxBackedgeTakenCount(L))) if (c->getAPInt().getActiveBits() <= 32) fi->bounded.insert(L);
    SmallVector<BasicBlock *, 4> exiting;
    L->getExitingBlocks(exiting);
    for (BasicBlock *X : exiting) {
      // an exit whose count scalar evolution computes (X then dominates the latch): the loop leaves through X after
      // that many back edges at the latest, so it terminates
      const SCEV *ec = SE.getExitCount(L, X);
      if (getenv("LEESA_DBG_SP")) { errs() << "exit " << X->getName() << " of loop " << L->getHeader()->getName() << ": "; ec->print(errs()); errs() << "\n"; }
      if (isa<SCEVCouldNotCompute>(ec)) continue;
      fi->bounded.insert(L);
      auto *c = dyn_cast<SCEVConstant>(ec);
      if (!c || c->getAPInt().getActiveBits() > 16 || c->getAPInt().getZExtValue() > 64) continue;
      int64_t k = (int64_t)c->getAPInt().getZExtValue();
      fi->exitAfter[{L, X}] = k;
      auto it = fi->counted.find(L);
      if (it == fi->counted.end() || k < it->second) fi->counted[L] = k;
    }
  }
}

std::string Analyzer::crKey(const CRState &st) {
  auto pt = [](const void *p) { return std::to_string((uintptr_t)p); };
  std::string k = pt(st.B) + "/" + pt(st.from) + "/" + std::to_string(st.phase);
  SmallVector<std::pair<const Loop *, int64_t>, 2> it = st.it;
  std::sort(it.begin(), it.end());
  for (auto &p : it) k += "/" + pt(p.first) + ":" + std::to_string(p.second);
  return k;
}

Analyzer::CRState Analyzer::crStep(const CRState &st, const BasicBlock *from, const BasicBlock *to, FuncInfo *fi) {
  CRState n;
  n.B = to;
  n.phase = st.phase;
  for (auto &p : st.it) {
    const Loop *L = p.first;
    if (!L->contains(to)) continue;
    n.it.push_back({L, p.second + (to == L->getHeader() && L->contains(from) ? 1 : 0)});
  }
  const Loop *L = fi->LI->getLoopFor(to);
  if (L && L->getHeader() == to && !L->contains(from) && fi->counted.count(L)) n.it.push_back({L, 0});
  return n;
}

static const uint64_t CR_BUDGET = 300000;

Analyzer::CRR Analyzer::crVisit(CRRun &run, const CRState &st, unsigned depth) {
  if (++crSteps > CR_BUDGET) return crFail("bound: the certain-reachability search visited more than " + std::to_string(CR_BUDGET) + " states", nullptr);
  if (depth > 3000) return crFail("bound: a path of more than 3000 blocks", st.B->getTerminator());
  std::string key = crKey(st);
  auto m = run.memo.find(key);
  if (m != run.memo.end()) {
    bool valid = true;
    for (unsigned d : m->second.deps) valid &= run.active.count(d) != 0;
    if (valid) return m->second;
  }
  auto os = run.onStack.find(key);
  if (os != run.onStack.end()) {
    // a cycle back to an earlier state: allowed only inside a loop whose trip count is bounded
    size_t pos = os->second;
    const Loop *L = run.fi->LI->getLoopFor(run.stackBlocks[pos]);
    for (; L; L = L->getParentLoop()) {
      bool all = true;
      for (size_t q = pos; q < run.stackBlocks.size() && all; ++q) all = L->contains(run.stackBlocks[q]);
      if (all) break;
    }
    if (!L) return crFail("a control-flow cycle outside a natural loop", st.B->getTerminator());
    if (!run.fi->bounded.count(L))
      return crFail("a continuation loops back through the loop at " + where(L->getHeader()->getTerminator()) + ", whose trip count is not bounded, without reaching the use",
                    L->getHeader()->getTerminator());
    CRR r;
    r.v = CR_NEUTRAL;
    r.deps.push_back(run.stack[pos].second);
    return r;
  }
  unsigned ser = ++run.serial;
  run.onStack[key] = run.stack.size();
  run.stack.push_back({key, ser});
  run.stackBlocks.push_back(st.B);
  run.active.insert(ser);
  CRR r = crBlock(run, st, depth);
  run.active.erase(ser);
  run.stackBlocks.pop_back();
  run.stack.pop_back();
  run.onStack.erase(key);
  if (r.v == CR_FAIL) r.deps.clear();
  else r.deps.erase(std::remove(r.deps.begin(), r.deps.end(), ser), r.deps.end());
  if (r.v != CR_FAIL || r.why.compare(0, 6, "bound:") != 0) run.memo[key] = r;
  return r;
}

Analyzer::CRR Analyzer::crBlock(CRRun &run, const CRState &st, unsigned depth) {
  const BasicBlock *B = st.B;
  uint8_t phase = st.phase;
  CRR ok;
  ok.v = CR_OK;
  CRR neutral;
  neutral.v = CR_NEUTRAL;
  for (const Instruction *I = st.from ? st.from : &*B->begin(); I; I = I->getNextNode()) {
    if (I == run.target) return ok;
    if (isa<PHINode>(I) || isa<DbgInfoIntrinsic>(I)) continue;
    if (run.input && I == run.input) phase = 1;  // the input call runs again: its success test no longer conditions the claim
    if (auto *CB = dyn_cast<CallBase>(I)) { CRR c = crCall(run, *CB); if (c.v != CR_OK) return c; }
    if (I->isTerminator()) break;
  }
  const Instruction *T = B->getTerminator();
  if (isa<ReturnInst>(T)) return run.target ? crFail("a continuation returns from " + run.F->getName().str() + " before the use", T) : ok;
  if (isa<UnreachableInst>(T)) return crFail("a continuation reaches unreachable code", T);
  SmallVector<const BasicBlock *, 2> next;
  bool orMode = false, cond = false;
  if (auto *Inv = dyn_cast<InvokeInst>(T)) next.push_back(Inv->getNormalDest());
  else if (auto *Br = dyn_cast<BranchInst>(T)) { if (Br->isUnconditional()) next.push_back(Br->getSuccessor(0)); else cond = true; }
  else if (isa<SwitchInst>(T)) cond = true;
  else return crFail("an unknown control transfer", T);
  if (cond) {
    SmallVector<const BasicBlock *, 2> succs;
    for (const BasicBlock *S : successors(B)) if (std::find(succs.begin(), succs.end(), S) == succs.end()) succs.push_back(S);
    SmallVector<const BasicBlock *, 2> seen;
    if (run.known) {
      auto it = brSeen.find({run.ctx, B});
      if (it == brSeen.end()) return neutral;  // never executed in this activation: no continuation gets here
      seen = it->second;
    } else seen = succs;
    bool decided = false;
    // the exit test of a loop with a constant trip count: the iteration decides
    for (const Loop *L = run.fi->LI->getLoopFor(B); L && !decided; L = L->getParentLoop()) {
      auto c = run.fi->exitAfter.find({L, B});
      if (c == run.fi->exitAfter.end()) continue;
      auto p = std::find_if(st.it.begin(), st.it.end(), [&](const std::pair<const Loop *, int64_t> &x) { return x.first == L; });
      if (p == st.it.end()) continue;
      if (p->second > c->second) return neutral;  // not an iteration the loop has
      for (const BasicBlock *S : seen) if ((p->second < c->second) == L->contains(S)) next.push_back(S);
      if (next.empty()) return neutral;
      decided = true;
    }
    if (!decided) {
      if (seen.size() == 1) next = seen;
      else {
        SmallVector<const BasicBlock *, 2> keep;
        bool dropped = false;
        std::string c;
        for (const BasicBlock *S : seen) {
          bool alloc = false;
          const CallBase *fc = failureEdge(run.ctx, B, S, alloc);
          if (fc && (alloc || (fc == run.input && phase == 0))) { dropped = true; if (alloc) c = "the allocation / open at " + where(fc) + " succeeds"; continue; }
          keep.push_back(S);
        }
        if (dropped && !keep.empty()) { next = keep; if (!c.empty()) crConds.insert(c); }
        else { next = seen; orMode = freshRandBranch(B); }
      }
    }
  }
  CRR acc;
  acc.v = orMode ? CR_FAIL : CR_NEUTRAL;
  CRR firstFail;
  for (const BasicBlock *S : next) {
    CRR r = crVisit(run, crStep(st, B, S, run.fi), depth + 1);
    if (orMode) {
      if (r.v == CR_OK) { crConds.insert("the branch at " + where(T) + " on a fresh rand() value takes the outcome toward the use"); return r; }
      if (r.v == CR_NEUTRAL && acc.v == CR_FAIL) acc = r;
      if (r.v == CR_FAIL && firstFail.why.empty()) firstFail = r;
      continue;
    }
    if (r.v == CR_FAIL) return r;
    if (r.v == CR_OK) acc.v = CR_OK;
    for (unsigned d : r.deps) if (std::find(acc.deps.begin(), acc.deps.end(), d) == acc.deps.end()) acc.deps.push_back(d);
  }
  if (orMode && acc.v == CR_FAIL) return firstFail.why.empty() ? crFail("no outcome of the branch reaches the use", T) : firstFail;
  return acc;
}

Analyzer::CRR Analyzer::crCall(CRRun &run, const CallBase &CB) {
  CRR ok;
  ok.v = CR_OK;
  if (auto *II = dyn_cast<IntrinsicInst>(&CB)) {
    if (II->getIntrinsicID() == Intrinsic::trap || II->getIntrinsicID() == Intrinsic::debugtrap) return crFail("a continuation traps", &CB);
    return ok;
  }
  const Value *cv = CB.getCalledOperand()->stripPointerCasts();
  if (isa<InlineAsm>(cv)) return crFail("a continuation runs inline assembly", &CB);
  const CallRec *rec = nullptr;
  if (run.known) { auto it = callSeen.find({run.ctx, &CB}); if (it != callSeen.end()) rec = &it->second; }
  SmallVector<const Function *, 2> tg;
  if (auto *F = dyn_cast<Function>(cv)) tg.push_back(F);
  else {
    if (!rec || rec->unknown || rec->targets.empty()) return crFail("a continuation reaches an indirect call whose targets the analysis did not resolve", &CB);
    tg = rec->targets;
  }
  for (const Function *F : tg) {
    std::string name = F->getName().str();
    if (!name.empty() && name[0] == '\01') name = name.substr(1);
    if (F->isIntrinsic()) continue;
    if (F->isDeclaration()) {
      if (F->doesNotReturn() || CB.doesNotReturn() || noReturnName(name) || name == "error" || name == "error_at_line")
        return crFail("a continuation calls " + name + ", which may not return", &CB);
      bool exec = name.compare(0, 4, "exec") == 0 || name.compare(0, 5, "_exec") == 0 || name.compare(0, 6, "_wexec") == 0 || name == "fexecve";
      bool known = !exec && (returningName(name) || cxxStreamBenign(name) || cxxStreamOpen(name) || fmtApi(name) || sinkApi(name) || pureName(name));
      if (name == "raise" || name == "kill" || name == "abort" || name == "pthread_exit") known = false;
      if (!known) return crFail("a continuation calls the external function " + name + ", which is not a standard routine known to return", &CB);
      continue;
    }
    if (run.known) {
      if (!rec) return crFail("a continuation reaches a call the analysis did not execute", &CB);
      if (rec->unanalysed) return crFail("bound: the call of " + name + " was not analysed (call depth / recursion limit)", &CB);
      if (!rec->returned) return crFail("a continuation calls " + name + ", which does not return in this context", &CB);
    }
    int cctx = -1;
    bool known = false;
    if (run.known) {
      auto ci = ctxIndex.find(std::make_pair(run.ctx, (const Value *)&CB));
      if (ci != ctxIndex.end()) { cctx = ci->second; known = ctxRan.count(cctx) != 0; }
    }
    CRR r = crReturns(known ? cctx : -1, known, F);
    if (r.v != CR_OK) return crFail("the callee " + name + " entered at " + where(&CB) + " may not return: " + r.why, r.at ? r.at : &CB);
  }
  return ok;
}

Analyzer::CRR Analyzer::crReturns(int ctx, bool known, const Function *F) {
  auto key = std::make_pair(known ? ctx : -1, F);
  auto m = crRetMemo.find(key);
  if (m != crRetMemo.end()) return m->second;
  if (crRetBusy.count(key)) return crFail("a recursive call", nullptr);
  if (crNest >= 32) return crFail("bound: more than 32 nested callees", nullptr);
  crRetBusy.insert(key);
  ++crNest;
  CRRun run;
  run.ctx = ctx;
  run.known = known;
  run.F = F;
  run.fi = info(F);
  loopFacts(run.fi);
  CRState st;
  st.B = &F->getEntryBlock();
  CRR r;
  auto ex = known ? ctxExact.find(ctx) : ctxExact.end();
  if (ex != ctxExact.end() && ex->second) {
    // one path, every branch decided: the activation returns when each call it made returns
    r.v = CR_OK;
    for (auto it = callSeen.lower_bound({ctx, nullptr}); it != callSeen.end() && it->first.first == ctx && r.v == CR_OK; ++it)
      if (auto *CB = dyn_cast<CallBase>(it->first.second)) { CRR c = crCall(run, *CB); if (c.v != CR_OK) r = c; }
  } else r = crVisit(run, st, 0);
  if (r.v == CR_NEUTRAL) r = crFail("no path of " + F->getName().str() + " returns", nullptr);
  --crNest;
  crRetBusy.erase(key);
  if (r.v == CR_OK || r.why.compare(0, 6, "bound:") != 0) crRetMemo[key] = r;
  return r;
}

// Every continuation after instruction `after` of run's activation (in a loop with a constant trip count: in any of
// its iterations).
Analyzer::CRR Analyzer::crFrom(CRRun &run, const Instruction *after) {
  run.fi = info(run.F);
  loopFacts(run.fi);
  CRState st;
  if (auto *Inv = dyn_cast<InvokeInst>(after)) st.B = Inv->getNormalDest();
  else { st.B = after->getParent(); st.from = after->getNextNode(); }
  std::vector<std::pair<const Loop *, int64_t>> loops;
  uint64_t combos = 1;
  for (const Loop *L = run.fi->LI->getLoopFor(st.B); L; L = L->getParentLoop()) {
    auto c = run.fi->counted.find(L);
    if (c == run.fi->counted.end()) continue;
    loops.push_back({L, c->second});
    combos *= (uint64_t)c->second + 1;
    if (combos > 512) return crFail("bound: more than 512 iteration combinations of the loops around the input", after);
  }
  CRR acc;
  acc.v = CR_NEUTRAL;
  for (uint64_t n = 0; n < combos; ++n) {
    CRState s = st;
    uint64_t q = n;
    for (auto &l : loops) { s.it.push_back({l.first, (int64_t)(q % (uint64_t)(l.second + 1))}); q /= (uint64_t)(l.second + 1); }
    CRR r = crVisit(run, s, 0);
    if (r.v == CR_FAIL) return r;
    if (r.v == CR_OK) acc.v = CR_OK;
  }
  if (acc.v != CR_OK) return crFail("no continuation from " + where(after) + " reaches the use", after);
  return acc;
}

Analyzer::CRResult Analyzer::crCheck(uint32_t lab, const std::vector<std::pair<int, const Instruction *>> &use) {
  auto key = std::make_pair(lab, use);
  auto c = crCache.find(key);
  if (c != crCache.end()) return c->second;
  CRResult res;
  crSteps = 0;
  crConds.clear();
  auto fail = [&](const CRR &r) { res.ok = false; res.why = r.why; res.at = r.at; return crCache[key] = res; };
  const LabelInfo &li = labels[lab];
  const auto &in = li.cchain;
  if (li.multiCtx) return fail(crFail("the input call runs in several calling contexts", li.src));
  if (in.empty() || use.empty()) return fail(crFail("no calling context", li.src));
  int i = (int)in.size() - 1, j = (int)use.size() - 1;
  if (in[i].first != use[j].first) return fail(crFail("input and use lie in different root activations", li.src));
  while (i > 0 && j > 0 && in[i - 1].first == use[j - 1].first) { --i; --j; }
  // from the input up to the activation that contains (calls toward) both input and use
  for (int k = 0; k <= i; ++k) {
    CRRun run;
    run.ctx = in[k].first;
    run.known = ctxRan.count(run.ctx) != 0;
    run.F = in[k].second->getFunction();
    run.target = k == i ? use[j].second : nullptr;
    run.input = k == 0 ? in[0].second : nullptr;
    if (k == i && run.F != use[j].second->getFunction()) return fail(crFail("input and use calling contexts do not meet", li.src));
    CRR r = crFrom(run, in[k].second);
    if (r.v != CR_OK) return fail(r);
  }
  // down the calling context of the use: each call site calls exactly the next function, whose entry reaches the use
  for (int m = j - 1; m >= 0; --m) {
    auto *site = dyn_cast<CallBase>(use[m + 1].second);
    const Function *G = use[m].second->getFunction();
    if (!site) return fail(crFail("calling context of the use is not a call", use[m + 1].second));
    if (!dyn_cast<Function>(site->getCalledOperand()->stripPointerCasts())) {
      auto rec = callSeen.find({use[m + 1].first, site});
      if (rec == callSeen.end() || rec->second.unknown || rec->second.targets.size() != 1 || rec->second.targets[0] != G)
        return fail(crFail("the indirect call at " + where(site) + " may call another function than " + G->getName().str(), site));
    }
    CRRun run;
    run.ctx = use[m].first;
    run.known = ctxRan.count(run.ctx) != 0;
    run.F = G;
    run.fi = info(G);
    loopFacts(run.fi);
    run.target = use[m].second;
    CRState st;
    st.B = &G->getEntryBlock();
    CRR r = crVisit(run, st, 0);
    if (r.v == CR_NEUTRAL) r = crFail("no path of " + G->getName().str() + " reaches the use", use[m].second);
    if (r.v != CR_OK) return fail(r);
  }
  res.ok = true;
  res.conds = crConds;
  return crCache[key] = res;
}

// A must candidate keeps its tier only for input labels whose certain reachability holds (see crCheck).
void Analyzer::crApply(Finding &f) {
  std::vector<uint32_t> ok;
  CRResult firstBad;
  std::set<std::string> conds;
  bool bad = false;
  for (uint32_t l : f.crLabs) {
    CRResult r = crCheck(l, f.useChain);
    if (r.ok) { ok.push_back(l); conds.insert(r.conds.begin(), r.conds.end()); }
    else if (!bad) { bad = true; firstBad = r; }
  }
  if (ok.empty()) {
    f.must = false;
    f.detail["not_established"] = whyList(W_NOCR);
    json::Object cr{{"established", false}, {"reason", firstBad.why}};
    std::string fl; unsigned ln;
    if (firstBad.at && loc(*firstBad.at, fl, ln)) cr["at"] = json::Array{fl, (int64_t)ln};
    f.detail["certain_reachability"] = std::move(cr);
    return;
  }
  json::Array cj;
  for (const std::string &c : conds) cj.push_back(c);
  f.detail["certain_reachability"] = json::Object{{"established", true}, {"conditions", std::move(cj)}};
  if (ok.size() == f.crLabs.size()) return;
  // only some of the inputs: the sources (and the _env suffix of the kind) are those inputs
  json::Array srcs, at;
  bool allEnv = true;
  for (uint32_t l : ok) {
    const LabelInfo &li = labels[l];
    json::Object so{{"api", li.api}, {"class", li.cls}, {"file", li.file}, {"line", (int64_t)li.line}};
    if (!li.var.empty()) so["variable"] = li.var;
    srcs.push_back(std::move(so));
    at.push_back(json::Array{li.file, (int64_t)li.line});
    allEnv &= li.cls == "environment";
  }
  f.detail["sources"] = std::move(srcs);
  f.detail["source"] = std::move(at);
  std::string k = f.kind;
  bool wm = k.size() > 14 && k.compare(k.size() - 14, 14, "_widthmismatch") == 0;
  if (wm) k.resize(k.size() - 14);
  if (k.size() > 4 && k.compare(k.size() - 4, 4, "_env") == 0) k.resize(k.size() - 4);
  f.kind = k + (allEnv ? "_env" : "") + (wm ? "_widthmismatch" : "");
}

// ------------------------------------------------------------------ findings

json::Array Analyzer::whyList(uint32_t why) {
  static const std::pair<uint32_t, const char *> names[] = {
    {W_WEAKDST, "input or copy written through a pointer with several possible targets"},
    {W_ESCAPE, "buffer was reachable by an unanalysed function between input and use"},
    {W_GUARDCOPY, "copied under a condition that depends on the input bytes"},
    {W_OVERWRITE, "buffer possibly overwritten or modified after the input"},
    {W_ALIAS, "a write through an untracked pointer may have changed the buffer"},
    {W_SUMMARY, "object stands for several run-time objects (caller memory or heap summary)"},
    {W_FMT, "copied by a formatter whose format is not a known constant"},
    {W_VA, "copied through a va_list"},
    {W_FOUNDCHAR, "truncated at, or starting from, a position chosen by a search in the input"},
    {W_MULTI, "operand has several possible targets or may be untracked"},
    {W_GUARD, "use is control dependent on a condition derived from the input bytes"},
    {W_BUDGET, "analysis budget exhausted before the fixpoint"},
    {W_NOTSHELL, "argument of a program that is not a known command interpreter invocation"},
    {W_ENVNAME, "environment variable is not a known search-path variable"},
    {W_CONVENTION, "standard environment variable (HOME, TMPDIR, SHELL, EDITOR, ...) used for its defined purpose, or a variable re-exported with its own previous value"},
    {W_CORRELATED, "input and use are guarded by contradictory outcomes of tests of the same value"},
    {W_CHECKED, "a branch on a path between input and use tested the input's bytes"},
    {W_TRANSFORM, "bytes computed from the input by arithmetic, not copied"},
    {W_FILTERED, "read through a scanset that only admits characters chosen by the program"},
    {W_SELECTED, "the copied string was chosen by a search in, or under a condition on, the input"},
    {W_ARGPOS, "argument after the command string of a POSIX shell (a positional parameter, not parsed as a command)"},
    {W_POS, "the position of the input relative to the start of the operand (or of a copied string) is not known"},
    {W_CUT, "a terminator in the text before the input ends the string the API reads, or that text is not known"},
    {W_COUNT, "the size, count or precision given to the input API, copy or formatter may leave no room for input on some path"},
    {W_FLAGMEM, "a flag kept in memory that is set where the input is read has, on every path from the input, a value for which the use does not run"},
    {W_LOOPSTATE, "input and use lie in one loop, every path from the input to the use goes around the loop, and the use depends on a test of state carried by the loop"},
    {W_SOMEPATH, "on some path from the input to the use the input bytes are overwritten, doubtful or elsewhere than the operand points (not established on every continuation)"},
    {W_NOCR, "certain reachability not established: some continuation of the input event does not reach the use (see detail.certain_reachability)"},
    {W_STALEPTR, "the operand pointer is the initializer of a global that a call the analysis does not follow may have changed"},
  };
  json::Array a;
  for (auto &p : names) if (why & p.first) a.push_back(p.second);
  return a;
}

Analyzer::Verdict Analyzer::taintOf(Frame &fr, State &S, const AV &p, unsigned w, int conv, const std::string &convVar) {
  Verdict v;
  if (!p.isPtr()) return v;
  bool single = p.pts.size() == 1 && !p.unk;
  uint32_t doubt = 0;
  bool first = true;
  std::map<std::string, Cons> here;
  bool haveHere = false;
  for (const PT &t : p.pts) {
    const ObjState &os = get(S, t.obj);
    for (const TL &l : os.taint) {
      // The operand string starts at t: input that ends at or before it (another field of the object, an
      // earlier part of the buffer) is not part of it, and the string must be known to reach the input.
      bool skipLabel = false;
      uint32_t position = reach(os, t.obj, t, w, l, skipLabel);
      if (skipLabel) continue;
      // an operand at an offset computed from the input itself (b + strlen(b), a scanning loop) may be its end
      if (t.off == UNK && marksHas(p.marks, l.id)) position |= W_POS;
      uint32_t why = l.why;
      if (!single) why |= W_MULTI;
      if (summaryObj(t.obj)) why |= W_SUMMARY;
      why |= position;
      if (marksHas(fr.guard, l.id)) why |= W_GUARD;
      if (marksHas(S.checked, l.id)) why |= W_CHECKED;
      if (p.foundBad) why |= W_FOUNDCHAR;  // the operand starts at a position chosen by a search in the input
      const LabelInfo &li = labels[l.id];
      bool env = li.cls == "environment";
      // the value of one environment variable is the same at every call that reads it: a test of it counts
      // for the value obtained by another call
      if (env && !li.var.empty() && !(why & W_CHECKED))
        for (uint32_t c : S.checked) if (labels[c].cls == "environment" && labels[c].var == li.var) { why |= W_CHECKED; v.labs.push_back({c, W_CHECKED}); break; }
      if (!li.pc.empty()) {
        if (!haveHere) { here = pathCond(fr, fr.curBB); haveHere = true; }
        for (auto &kv : li.pc) { auto h = here.find(kv.first); if (h != here.end() && Cons::meet(kv.second, h->second).empty()) why |= W_CORRELATED; }
        if (!(why & W_CORRELATED) && correlatedByPreds(fr, fr.curBB, l.id)) why |= W_CORRELATED;
      }
      if (!(why & W_CORRELATED) && recI && infeasibleFlow(l.id, fr, recI)) why |= W_CORRELATED;
      { auto e = S.since.find(l.id); if (e != S.since.end() && e->second.dead()) why |= W_FLAGMEM; }
      if (!(why & (W_CORRELATED | W_FLAGMEM)) && recI && loopSeparated(l.id, fr, recI)) why |= W_LOOPSTATE;
      if (env && conv == 1 && directoryVariable(li.var)) why |= W_CONVENTION;
      if (env && conv == 2 && programVariable(li.var) && l.prefix != -2 && t.off != UNK && l.from <= t.off) why |= W_CONVENTION;
      // the previous value of the variable being set (PATH=/opt/bin:$PATH), or a directory variable
      // (PATH=$HOME/bin:...), introduces no element that the environment did not already choose
      if (env && conv == 3 && !li.var.empty() && (li.var == convVar || (windows && lowerAscii(li.var) == lowerAscii(convVar)) || directoryVariable(li.var))) why |= W_CONVENTION;
      v.any = true;
      if (why == 0) {
        if (!v.must) { v.sources = json::Array(); v.allEnv = true; first = true; }
        v.must = true;
        if (std::find(v.mustLabs.begin(), v.mustLabs.end(), l.id) == v.mustLabs.end()) v.mustLabs.push_back(l.id);
      } else if (v.must) continue;
      else { doubt |= why; v.labs.push_back({l.id, why}); }
      v.allEnv &= env;
      {
        json::Object so{{"api", li.api}, {"class", li.cls}, {"file", li.file}, {"line", (int64_t)li.line}};
        if (!li.var.empty()) so["variable"] = li.var;
        v.sources.push_back(std::move(so));
      }
      if (first) {
        first = false;
        v.from = l.from;
        if (l.prefix >= 0 && t.off != UNK && t.off <= (int64_t)prefixes[l.prefix].size()) {
          v.prefixKnown = true;
          v.rawPrefix = prefixes[l.prefix].substr(t.off);
          v.prefix = narrow(v.rawPrefix, std::max(w, objs[t.obj].ew ? objs[t.obj].ew : w));
        }
      }
    }
  }
  if (!v.must) v.why = doubt;
  return v;
}

void Analyzer::report(Frame &fr, const CallBase &CB, const std::string &kind, bool must, json::Object detail, const AV *operand, bool san) {
  Finding f;
  if (!loc(CB, f.file, f.line)) return;
  json::Array chain, context;
  for (Frame *p = &fr; p && p->site; p = p->parent) {
    std::string cf; unsigned cl;
    if (loc(*p->site, cf, cl)) {
      chain.push_back(json::Object{{"file", cf}, {"line", (int64_t)cl}, {"callee", p->fi->F->getName().str()}});
      context.push_back(json::Array{cf, (int64_t)cl});
    }
  }
  // positions for the report's trace: the input calls, then the calling context (outermost first)
  if (const json::Array *src = detail.getArray("sources")) {
    json::Array at;
    for (const json::Value &x : *src)
      if (const json::Object *o = x.getAsObject()) {
        auto fl = o->getString("file"); auto ln = o->getInteger("line");
        if (fl && ln) at.push_back(json::Array{fl->str(), *ln});
      }
    if (!at.empty()) detail["source"] = std::move(at);
  }
  if (!context.empty()) { std::reverse(context.begin(), context.end()); detail["context"] = std::move(context); }
  detail["function"] = fr.fi->F->getName().str();
  // A sink inside an inline function of an #included header that only forwards its own argument
  // (a library wrapper such as an inline vwprintf) is reported at the call in the translation unit.
  if (operand && !primaryFiles.empty() && !primaryFiles.count(f.file)) {
    for (Frame *p = &fr; p && p->site; p = p->parent) {
      bool forwarded = false;
      for (const AV &a : p->args) forwarded |= a == *operand;
      if (!forwarded) break;
      std::string cf; unsigned cl;
      if (!loc(*p->site, cf, cl)) break;
      if (primaryFiles.count(cf)) {
        detail["library_wrapper"] = json::Object{{"file", f.file}, {"line", (int64_t)f.line}, {"function", fr.fi->F->getName().str()}};
        detail["function"] = p->parent ? p->parent->fi->F->getName().str() : std::string();
        f.file = cf;
        f.line = cl;
        break;
      }
    }
  }
  detail["called_from"] = std::move(chain);
  f.kind = kind;
  f.must = must && !san;
  f.san = san;
  f.detail = std::move(detail);
  if (f.must && !crPending.empty()) {
    f.crLabs = crPending;
    f.useChain.push_back({fr.ctx, &CB});
    for (Frame *p = &fr; p && p->site && p->parent; p = p->parent) f.useChain.push_back({p->parent->ctx, p->site});
  }
  cur[{fr.ctx, &CB}].push_back(std::move(f));
}

void Analyzer::reportTaint(Frame &fr, const CallBase &CB, const char *base, Verdict &v, const std::string &api, int operand, uint32_t extraWhy, json::Object extra, const AV *opv) {
  if (!v.any) return;
  // the operand pointer itself may have been replaced by a call the analysis does not follow
  if (v.must && opv && callState && operand >= 0 && operand < (int)CB.arg_size() && stalePtr(fr, *callState, CB.getArgOperand(operand), 0)) extraWhy |= W_STALEPTR;
  uint32_t why = (v.must ? 0 : v.why) | extraWhy;
  bool must = v.must && extraWhy == 0;
  std::string kind = base;
  if (v.allEnv) kind += "_env";
  json::Object d = std::move(extra);
  if (d.get("element_width_mismatch")) kind += "_widthmismatch";
  // constant text read at the wrong character width decides "not a shell" / "not the -c argument": no sanitizer
  uint32_t sanBits = why & SAN_BITS & (d.get("element_width_mismatch") ? ~(uint32_t)(W_NOTSHELL | W_ARGPOS) : ~0u);
  if (!must && sanBits) reportSanitized(fr, CB, kind, v, sanBits, why & ~sanBits & ~W_STICKY, api, operand, opv);
  d["api"] = api;
  d["operand"] = operand;
  d["sources"] = std::move(v.sources);
  if (v.prefixKnown) d["constant_prefix"] = v.prefix;
  if (!must) d["not_established"] = whyList(why);
  if (must) crPending = v.mustLabs;
  report(fr, CB, kind, must, std::move(d), opv);
  crPending.clear();
}

std::string Analyzer::sanText(uint32_t bits) {
  static const std::pair<uint32_t, const char *> names[] = {
    {W_CHECKED, "the input's bytes are tested by a branch between input and use (validation / allow-list)"},
    {W_GUARD, "the use runs only under a condition on the input"},
    {W_GUARDCOPY, "the string is copied only under a condition on the input"},
    {W_SELECTED, "the string used is chosen by a test of the input (validated value or a replacement default)"},
    {W_OVERWRITE, "the buffer is modified after the input (replacement or neutralising write)"},
    {W_FOUNDCHAR, "the string is cut at, or starts from, a character found by a search in the input"},
    {W_TRANSFORM, "the bytes are computed from the input (mapped), not copied"},
    {W_FILTERED, "the input is read through a scanset that admits only characters chosen by the program"},
    {W_ARGPOS, "the input is a positional parameter after the script of `sh -c` and is not parsed as shell code"},
    {W_NOTSHELL, "the input is an argument vector element of a program that is not a command interpreter (no shell parsing)"},
  };
  std::string out;
  for (auto &p : names) if (bits & p.first) { if (!out.empty()) out += "; "; out += p.second; }
  return out;
}

void Analyzer::reportSanitized(Frame &fr, const CallBase &CB, const std::string &kind, const Verdict &v, uint32_t sanBits, uint32_t otherBits,
                               const std::string &api, int operand, const AV *opv) {
  json::Object sd;
  sd["would_be"] = kind;
  sd["api"] = api;
  sd["operand"] = operand;
  sd["sources"] = json::Array(v.sources);
  sd["sanitizer"] = sanText(sanBits);
  json::Array at;
  std::set<std::tuple<std::string, unsigned, unsigned>> seen;
  auto add = [&](const std::string &f, unsigned l, unsigned c) {
    if (seen.insert(std::make_tuple(f, l, c)).second && at.size() < 8) at.push_back(json::Array{f, (int64_t)l, (int64_t)c});
  };
  uint32_t placed = 0;
  for (auto &lw : v.labs) {
    // W_GUARD: the branches the use is control dependent on (and that every path to it evaluates) whose
    // condition depends on the input, in the use's function and in the calling frames
    if (lw.second & sanBits & W_GUARD) {
      const BasicBlock *blk = CB.getParent();
      for (Frame *p = &fr; p; p = p->parent) {
        auto cd = p->fi->cdDom.find(blk);
        if (cd != p->fi->cdDom.end())
          for (const BasicBlock *X : cd->second) {
            auto c = p->condDM.find(X);
            if (c == p->condDM.end() || !marksHas(c->second, lw.first)) continue;
            std::string f; unsigned l;
            const Instruction *T = X->getTerminator();
            if (loc(*T, f, l)) { add(f, l, T->getDebugLoc() ? T->getDebugLoc().getCol() : 0); placed |= W_GUARD; }
          }
        if (!p->site) break;
        blk = p->site->getParent();
      }
    }
    auto it = sanPos.find(lw.first);
    if (it == sanPos.end()) continue;
    for (const SanNote &n : it->second) if (n.bit & lw.second & sanBits & ~(uint32_t)W_GUARD) { add(n.file, n.line, n.col); placed |= n.bit; }
  }
  // doubts that belong to the use itself (argument position, a search result as operand) or whose step was not
  // recorded: the use is named
  if (sanBits & ~placed) {
    std::string f; unsigned l;
    if (loc(CB, f, l)) add(f, l, CB.getDebugLoc() ? CB.getDebugLoc().getCol() : 0);
  }
  sd["sanitizer_at"] = std::move(at);
  if (otherBits) sd["also_not_established"] = whyList(otherBits);
  report(fr, CB, kind, false, std::move(sd), opv, true);
}

// ------------------------------------------------------------------ calls

AV Analyzer::newHeap(Frame &fr, State &S, const CallBase &CB, const AV &size, bool mayNull, bool zeroed) {
  int R = objFor(O_HEAP, &CB, fr.ctx);
  if (S.m.count(R)) {
    int Sum = objFor(O_HEAPSUM, &CB, fr.ctx);
    std::shared_ptr<ObjState> old = S.m[R];
    if (S.m.count(Sum)) { ObjState &s = mut(S, Sum); objJoin(s, *old, true); }
    else { S.m[Sum] = std::make_shared<ObjState>(*old); viewsDirty(S, Sum); }
    for (TL &l : mut(S, Sum).taint) l.why |= W_SUMMARY;
    renameObj(S, R, Sum);
  }
  objs[R].size = size.isInt() && size.iv > 0 ? (uint64_t)size.iv : 0;
  auto fresh = std::make_shared<ObjState>();
  if (zeroed && size.isInt()) for (int64_t i = 0; i < size.iv && i < (int64_t)KB_CAP; ++i) fresh->kbSet(i, 0);
  S.m[R] = fresh;
  viewsDirty(S, R);
  AV r = AV::ptr(R, 0);
  r.mayNull = mayNull;
  return r;
}

// A scanf scanset that accepts every character except white space (like %s) passes the input on
// unfiltered; any other set (a positive set, or a negated set that excludes other characters) is a
// filter chosen by the program.
static bool scansetUnfiltered(const std::string &set) {
  if (set.size() < 2 || set[0] != '^') return false;
  for (size_t i = 1; i < set.size(); ++i) if (!strchr(" \t\n\r\v\f", set[i]) || set[i] == '\0') return false;
  return true;
}

// Whether a size / count operand that is not a known constant may be one of the constants below `least`: it is
// chosen by a phi or select among values of which one is such a constant (count = flag ? n : 0).
static bool mayBeSmall(const Value *V, int64_t least, unsigned depth = 0) {
  if (!V || depth > 6) return false;
  while (auto *C = dyn_cast<CastInst>(V)) V = C->getOperand(0);
  if (auto *K = dyn_cast<ConstantInt>(V)) return K->getBitWidth() <= 64 && K->getSExtValue() < least;
  if (auto *P = dyn_cast<PHINode>(V)) { for (const Value *x : P->incoming_values()) if (x != P && mayBeSmall(x, least, depth + 1)) return true; return false; }
  if (auto *Sl = dyn_cast<SelectInst>(V)) return mayBeSmall(Sl->getTrueValue(), least, depth + 1) || mayBeSmall(Sl->getFalseValue(), least, depth + 1);
  return false;
}

static bool parseFormat(const std::string &f, std::vector<std::pair<char, size_t>> &convs, std::vector<std::string> *sets = nullptr, bool scan = false, std::vector<int64_t> *widths = nullptr) {
  // convs: conversion character per consumed argument ('*' for a width/precision argument) and its position;
  // sets: for a scanf format, the scanset text of each '[' conversion (empty for other conversions)
  for (size_t i = 0; i < f.size(); ++i) {
    if (f[i] != '%') continue;
    size_t start = i++;
    if (i >= f.size()) return false;
    if (f[i] == '%') continue;
    size_t j = i;
    while (j < f.size() && isdigit((unsigned char)f[j])) ++j;
    if (j < f.size() && f[j] == '$') return false;  // positional arguments
    bool suppressed = false;
    int64_t scanWidth = 0;  // scanf: maximum field width (0: none)
    if (scan) {
      // scanf: '*' suppresses the assignment (no argument is consumed), then an optional maximum width
      if (i < f.size() && f[i] == '*') { suppressed = true; ++i; }
      while (i < f.size() && (isdigit((unsigned char)f[i]) || f[i] == '\'')) { if (isdigit((unsigned char)f[i]) && scanWidth < 100000) scanWidth = scanWidth * 10 + (f[i] - '0'); ++i; }
      if (i < f.size() && f[i] == 'm') return false;  // allocating conversion: not modelled
    } else {
    while (i < f.size() && strchr("-+ #0'", f[i])) ++i;
    if (i < f.size() && f[i] == '*') { convs.push_back({'*', start}); if (sets) sets->push_back(""); if (widths) widths->push_back(0); ++i; } else while (i < f.size() && isdigit((unsigned char)f[i])) ++i;
    }
    bool zeroPrecision = false, starPrecision = false;
    if (!scan && i < f.size() && f[i] == '.') {
      ++i;
      if (i < f.size() && f[i] == '*') { convs.push_back({'*', start}); if (sets) sets->push_back(""); if (widths) widths->push_back(0); ++i; starPrecision = true; }
      else { size_t p0 = i; while (i < f.size() && isdigit((unsigned char)f[i])) ++i; zeroPrecision = f.find_first_not_of('0', p0) >= i; }
    }
    while (i < f.size() && strchr("hlLjztqwI", f[i])) { if (f[i] == 'I') { ++i; while (i < f.size() && isdigit((unsigned char)f[i])) ++i; } else ++i; }
    if (i >= f.size()) return false;
    char c = f[i];
    std::string set;
    if (c == '[') {
      // "[]...]" and "[^]...]" contain a literal ']'
      size_t j2 = i + 1;
      if (j2 < f.size() && f[j2] == '^') ++j2;
      if (j2 < f.size() && f[j2] == ']') ++j2;
      while (j2 < f.size() && f[j2] != ']') ++j2;
      if (j2 >= f.size()) return false;
      set = f.substr(i + 1, j2 - i - 1);
      i = j2;
    }
    if (!scan && c == 'm') continue;
    if (suppressed) continue;
    convs.push_back({c, start});
    if (sets) sets->push_back(zeroPrecision ? ".0" : starPrecision ? ".*" : set);  // printf: ".0" a precision of zero (no character is written), ".*" one taken from an argument
    if (widths) widths->push_back(scanWidth);
  }
  return true;
}

AV Analyzer::fmtCall(Frame &fr, State &S, const CallBase &CB, const FmtApi &api, const std::string &name, ArrayRef<AV> args) {
  int fi = api.fmt, di = api.dst;
  unsigned nargs = args.size();
  if ((name == "swprintf" || name == "vswprintf") && nargs > 1 && !CB.getArgOperand(1)->getType()->isIntegerTy()) fi = 1;
  if (fi >= (int)nargs) return AV::top();
  unsigned w = charWidth(CB, fi, api.wide);
  const AV &f = args[fi];
  {
    Verdict v = taintOf(fr, S, f, w);
    json::Object d;
    if (f.isPtr() && f.pts.size() == 1) {
      unsigned ow = objs[f.pts[0].obj].ew;
      if (ow && ow != w) {
        d["element_width_mismatch"] = json::Object{{"buffer", (int64_t)ow}, {"api", (int64_t)w}};
        if (v.prefixKnown) { bool cut = false; d["api_view"] = apiPrefix(v, w, cut); d["input_in_api_string"] = !cut; }
      }
    }
    reportTaint(fr, CB, "tainted_format", v, name, fi, 0, std::move(d), &f);
  }
  std::string raw;
  bool fk = readCStr(S, f, w, raw);
  std::string fmt = narrow(raw, w);
  std::vector<std::pair<char, size_t>> convs;
  std::vector<std::string> sets;
  std::vector<int64_t> widths;
  if (fk && !parseFormat(fmt, convs, &sets, api.scan, &widths)) fk = false;
  if (!api.scan && fk && !taintOf(fr, S, f, w).any) {
    // Input handed to a constant format as the argument of a string conversion is printed, not interpreted
    // as a format: a sanitized record of the tainted_format check it passes.
    auto record = [&](const AV &a, int argNo, const std::string &conv) {
      if (!a.isPtr()) return;
      unsigned aw = a.pts.size() == 1 && objs[a.pts[0].obj].ew ? objs[a.pts[0].obj].ew : w;
      Verdict dv = taintOf(fr, S, a, aw);
      if (!dv.any) return;
      std::string kind = dv.allEnv ? "tainted_format_env" : "tainted_format";
      json::Object sd;
      sd["would_be"] = kind;
      sd["api"] = name;
      sd["operand"] = fi;
      sd["data_argument"] = argNo;
      sd["format"] = fmt.size() > 60 ? fmt.substr(0, 60) + "..." : fmt;
      sd["sources"] = json::Array(dv.sources);
      sd["sanitizer"] = "the input is the data argument of " + conv + " in the constant format string and is " + std::string(di >= 0 ? "copied" : "printed") + ", not interpreted as a format";
      std::string cf; unsigned cl;
      json::Array at;
      if (loc(CB, cf, cl)) at.push_back(json::Array{cf, (int64_t)cl, (int64_t)(CB.getDebugLoc() ? CB.getDebugLoc().getCol() : 0)});
      sd["sanitizer_at"] = std::move(at);
      if (!dv.must) sd["also_not_established"] = whyList(dv.why);
      report(fr, CB, kind, false, std::move(sd), &f, true);
    };
    for (unsigned k = 0; k < convs.size(); ++k) {
      if (convs[k].first != 's' && convs[k].first != 'S') continue;
      std::string conv = "conversion " + std::to_string(k + 1) + " (%" + std::string(1, convs[k].first) + ")";
      if (!api.va) { unsigned ai = fi + 1 + k; if (ai < nargs) record(args[ai], (int)ai, conv); }
      else if (fr.fi->F->isVarArg()) for (const AV &va : fr.varargs) record(va, -1, conv);
    }
  }
  if (api.scan) {
    bool fromString = name.find("sscanf") != std::string::npos || name.find("swscanf") != std::string::npos;
    std::string cls = "file";
    if (!fromString && fi == 0) cls = "console";
    for (unsigned i = fi + 1; i < nargs && !api.va; ++i) {
      const AV &dest = args[i];
      if (!dest.isPtr()) continue;
      unsigned k = i - fi - 1;
      bool str = !fk || (k < convs.size() && (convs[k].first == 's' || convs[k].first == '[' || convs[k].first == 'S'));
      // a scanset other than "everything but white space" lets only characters chosen by the program through
      uint32_t how = fk ? 0 : W_FMT;
      if (fk && k < convs.size() && convs[k].first == '[' && !scansetUnfiltered(sets[k])) how |= W_FILTERED | W_STICKY;
      // a field width bounds what the conversion stores (width characters and a terminator); without one there is no bound
      int64_t room = !fk || k >= convs.size() ? UNK : widths[k] > 0 ? (widths[k] + 1) * (int64_t)w : 0;
      if (fromString) {
        if (str && args[0].isPtr()) {
          for (const PT &sp : args[0].pts) { TSet st = copiedLabels(S, args[0], sp, objs[sp.obj].ew ? objs[sp.obj].ew : 1, nullptr); PT dt; bool ex = exactStrong(dest, dt);
            bool definite = dest.pts.size() == 1 && !dest.unk && strongObj(dest.pts[0].obj); (void)ex;
            for (const PT &dp : dest.pts) if (!readOnlyObj(dp.obj)) { ObjState &D = mut(S, dp.obj); D.kb.clear(); D.vague = true; addLabels(fr, D, dp.obj, definite, dp.off, nullptr, PT{sp.obj, UNK}, st, how, &args[0], room == UNK ? -1 : room > 0 && dp.off != UNK ? dp.off + room : 0, 1); } }
        } else forgetFrom(S, dest);
      } else if (str) taintWrite(fr, S, dest, labelFor(fr, CB, name, cls), how, room);
      else forgetFrom(S, dest);
      if (fromString) {
        // converted values and the conversion count describe the scanned string
        Marks m = objMarks(S, args[0]), dm = objDM(S, args[0]);
        if ((!m.empty() || !dm.empty()) && dest.isPtr()) for (const PT &dp : dest.pts) if (!readOnlyObj(dp.obj)) { ObjState &o = mut(S, dp.obj); marksJoin(o.marks, m); marksJoin(o.dm, dm); }
      }
    }
    if (!fromString && !api.va) {
      // certain reachability: the input event of the call's label is the first string conversion that assigns
      for (unsigned i = fi + 1; i < nargs; ++i) {
        unsigned k = i - fi - 1;
        bool str = !fk || (k < convs.size() && (convs[k].first == 's' || convs[k].first == '[' || convs[k].first == 'S'));
        if (str && args[i].isPtr()) { recordScanSucc(fr, CB, (int64_t)k + 1, fk ? (int64_t)convs.size() : -1); break; }
      }
    }
    AV r = AV::top();
    if (fromString) derive(S, r, args[0]);
    return r;
  }
  AV result = AV::top();
  for (unsigned ai = fi; ai < nargs; ++ai) if (CB.getArgOperand(ai)->getType()->isPointerTy()) derive(S, result, args[ai]);
  if (di >= 0 && di < (int)nargs) {
    const AV &d = args[di];
    if (!d.isPtr()) { if (!d.isNull()) aliasWrite(S, 1, false); return result; }
    if (api.n >= 0 && api.n < (int)nargs && args[api.n].isInt() && args[api.n].iv <= 1) {
      // a size of 0 writes nothing, a size of 1 only the terminator
      if (args[api.n].iv == 1) memStore(fr, S, d, w, AV::integer(0), true, false);
      return result;
    }
    ctlWrite(fr, S, d, nullptr);
    // gather string sources
    struct Src { PT pt; TSet taint; bool first; uint32_t extra; const AV *val; };
    std::vector<Src> srcs;
    std::string lit;  // literal text before the first conversion
    bool literalOnly = false;
    bool plainFirst = false;  // the first conversion is a plain %s (no width that would pad before the string)
    if (fk && !api.va) {
      size_t firstPos = convs.empty() ? fmt.size() : convs[0].second;
      for (size_t i = 0; i < firstPos; ++i) { lit.push_back(fmt[i]); if (fmt[i] == '%') ++i; }
      literalOnly = convs.empty();
      if (!convs.empty()) { size_t q = convs[0].second + 1; while (q < fmt.size() && strchr("hlw", fmt[q])) ++q; plainFirst = q < fmt.size() && (fmt[q] == 's' || fmt[q] == 'S'); }
      // a size that is not a known constant but may leave no room for input after the literal text
      uint32_t sizeDoubt = 0;
      if (api.n >= 0 && api.n < (int)nargs && !args[api.n].isInt() && mayBeSmall(CB.getArgOperand(api.n), (int64_t)lit.size() + 2)) sizeDoubt = W_COUNT;
      for (unsigned k = 0; k < convs.size(); ++k) {
        if (convs[k].first != 's' && convs[k].first != 'S') continue;
        if (sets[k] == ".0") continue;  // %.0s writes nothing
        uint32_t extra = sizeDoubt;
        if (sets[k] == ".*" && k > 0 && fi + k < nargs) {
          // precision taken from the preceding argument: zero writes nothing
          const AV &pa = args[fi + k];
          if (pa.isInt() && pa.iv == 0) continue;
          if (!pa.isInt() && mayBeSmall(CB.getArgOperand(fi + k), 1)) extra |= W_COUNT;
        }
        // a %c conversion before the string may write a NUL that ends the result before the input
        for (unsigned j = 0; j < k; ++j)
          if (convs[j].first == 'c' || convs[j].first == 'C') {
            unsigned cj = fi + 1 + j;
            if (cj >= nargs || !args[cj].isInt() || args[cj].iv == 0) extra |= W_CUT;
          }
        // the size leaves no room after the literal text that precedes the first conversion
        if (k == 0 && api.n >= 0 && api.n < (int)nargs && args[api.n].isInt() && (int64_t)lit.size() >= args[api.n].iv - 1) continue;
        unsigned ai = fi + 1 + k;
        if (ai >= nargs || !args[ai].isPtr()) continue;
        for (const PT &sp : args[ai].pts) srcs.push_back({sp, copiedLabels(S, args[ai], sp, objs[sp.obj].ew ? objs[sp.obj].ew : 1, nullptr), k == 0, extra, &args[ai]});
      }
    } else {
      uint32_t extra = api.va ? W_VA : W_FMT;
      for (unsigned ai = fi; ai < nargs; ++ai) {
        if (!args[ai].isPtr()) continue;
        for (const PT &sp : args[ai].pts) srcs.push_back({PT{sp.obj, UNK}, get(S, sp.obj).taint, false, extra, &args[ai]});
      }
      if (api.va && fr.fi->F->isVarArg()) for (const AV &va : fr.varargs) if (va.isPtr()) for (const PT &sp : va.pts) srcs.push_back({PT{sp.obj, UNK}, get(S, sp.obj).taint, false, (uint32_t)W_VA, &va});
    }
    PT dt;
    bool exactD = exactStrong(d, dt);
    bool alias = d.unk;
    for (const PT &dp : d.pts) {
      if (readOnlyObj(dp.obj)) continue;
      if (objs[dp.obj].kind == O_PARAM) alias = true;
      ObjState &D = mut(S, dp.obj);
      bool ex = exactD;
      std::string dpfx;
      bool dk = ex && kbBytes(D, 0, dp.off, dpfx);
      if (ex) overwriteLabels(D, dp.off, UNK, true);
      else for (TL &l : D.taint) l.why |= W_OVERWRITE | W_STICKY;
      if (ex) { D.kbForget(dp.off, UNK); D.eraseCells(dp.off, UNK); } else D.kb.clear();
      if (ex && literalOnly && w == 1) { for (size_t i = 0; i < lit.size(); ++i) D.kbSet(dp.off + i, (uint8_t)lit[i]); D.kbSet(dp.off + lit.size(), 0); }
      else D.vague = true;
      // literal prefix in destination units
      std::string litRaw;
      for (char c : lit) { litRaw.push_back(c); for (unsigned i = 1; i < w; ++i) litRaw.push_back('\0'); }
      for (const Src &x : srcs) {
        std::string pf = dpfx + litRaw;
        bool pk = dk && x.first;
        // the label starts after the literal text
        size_t before = D.taint.size();
        (void)before;
        TSet shiftedT;
        for (TL l : x.taint) shiftedT.push_back(l);
        bool definite = d.pts.size() == 1 && !d.unk && strongObj(dp.obj);
        // the formatter writes at most `size` characters from dp.off on
        int64_t cap = !(api.n >= 0 && api.n < (int)nargs && CB.getArgOperand(api.n)->getType()->isIntegerTy()) ? 0 :
                      (ex && args[api.n].isInt() && args[api.n].iv > 0 && args[api.n].iv < (int64_t)1 << 40) ? dp.off + args[api.n].iv * (int64_t)w : -1;
        if (pk && plainFirst) addLabels(fr, D, dp.obj, definite, dp.off + (int64_t)litRaw.size(), &pf, x.pt, shiftedT, x.extra, x.val, cap);  // a copy to dp.off + |literal|
        else addLabels(fr, D, dp.obj, definite, ex ? dp.off : UNK, nullptr, PT{x.pt.obj, UNK}, shiftedT, x.extra, x.val, cap, 2);
      }
    }
    if (alias) aliasWrite(S, 1, false);
  } else if (name.find("asprintf") != std::string::npos && nargs > 0) {
    memStore(fr, S, args[0], PS, AV::top(), false, true);
  }
  return result;
}

void Analyzer::sinkCall(Frame &fr, State &S, const CallBase &CB, const SinkApi &api, const std::string &name, ArrayRef<AV> args) {
  unsigned nargs = args.size();
  // Constant operands are decoded at the API's character width: a buffer declared with wider
  // elements is read by the API up to the first zero byte.
  auto strArg = [&](int i, std::string &out) {
    if (i < 0 || i >= (int)nargs) return false;
    unsigned w = charWidth(CB, i, api.wide);
    std::string raw;
    if (!readCStr(S, args[i], w, raw)) return false;
    out = narrow(raw, w);
    return true;
  };
  auto verdict = [&](int i, int conv = 0, const std::string &var = std::string()) { return (i >= 0 && i < (int)nargs) ? taintOf(fr, S, args[i], charWidth(CB, i, api.wide), conv, var) : Verdict(); };
  auto opnd = [&](int i) -> const AV * { return (i >= 0 && i < (int)nargs) ? &args[i] : nullptr; };
  // Buffer elements and API characters of different widths: the finding gets its own kind suffix and says
  // what the API reads of the constant text before the input.
  auto widthOf = [&](const AV &a, unsigned aw, const Verdict &v, json::Object &d) {
    if (!a.isPtr() || a.pts.size() != 1) return;
    unsigned ow = objs[a.pts[0].obj].ew;
    if (!ow || ow == aw) return;
    d["element_width_mismatch"] = json::Object{{"buffer", (int64_t)ow}, {"api", (int64_t)aw}};
    if (v.prefixKnown) {
      bool cut = false;
      d["api_view"] = apiPrefix(v, aw, cut);
      d["input_in_api_string"] = !cut;
    }
  };
  auto widthNote = [&](int i, const Verdict &v, json::Object &d) {
    if (i >= 0 && i < (int)nargs) widthOf(args[i], charWidth(CB, i, api.wide), v, d);
  };
  static const char *base[] = {"tainted_command", "tainted_format", "tainted_path", "tainted_library", "tainted_ldap_filter", "tainted_search_path", "tainted_hostname"};
  const char *kb = base[api.kind];
  switch (api.flavour) {
  case 0: {
    if (api.op >= (int)nargs) return;
    Verdict v = verdict(api.op, api.kind == K_PATH ? 1 : api.kind == K_CMD ? 2 : 0);
    json::Object d;
    widthNote(api.op, v, d);
    if (api.kind == K_PATH && v.prefixKnown) d["traversal"] = v.prefix.empty() ? "absolute (input starts the path)" : "relative (input follows a constant prefix)";
    reportTaint(fr, CB, kb, v, name, api.op, 0, std::move(d), opnd(api.op));
    if (v.any || api.op < 0 || !(api.kind == K_LIB || api.kind == K_CMD)) return;
    bool all = false, changed = false;
    std::vector<std::string> strs = constStrings(S, args[api.op], charWidth(CB, api.op, api.wide), all, &changed);
    // ... or the operand pointer was loaded from such a global (a pointer global another unit may reassign)
    if (!strs.empty() && !changed) changed = stalePtr(fr, S, CB.getArgOperand(api.op), 0);
    bool reported = false;
    for (const std::string &s : strs) {
      if (reported) break;
      if (api.kind == K_LIB && name != "dlopen" && !s.empty() && s.find_first_of("\\/:") == std::string::npos && !knownDll(s) && !apiSetName(s)) {
        bool restricted = false, unknownFlags = false, dataOnly = false, altered = false;
        if (name.find("LoadLibraryEx") == 0 && nargs > 2) {
          // 0x1 DONT_RESOLVE_DLL_REFERENCES, 0x2/0x40 AS_DATAFILE(_EXCLUSIVE), 0x20 AS_IMAGE_RESOURCE: no code of the module runs;
          // 0x8 LOAD_WITH_ALTERED_SEARCH_PATH: the search for a relative name is not documented
          if (args[2].isInt()) { restricted = (args[2].iv & 0x1f00) != 0; dataOnly = (args[2].iv & 0x63) != 0; altered = (args[2].iv & 0x8) != 0; } else unknownFlags = true;
        }
        if (restricted) continue;
        // a name that holds on some paths only is a finding if nothing decides whether the call runs
        bool pathOk = all || unconditional(fr, fr.curBB);
        bool must = !unknownFlags && !dataOnly && !altered && !dllSearchChanged && pathOk && !changed;
        json::Object d2{{"api", name}, {"operand", api.op}, {"library", s}, {"on_every_path", all}};
        if (!must) d2["not_established"] = json::Array{changed ? "the name is the initializer of a global that a call the analysis does not follow may have changed" :
                                                       dllSearchChanged ? "module changes the DLL search directories" : unknownFlags ? "flags operand is not a constant" :
                                                       dataOnly ? "the module is loaded as a data file / image resource only (no code of it is run)" :
                                                       altered ? "LOAD_WITH_ALTERED_SEARCH_PATH with a relative name: the search order is not documented" :
                                                       "the name holds on some paths only and the call is conditional"};
        report(fr, CB, "relative_library", must, std::move(d2));
        reported = true;
      }
      if (api.kind == K_CMD) {
        size_t b = s.find_first_not_of(" \t");
        std::string word = b == std::string::npos ? "" : s.substr(b, s.find_first_of(" \t", b) - b);
        bool plain = !word.empty() && word.find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.+-") == std::string::npos;
        // cmd.exe ends a command name at any of . ( : / + , ; = as well ("echo." and "cd.." are built-ins)
        std::string head = windows ? word.substr(0, word.find_first_of(".(:/+,;=")) : word;
        if (plain && !head.empty() && !shellBuiltin(word, windows) && !shellBuiltin(head, windows)) {
          // The program word is found by a search. On Windows the command processor searches the current directory
          // before PATH, so a file planted there runs (as for a relative DLL name): must, unless the module changes its
          // environment or the call is conditional while the command holds on some paths only. On POSIX only the
          // inherited PATH is searched, and whether its invoker controls it is not established: potential.
          bool pathOk = all || unconditional(fr, fr.curBB);
          bool must = windows && pathOk && !envChanged && !changed;
          json::Object d3{{"api", name}, {"operand", api.op}, {"command", s}, {"program", word}, {"on_every_path", all}};
          if (!must) d3["not_established"] = json::Array{changed ? "the command is the initializer of a global that a call the analysis does not follow may have changed"
                                                         : !windows ? "only the inherited PATH is searched; whether it is controlled by an attacker is not established"
                                                         : envChanged ? "the module changes its environment or current directory (setenv / putenv / chdir / ...)"
                                                                      : "the command holds on some paths only and the call is conditional"};
          report(fr, CB, "relative_command", must, std::move(d3));
          reported = true;
        }
      }
    }
    return;
  }
  case 1: case 2: {
    if (api.op >= (int)nargs) return;
    Verdict pv = verdict(api.op, 2);
    { json::Object d; widthNote(api.op, pv, d); d["role"] = "program"; reportTaint(fr, CB, kb, pv, name, api.op, 0, std::move(d), opnd(api.op)); }
    std::string prog;
    bool progKnown = strArg(api.op, prog);
    bool shell = progKnown && shellProgram(prog);
    bool posix = shell && posixShellProgram(prog);
    // argument strings
    std::vector<std::pair<AV, int>> argv;
    bool argvExact = true;
    unsigned w = api.wide ? (windows ? 2 : 4) : 1;
    if (api.flavour == 1) {
      for (unsigned i = api.op + 1; i < nargs; ++i) { if (args[i].isNull()) break; argv.push_back({args[i], (int)i}); }
    } else if (api.op2 < (int)nargs) {
      PT at;
      if (exactPT(args[api.op2], at) && strongObj(at.obj)) {
        for (unsigned i = 0; i < 64; ++i) {
          AV e = readObj(S, at.obj, at.off + (int64_t)i * PS, PS, true);
          if (e.isNull()) break;
          if (!e.isPtr()) { argvExact = false; break; }
          argv.push_back({e, api.op2});
        }
      } else if (args[api.op2].isPtr()) {
        argvExact = false;
        for (const PT &t : args[api.op2].pts) { AV e = readObj(S, t.obj, UNK, PS, true); if (e.isPtr()) argv.push_back({e, api.op2}); }
      }
    }
    // Which argument is parsed as a command line. A POSIX shell: the first operand after its leading options,
    // provided one option cluster holds 'c' ("sh -e -c CMD", "sh -ec CMD", "sh -c -- CMD"); options that read
    // commands elsewhere or take a value (-s, -o, --rcfile ...) and an operand before the -c (a script file)
    // mean no argument is a command string. Later arguments are positional parameters ($0, $1, ...).
    // cmd.exe /c, /k (PowerShell -Command): every argument after the flag, when only switches precede it.
    // busybox: the applet named by argv[0] (or argv[1] when argv[0] is busybox itself) must be a shell.
    std::vector<std::string> astr(argv.size());
    std::vector<bool> aknown(argv.size(), false);
    for (size_t i = 0; i < argv.size(); ++i) { std::string raw; if (readCStr(S, argv[i].first, w, raw)) { aknown[i] = true; astr[i] = narrow(raw, w); } }
    size_t optStart = 1;
    if (posix && lowerAscii(baseName(prog)) == "busybox") {
      auto shellApplet = [](const std::string &a) { std::string b = lowerAscii(baseName(a)); return b == "sh" || b == "ash" || b == "hush"; };
      if (!argv.empty() && aknown[0] && shellApplet(astr[0])) optStart = 1;
      else if (argv.size() > 1 && aknown[0] && lowerAscii(baseName(astr[0])) == "busybox" && aknown[1] && shellApplet(astr[1])) optStart = 2;
      else shell = posix = false;
    }
    int cmdIdx = -1;    // POSIX: index of the command string
    int flagPos = -1;   // other interpreters: index of the command flag
    if (shell && posix) {
      static const std::set<std::string> longOk = {"--norc", "--noprofile", "--login", "--posix", "--verbose", "--noediting", "--restricted"};
      bool cSeen = false;
      for (size_t i = optStart; i < argv.size(); ++i) {
        if (!aknown[i]) { if (cSeen) cmdIdx = (int)i; break; }
        const std::string &a = astr[i];
        if (a == "--") { if (cSeen && i + 1 < argv.size()) cmdIdx = (int)i + 1; break; }
        if (a.size() > 1 && a[0] == '-' && a[1] != '-') {
          bool letters = true, bad = false;
          for (size_t k = 1; k < a.size(); ++k) { char c = a[k]; letters &= isalpha((unsigned char)c) != 0; bad |= c == 's' || c == 'o' || c == 'O'; if (c == 'c') cSeen = true; }
          if (!letters || bad) { cSeen = false; break; }
          continue;
        }
        if (a.size() > 2 && a[0] == '-' && a[1] == '-') { if (longOk.count(a)) continue; cSeen = false; break; }
        if (cSeen) cmdIdx = (int)i;
        break;  // an operand: the command string after -c, otherwise a script file
      }
    } else if (shell) {
      for (size_t i = 1; i < argv.size(); ++i) {
        if (!aknown[i]) break;
        if (shellCommandFlag(astr[i])) { flagPos = (int)i; break; }
        if (astr[i].empty() || (astr[i][0] != '/' && astr[i][0] != '-')) break;  // only switches may precede the flag
      }
    }
    int pos = 0;
    for (auto &a : argv) {
      Verdict v = taintOf(fr, S, a.first, w);
      if (v.any) {
        json::Object d;
        d["role"] = "argument";
        d["argument_index"] = pos;
        if (progKnown) d["program"] = prog;
        widthOf(a.first, w, v, d);
        uint32_t extra = 0;
        if (posix && shell) { if (cmdIdx < 0 || pos < cmdIdx) extra |= W_NOTSHELL; else if (pos != cmdIdx) extra |= W_ARGPOS; }
        else if (!(shell && flagPos >= 0 && pos > flagPos)) extra |= W_NOTSHELL;
        if (!argvExact) extra |= W_MULTI;
        reportTaint(fr, CB, kb, v, name, a.second, extra, std::move(d));
      }
      ++pos;
    }
    if (!pv.any && progKnown && !prog.empty() && prog.find_first_of("\\/:") == std::string::npos && name.find('p') != std::string::npos &&
        (name.find("lp") != std::string::npos || name.find("vp") != std::string::npos || name == "posix_spawnp"))
      report(fr, CB, "relative_command", false, json::Object{{"api", name}, {"operand", api.op}, {"program", prog},
             {"not_established", json::Array{"the search order of an exec*p / spawn*p file operand is not judged"}}});
    return;
  }
  case 3: {
    if (api.op >= (int)nargs) return;
    Verdict v = verdict(api.op);
    if (!v.any) return;
    unsigned aw = charWidth(CB, api.op, api.wide);
    uint32_t extra = W_ENVNAME;
    std::string var, shown;
    if (v.prefixKnown) {
      // the variable name is what the API reads before '='
      bool cut = false;
      std::string pfx = apiPrefix(v, aw, cut);
      size_t eq = pfx.find('=');
      if (cut) shown = "";  // the API's string ends inside the constant text: no "NAME=" before the input
      else if (pfx.empty()) { extra = 0; shown = "(chosen by the input)"; }
      else if (eq != std::string::npos) {
        var = pfx.substr(0, eq);
        shown = var;
        if (searchPathVariable(var, windows)) extra = 0;
      } else { extra = 0; shown = "(name completed by the input)"; }
    }
    if (!extra && !var.empty()) v = verdict(api.op, 3, var);
    json::Object d;
    widthNote(api.op, v, d);
    if (!shown.empty()) d["variable"] = shown;
    reportTaint(fr, CB, extra ? "tainted_env_value" : kb, v, name, api.op, extra, std::move(d));
    return;
  }
  case 4: {
    if (api.op2 >= (int)nargs) return;
    Verdict nv = verdict(api.op);
    if (nv.any) { json::Object d; widthNote(api.op, nv, d); d["role"] = "variable name"; reportTaint(fr, CB, kb, nv, name, api.op, 0, std::move(d)); }
    std::string var;
    bool varKnown = strArg(api.op, var);
    Verdict v = varKnown ? verdict(api.op2, 3, var) : verdict(api.op2);
    if (!v.any) return;
    json::Object d;
    widthNote(api.op2, v, d);
    uint32_t extra = W_ENVNAME;
    if (varKnown) { d["variable"] = var; if (searchPathVariable(var, windows)) extra = 0; }
    reportTaint(fr, CB, extra ? "tainted_env_value" : kb, v, name, api.op2, extra, std::move(d));
    return;
  }
  case 5: {
    if (api.op >= 0) { Verdict av = verdict(api.op, 2); json::Object d; widthNote(api.op, av, d); d["role"] = "application"; reportTaint(fr, CB, kb, av, name, api.op, 0, std::move(d)); }
    Verdict v = verdict(api.op2, 2);
    if (!v.any) return;
    json::Object d;
    widthNote(api.op2, v, d);
    d["role"] = "command line";
    uint32_t extra = W_NOTSHELL;
    if (v.prefixKnown) {
      bool cut = false;
      std::string pfx = api.op2 < (int)nargs ? apiPrefix(v, charWidth(CB, api.op2, api.wide), cut) : v.prefix;
      if (cut) {}
      else if (pfx.empty()) extra = 0;
      else {
        size_t b = pfx.find_first_not_of(" \t\"");
        std::string word = b == std::string::npos ? "" : pfx.substr(b, pfx.find_first_of(" \t\"", b) - b);
        std::string l = lowerAscii(pfx);
        if (shellProgram(word) && (l.find(" /c") != std::string::npos || l.find(" -c") != std::string::npos || l.find(" /k") != std::string::npos)) extra = 0;
      }
    }
    reportTaint(fr, CB, kb, v, name, api.op2, extra, std::move(d));
    return;
  }
  default: {
    for (int i : {api.op, api.op2}) { Verdict v = verdict(i); json::Object d; widthNote(i, v, d); reportTaint(fr, CB, kb, v, name, i, W_NOTSHELL, std::move(d)); }
    return;
  }
  }
}

// libstdc++ list / red-black tree primitives that live in the shared library.
bool Analyzer::rbInsert(State &S0, ArrayRef<AV> args) {
  // faithful _Rb_tree_insert_and_rebalance on exactly known nodes; false: not applicable
  State S = S0;
  struct Fail {};
  bool ok = true;
  auto node = [&](const AV &v, PT &p, bool &null) {
    null = false;
    if (v.isNull()) { null = true; return true; }
    if (!exactPT(v, p) || v.mayNull || !strongObj(p.obj)) return false;
    return true;
  };
  auto rd = [&](PT n, unsigned field, PT &o, bool &null) {
    AV v = readObj(S, n.obj, n.off + (int64_t)field * PS, PS, true);
    if (!node(v, o, null)) ok = false;
  };
  auto wr = [&](PT n, unsigned field, const PT *v) {
    ObjState &o = mut(S, n.obj);
    int64_t off = n.off + (int64_t)field * PS;
    o.eraseCells(off, off + PS);
    if (!v) for (unsigned i = 0; i < PS; ++i) o.kbSet(off + i, 0);
    else { o.kbForget(off, off + PS); o.cells[off] = Cell{AV::ptr(v->obj, v->off), (uint8_t)PS}; }
  };
  auto color = [&](PT n) {
    AV v = readObj(S, n.obj, n.off, 4, false);
    if (!v.isInt()) { ok = false; return 0; }
    return (int)(v.iv & 1);
  };
  auto setColor = [&](PT n, int c) {
    ObjState &o = mut(S, n.obj);
    o.eraseCells(n.off, n.off + 4);
    for (unsigned i = 0; i < 4; ++i) o.kbSet(n.off + i, i == 0 ? c : 0);
  };
  enum { PARENT = 1, LEFT = 2, RIGHT = 3 };
  if (args.size() != 4 || !args[0].isInt()) return false;
  PT x, p, h;
  bool nl;
  if (!node(args[1], x, nl) || nl || !node(args[2], p, nl) || nl || !node(args[3], h, nl) || nl) return false;
  auto eq = [](const PT &a, const PT &b) { return a.obj == b.obj && a.off == b.off; };
  auto get = [&](PT n, unsigned f, bool &null) { PT o{0, 0}; rd(n, f, o, null); return o; };
  auto rotate = [&](PT xx, bool left) {
    unsigned A = left ? RIGHT : LEFT, B = left ? LEFT : RIGHT;
    bool n1, n2, n3;
    PT y = get(xx, A, n1);
    if (!ok || n1) { ok = false; return; }
    PT yb = get(y, B, n2);
    wr(xx, A, n2 ? nullptr : &yb);
    if (!n2) wr(yb, PARENT, &xx);
    PT xp = get(xx, PARENT, n3);
    if (!ok || n3) { ok = false; return; }
    wr(y, PARENT, &xp);
    bool rn;
    PT root = get(h, PARENT, rn);
    if (!rn && eq(xx, root)) wr(h, PARENT, &y);
    else {
      bool ln;
      PT xpl = get(xp, B, ln);
      // left rotation: if (x == x->parent->left) parent->left = y else parent->right = y  (mirrored for right)
      bool isB = !ln && eq(xx, xpl);
      if (left) wr(xp, isB ? LEFT : RIGHT, &y);
      else wr(xp, isB ? RIGHT : LEFT, &y);
    }
    wr(y, B, &xx);
    wr(xx, PARENT, &y);
  };
  wr(x, PARENT, &p);
  wr(x, LEFT, nullptr);
  wr(x, RIGHT, nullptr);
  setColor(x, 0);
  if (args[0].iv & 1) {
    wr(p, LEFT, &x);
    if (eq(p, h)) { wr(h, PARENT, &x); wr(h, RIGHT, &x); }
    else { bool n; PT lm = get(h, LEFT, n); if (!n && eq(p, lm)) wr(h, LEFT, &x); }
  } else {
    wr(p, RIGHT, &x);
    bool n; PT rm = get(h, RIGHT, n);
    if (!n && eq(p, rm)) wr(h, RIGHT, &x);
  }
  for (unsigned guard = 0; ok && guard < 64; ++guard) {
    bool rn, pn;
    PT root = get(h, PARENT, rn);
    if (!ok || rn) { ok = false; break; }
    if (eq(x, root)) break;
    PT xp = get(x, PARENT, pn);
    if (!ok || pn) { ok = false; break; }
    if (color(xp) != 0 || !ok) break;
    bool gn;
    PT xpp = get(xp, PARENT, gn);
    if (!ok || gn) { ok = false; break; }
    bool ln;
    PT xppl = get(xpp, LEFT, ln);
    if (!ok) break;
    bool parentIsLeft = !ln && eq(xp, xppl);
    bool yn;
    PT y = get(xpp, parentIsLeft ? RIGHT : LEFT, yn);
    if (!ok) break;
    if (!yn && color(y) == 0) {
      setColor(xp, 1); setColor(y, 1); setColor(xpp, 0);
      x = xpp;
    } else {
      bool cn;
      PT inner = get(xp, parentIsLeft ? RIGHT : LEFT, cn);
      if (!ok) break;
      if (!cn && eq(x, inner)) { x = xp; rotate(x, parentIsLeft); if (!ok) break; }
      bool pn2;
      PT xp2 = get(x, PARENT, pn2);
      if (!ok || pn2) { ok = false; break; }
      setColor(xp2, 1);
      setColor(xpp, 0);
      rotate(xpp, !parentIsLeft);
    }
  }
  if (ok) { bool rn; PT root = get(h, PARENT, rn); if (!ok || rn) ok = false; else setColor(root, 1); }
  if (!ok) return false;
  S0 = S;
  return true;
}

bool Analyzer::rbStep(State &S, const AV &xv, bool inc, AV &ret) {
  enum { PARENT = 1, LEFT = 2, RIGHT = 3 };
  bool ok = true;
  auto rd = [&](PT n, unsigned field, PT &o, bool &null) {
    AV v = readObj(S, n.obj, n.off + (int64_t)field * PS, PS, true);
    null = false;
    if (v.isNull()) { null = true; return; }
    if (!exactPT(v, o) || v.mayNull) ok = false;
  };
  auto eq = [](const PT &a, const PT &b) { return a.obj == b.obj && a.off == b.off; };
  PT x;
  if (!exactPT(xv, x) || xv.mayNull) return false;
  unsigned A = inc ? RIGHT : LEFT, B = inc ? LEFT : RIGHT;
  bool n;
  PT t{0, 0};
  if (!inc) {
    AV c = readObj(S, x.obj, x.off, 4, false);
    if (!c.isInt()) return false;
    if ((c.iv & 1) == 0) {
      PT p{0, 0}, pp{0, 0};
      bool pn, ppn;
      rd(x, PARENT, p, pn);
      if (!ok) return false;
      if (!pn) { rd(p, PARENT, pp, ppn); if (!ok) return false; if (!ppn && eq(pp, x)) { rd(x, RIGHT, t, n); if (!ok || n) return false; ret = AV::ptr(t.obj, t.off); return true; } }
    }
  }
  rd(x, A, t, n);
  if (!ok) return false;
  if (!n) {
    x = t;
    for (unsigned g = 0; g < 64; ++g) { rd(x, B, t, n); if (!ok) return false; if (n) break; x = t; }
  } else {
    PT y{0, 0};
    rd(x, PARENT, y, n);
    if (!ok || n) return false;
    for (unsigned g = 0; g < 64; ++g) {
      rd(y, A, t, n);
      if (!ok) return false;
      if (n || !eq(x, t)) break;
      x = y;
      rd(y, PARENT, y, n);
      if (!ok || n) return false;
    }
    if (inc) { rd(x, RIGHT, t, n); if (!ok) return false; if (n || !eq(t, y)) x = y; }
    else x = y;
  }
  ret = AV::ptr(x.obj, x.off);
  return true;
}

bool Analyzer::cxxModel(Frame &fr, State &S, const CallBase &CB, const std::string &name, ArrayRef<AV> args, AV &ret) {
  auto ld = [&](const AV &p, int64_t off) { return memLoad(S, shifted(p, off), PS, true); };
  auto st = [&](const AV &p, int64_t off, const AV &v) { memStore(fr, S, shifted(p, off), PS, v, false, true); };
  if (name == "_ZNSt8__detail15_List_node_base7_M_hookEPS0_" && args.size() == 2) {
    // this->next = pos; this->prev = pos->prev; pos->prev->next = this; pos->prev = this;
    AV prev = ld(args[1], PS);
    st(args[0], 0, args[1]);
    st(args[0], PS, prev);
    st(prev, 0, args[0]);
    st(args[1], PS, args[0]);
    ret = AV::top();
    return true;
  }
  if (name == "_ZNSt8__detail15_List_node_base9_M_unhookEv" && args.size() == 1) {
    AV next = ld(args[0], 0), prev = ld(args[0], PS);
    st(prev, 0, next);
    st(next, PS, prev);
    ret = AV::top();
    return true;
  }
  if (name == "_ZSt29_Rb_tree_insert_and_rebalancebPSt18_Rb_tree_node_baseS0_RS_" && args.size() == 4) {
    ret = AV::top();
    if (rbInsert(S, args)) return true;
    // imprecise tree: every node may be linked to every other node
    std::set<int> seen;
    std::vector<int> work;
    AV all;
    for (unsigned i = 1; i < 4; ++i) { avJoin(all, args[i]); if (args[i].isPtr()) for (const PT &t : args[i].pts) work.push_back(t.obj); }
    while (!work.empty()) {
      int id = work.back(); work.pop_back();
      if (!seen.insert(id).second || seen.size() > 64) continue;
      const ObjState &o = get(S, id);
      for (unsigned f = 1; f <= 3; ++f) for (auto &kv : o.cells) if (kv.second.size == PS && kv.second.v.isPtr()) { avJoin(all, kv.second.v); for (const PT &t : kv.second.v.pts) work.push_back(t.obj); }
    }
    all.mayNull = true;
    if (all.isPtr()) {
      AV tgt = all;
      for (unsigned f = 1; f <= 3; ++f) { AV dst = shifted(all, (int64_t)f * PS); dst.unk = false; dst.mayNull = false;
        for (const PT &q : dst.pts) if (!readOnlyObj(q.obj) && q.off != UNK) { ObjState &o = mut(S, q.obj); auto it = o.cells.find(q.off); AV curv = it != o.cells.end() ? it->second.v : AV(); o.kbForget(q.off, q.off + PS); o.cells[q.off] = Cell{avJoined(curv, tgt), (uint8_t)PS}; } }
    }
    return true;
  }
  bool inc = name == "_ZSt18_Rb_tree_incrementPSt18_Rb_tree_node_base" || name == "_ZSt18_Rb_tree_incrementPKSt18_Rb_tree_node_base";
  bool dec = name == "_ZSt18_Rb_tree_decrementPSt18_Rb_tree_node_base" || name == "_ZSt18_Rb_tree_decrementPKSt18_Rb_tree_node_base";
  if ((inc || dec) && args.size() == 1) {
    if (rbStep(S, args[0], inc, ret)) return true;
    // some node of the same tree
    std::set<int> seen;
    std::vector<int> work;
    AV all = args[0];
    if (args[0].isPtr()) for (const PT &t : args[0].pts) work.push_back(t.obj);
    while (!work.empty()) {
      int id = work.back(); work.pop_back();
      if (!seen.insert(id).second || seen.size() > 64) continue;
      const ObjState &o = get(S, id);
      for (auto &kv : o.cells) if (kv.second.size == PS && kv.second.v.isPtr()) { avJoin(all, kv.second.v); for (const PT &t : kv.second.v.pts) work.push_back(t.obj); }
    }
    all.unk = true;
    ret = all;
    return true;
  }
  return false;
}

AV Analyzer::callExternal(Frame &fr, State &S, const CallBase &CB, const Function *F, ArrayRef<AV> args, bool &returns) {
  std::string name = F->getName().str();
  if (!name.empty() && name[0] == '\01') name = name.substr(1);
  unsigned n = args.size();
  returns = true;
  auto top = [] { return AV::top(); };
  auto topMarks = [&](std::initializer_list<unsigned> idx) {
    AV r = AV::top();
    for (unsigned i : idx) if (i < n) derive(S, r, args[i]);
    return r;
  };
  auto isPtrArg = [&](unsigned i) { return i < n && CB.getArgOperand(i)->getType()->isPointerTy(); };
  auto wOf = [&](unsigned i) { return charWidth(CB, i, true); };
  callState = &S;
  recordSucc(fr, CB, name, args);
  struct DoubtScope { uint32_t &d; uint32_t old; ~DoubtScope() { d = old; } } doubtScope{callDoubt, callDoubt};
  {
    // size / count operands of input APIs and copies: one chosen among values that leave no room for input
    static const std::map<std::string, std::vector<std::pair<int, int64_t>>> COUNTS = {
      {"recv", {{2, 1}}}, {"recvfrom", {{2, 1}}}, {"fgets", {{1, 2}}}, {"fgets_unlocked", {{1, 2}}}, {"fgetws", {{1, 2}}},
      {"read", {{2, 1}}}, {"_read", {{2, 1}}}, {"pread", {{2, 1}}}, {"pread64", {{2, 1}}}, {"fread", {{1, 1}, {2, 1}}}, {"fread_unlocked", {{1, 1}, {2, 1}}},
      {"ReadFile", {{2, 1}}}, {"ReadConsoleA", {{2, 1}}}, {"ReadConsoleW", {{2, 1}}}, {"GetEnvironmentVariableA", {{2, 2}}}, {"GetEnvironmentVariableW", {{2, 2}}},
      {"strncpy", {{2, 1}}}, {"wcsncpy", {{2, 1}}}, {"strncat", {{2, 1}}}, {"wcsncat", {{2, 1}}}, {"__strncat_chk", {{2, 1}}}, {"__strncpy_chk", {{2, 1}}},
      {"strncpy_s", {{1, 2}, {3, 1}}}, {"wcsncpy_s", {{1, 2}, {3, 1}}}, {"strncat_s", {{1, 2}, {3, 1}}}, {"wcsncat_s", {{1, 2}, {3, 1}}},
      {"strcpy_s", {{1, 2}}}, {"wcscpy_s", {{1, 2}}}, {"strcat_s", {{1, 2}}}, {"wcscat_s", {{1, 2}}}, {"strndup", {{1, 1}}},
      {"memcpy", {{2, 1}}}, {"memmove", {{2, 1}}}, {"__memcpy_chk", {{2, 1}}}, {"__memmove_chk", {{2, 1}}}, {"mempcpy", {{2, 1}}},
      {"wmemcpy", {{2, 1}}}, {"wmemmove", {{2, 1}}}, {"bcopy", {{2, 1}}}, {"gets_s", {{1, 2}}}, {"_getws_s", {{1, 2}}}};
    std::string cn = name;
    if (F->isIntrinsic() && (F->getIntrinsicID() == Intrinsic::memcpy || F->getIntrinsicID() == Intrinsic::memmove)) cn = "memcpy";
    auto it = COUNTS.find(cn);
    if (it != COUNTS.end())
      for (auto &ix : it->second)
        if (ix.first < (int)n && !args[ix.first].isInt() && mayBeSmall(CB.getArgOperand(ix.first), ix.second)) callDoubt |= W_COUNT;
  }
  auto onlyLineEnds = [&](unsigned i) {
    std::string set;
    if (i >= n || !readCStr(S, args[i], 1, set) || set.empty()) return false;
    for (char c : set) if (c != '\n' && c != '\r') return false;
    return true;
  };

  // ---- intrinsics and memory builtins
  if (F->isIntrinsic()) {
    switch (F->getIntrinsicID()) {
    case Intrinsic::memcpy: case Intrinsic::memmove: if (n >= 3) memCopy(fr, S, args[0], args[1], args[2]); return top();
    case Intrinsic::memset: if (n >= 3) memSet(fr, S, args[0], args[1], args[2]); return top();
    case Intrinsic::trap: returns = false; return top();
    case Intrinsic::vastart: case Intrinsic::vacopy: if (n >= 1) forgetFrom(S, args[0]); return top();
    case Intrinsic::expect: return n ? args[0] : top();
    case Intrinsic::stacksave: return top();
    default: {
      AV r = AV::top();
      for (const AV &a : args) { marksJoin(r.marks, a.marks); marksJoin(r.dm, a.dm); }
      return r;
    }
    }
  }
  // ---- formatters (sinks and copies) come before the no-return test (err, errx)
  if (const FmtApi *fa = fmtApi(name)) {
    AV r = fmtCall(fr, S, CB, *fa, name, args);
    if (noReturnName(name)) returns = false;
    return r;
  }
  if (F->doesNotReturn() || CB.doesNotReturn() || noReturnName(name)) { returns = false; return top(); }

  // ---- allocation
  if ((name == "malloc" || name == "_Znwm" || name == "_Znam" || name == "_Znwy" || name == "_Znay" || name == "_Znwj" || name == "_Znaj" ||
       name == "valloc" || name == "__cxa_allocate_exception") && n >= 1 && F->getReturnType()->isPointerTy())
    return newHeap(fr, S, CB, args[0], name == "malloc" || name == "valloc", false);
  if ((name == "_ZnwmRKSt9nothrow_t" || name == "_ZnamRKSt9nothrow_t") && n == 2) return newHeap(fr, S, CB, args[0], true, false);
  if (name == "calloc" && n == 2) { AV sz = (args[0].isInt() && args[1].isInt()) ? AV::integer(args[0].iv * args[1].iv) : AV::top(); return newHeap(fr, S, CB, sz, true, true); }
  if ((name == "HeapAlloc" || name == "HeapReAlloc") && n >= 3 && F->getReturnType()->isPointerTy()) return newHeap(fr, S, CB, args[n - 1], true, false);
  if ((name == "LocalAlloc" || name == "GlobalAlloc") && n == 2 && F->getReturnType()->isPointerTy()) return newHeap(fr, S, CB, args[1], true, false);
  if (name == "realloc" && n == 2) {
    std::shared_ptr<ObjState> old;
    PT p;
    if (exactPT(args[0], p) && p.off == 0 && S.m.count(p.obj)) old = S.m[p.obj];
    bool tracked = args[0].isPtr();
    AV r = newHeap(fr, S, CB, args[1], true, false);
    if (old) { S.m[r.pts[0].obj] = std::make_shared<ObjState>(*old); viewsDirty(S, r.pts[0].obj); }
    else if (tracked) { ObjState &o = mut(S, r.pts[0].obj); o.vague = true; for (const PT &t : args[0].pts) { TSet tt = get(S, t.obj).taint; for (TL l : tt) { l.why |= W_WEAKDST; l.prefix = -2; l.from = 0; l.end = -1; l.conn = false; tsAdd(o.taint, l); } } }
    return r;
  }
  if ((name == "strdup" || name == "_strdup" || name == "__strdup" || name == "wcsdup" || name == "_wcsdup" || name == "strndup") && n >= 1) {
    bool wide = name.find("wcs") != std::string::npos;
    AV r = newHeap(fr, S, CB, AV::top(), true, false);
    AV dst = r; dst.mayNull = false;
    if (name == "strndup" && n == 2) strCopy(fr, S, dst, args[0], false, 1, &args[1], false);
    else strCopy(fr, S, dst, args[0], false, wide ? wOf(0) : 1, nullptr, false);
    return r;
  }

  // ---- input APIs
  auto streamClass = [&](unsigned i) -> std::string {
    if (i >= n) return "file";
    const Value *v = CB.getArgOperand(i)->stripPointerCasts();
    if (auto *L = dyn_cast<LoadInst>(v)) if (auto *G = dyn_cast<GlobalVariable>(L->getPointerOperand()->stripPointerCasts())) {
      StringRef g = G->getName();
      if (g == "stdin" || g == "__stdinp" || g == "_IO_stdin") return "console";
    }
    if (auto *C = dyn_cast<CallBase>(v)) if (auto *CF = dyn_cast<Function>(C->getCalledOperand()->stripPointerCasts())) {
      if ((CF->getName() == "__acrt_iob_func" || CF->getName() == "__iob_func") && (C->arg_size() == 0 || (isa<ConstantInt>(C->getArgOperand(0)) && cast<ConstantInt>(C->getArgOperand(0))->isZero()))) return "console";
    }
    return "file";
  };
  // a constant size that leaves no room for input: nothing is read
  auto noRoom = [&](unsigned i, int64_t least) { return i < n && args[i].isInt() && args[i].iv < least; };
  if ((name == "recv" && n == 4) || (name == "recvfrom" && n == 6)) {
    if (isPtrArg(1) && !noRoom(2, 1)) taintWrite(fr, S, args[1], labelFor(fr, CB, name, "network"), 0, args[2].isInt() ? args[2].iv : UNK);
    if (name == "recvfrom") { forgetFrom(S, args[4]); forgetFrom(S, args[5]); }
    return top();
  }
  if ((name == "fgets" || name == "fgetws" || name == "fgets_unlocked") && n == 3 && isPtrArg(0)) {
    if (noRoom(1, 2)) forgetFrom(S, args[0]);  // room for the terminator only
    else taintWrite(fr, S, args[0], labelFor(fr, CB, name, streamClass(2)), 0, args[1].isInt() ? args[1].iv * (int64_t)(name == "fgetws" ? wOf(0) : 1) : UNK);
    AV r = args[0];
    if (r.isPtr()) r.mayNull = true;
    return r;
  }
  if ((name == "gets" && n == 1) || (name == "gets_s" && n == 2) || (name == "_getws" && n == 1)) {
    if (isPtrArg(0)) taintWrite(fr, S, args[0], labelFor(fr, CB, name, "console"), 0, name == "gets_s" && args[1].isInt() && args[1].iv > 0 ? args[1].iv : name == "gets_s" ? UNK : 0);
    AV r = args[0];
    if (r.isPtr()) r.mayNull = true;
    return r;
  }
  if ((name == "read" || name == "_read" || name == "pread" || name == "pread64") && n >= 3 && isPtrArg(1)) { if (!noRoom(2, 1)) taintWrite(fr, S, args[1], labelFor(fr, CB, name, "descriptor"), 0, args[2].isInt() ? args[2].iv : UNK); return top(); }
  if ((name == "fread" || name == "fread_unlocked") && n == 4 && isPtrArg(0)) { if (!noRoom(1, 1) && !noRoom(2, 1)) taintWrite(fr, S, args[0], labelFor(fr, CB, name, streamClass(3)), 0, args[1].isInt() && args[2].isInt() ? args[1].iv * args[2].iv : UNK); return top(); }
  if (name == "ReadFile" && n == 5 && isPtrArg(1)) { if (!noRoom(2, 1)) taintWrite(fr, S, args[1], labelFor(fr, CB, name, "file"), 0, args[2].isInt() ? args[2].iv : UNK); forgetFrom(S, args[3]); return top(); }
  if ((name == "ReadConsoleA" || name == "ReadConsoleW") && n == 5 && isPtrArg(1)) { if (!noRoom(2, 1)) taintWrite(fr, S, args[1], labelFor(fr, CB, name, "console"), 0, args[2].isInt() ? args[2].iv * (int64_t)(name == "ReadConsoleW" ? wOf(1) : 1) : UNK); forgetFrom(S, args[3]); return top(); }
  if ((name == "getenv" || name == "_wgetenv" || name == "secure_getenv" || name == "__secure_getenv") && n == 1 && F->getReturnType()->isPointerTy()) {
    int E = objFor(O_EXT, &CB, fr.ctx);
    auto st = std::make_shared<ObjState>();
    st->vague = true;
    uint32_t lid = labelFor(fr, CB, name, "environment");
    { unsigned w = name == "_wgetenv" ? wOf(0) : 1; std::string raw; if (readCStr(S, args[0], w, raw)) labels[lid].var = narrow(raw, w); }
    st->taint.push_back(TL{lid, 0, 0, prefixId(""), 0});
    S.m[E] = st;
    viewsDirty(S, E);
    AV r = AV::ptr(E, 0);
    r.mayNull = true;
    return r;
  }
  if ((name == "GetEnvironmentVariableA" || name == "GetEnvironmentVariableW") && n == 3 && isPtrArg(1)) {
    uint32_t lid = labelFor(fr, CB, name, "environment");
    { unsigned w = name == "GetEnvironmentVariableW" ? wOf(0) : 1; std::string raw; if (readCStr(S, args[0], w, raw)) labels[lid].var = narrow(raw, w); }
    if (!noRoom(2, 2)) taintWrite(fr, S, args[1], lid, 0, args[2].isInt() ? args[2].iv * (int64_t)(name == "GetEnvironmentVariableW" ? wOf(1) : 1) : UNK);
    return top();
  }
  if ((name == "getline" || name == "getdelim" || name == "__getdelim") && n >= 3 && isPtrArg(0)) {
    int E = objFor(O_EXT, &CB, fr.ctx);
    auto st = std::make_shared<ObjState>();
    st->vague = true;
    st->taint.push_back(TL{labelFor(fr, CB, name, streamClass(n - 1)), 0, 0, prefixId(""), 0});
    S.m[E] = st;
    viewsDirty(S, E);
    AV old = memLoad(S, args[0], PS, true);
    if (old.isPtr()) taintWrite(fr, S, old, labelFor(fr, CB, name, streamClass(n - 1)), W_WEAKDST);
    AV nv = AV::ptr(E, 0);
    memStore(fr, S, args[0], PS, nv, false, true);
    forgetFrom(S, args[1]);
    return top();
  }
  if ((name == "getchar" && n == 0) || ((name == "fgetc" || name == "getc" || name == "fgetwc" || name == "getwc" || name == "_IO_getc") && n == 1) || (name == "getwchar" && n == 0)) {
    AV r = AV::top();
    uint32_t id = labelFor(fr, CB, name, n == 0 ? "console" : streamClass(0));
    r.taint.push_back(TL{id, 0, 0, -2, 0});
    marksAdd(r.marks, id);  // tests of the character are tests of this input (its comparison with EOF / a line end is benign)
    marksAdd(r.dm, id);
    return r;
  }

  // ---- string and memory functions
  if ((name == "strlen" || name == "wcslen" || name == "lstrlenA" || name == "lstrlenW" || name == "strnlen" || name == "wcsnlen") && n >= 1) {
    unsigned w = (name[0] == 'w' || name == "lstrlenW") ? wOf(0) : 1;
    PT p;
    if (exactPT(args[0], p) && !args[0].mayNull && strongObj(p.obj)) {
      const ObjState &o = get(S, p.obj);
      int64_t l;
      if (o.smash.isBot() && strlenAt(o, p.off, w, l)) { if (n == 2) { if (args[1].isInt()) return AV::integer(std::min<int64_t>(l, args[1].iv)); } else return AV::integer(l); }
    }
    return topMarks({0});
  }
  if ((name == "strchr" || name == "strrchr" || name == "wcschr" || name == "wcsrchr" || name == "index" || name == "rindex" || name == "memchr" || name == "wmemchr" ||
       name == "strstr" || name == "wcsstr" || name == "strpbrk" || name == "wcspbrk" || name == "strcasestr" || name == "strchrnul" || name == "memrchr") && n >= 2) {
    AV r = shifted(args[0], UNK);
    if (r.isPtr()) {
      r.mayNull = true;
      bool chr = name.find("chr") != std::string::npos || name == "index" || name == "rindex";
      r.foundBad = !(chr && args[1].isInt() && (args[1].iv == '\n' || args[1].iv == '\r')) && !((name == "strpbrk") && onlyLineEnds(1));
      r.marks.clear(); r.dm.clear();
      derive(S, r, args[0]);
      if (!chr) derive(S, r, args[1]); else { marksJoin(r.marks, args[1].marks); marksJoin(r.dm, args[1].dm); }
      r.taint.clear();
      return r;
    }
    return topMarks({0, 1});
  }
  if ((name == "strcspn" || name == "strspn" || name == "wcscspn" || name == "wcsspn") && n == 2) {
    AV r = topMarks({0, 1});
    r.foundBad = !(name == "strcspn" && onlyLineEnds(1));
    return r;
  }
  if ((name == "strtok" || name == "strtok_r" || name == "strsep" || name == "wcstok") && n >= 2) {
    // tokenisers cut the string at delimiters chosen by the program
    AV r = name == "strsep" ? memLoad(S, args[0], PS, true) : args[0];
    bool benign = name != "wcstok" && onlyLineEnds(1);
    if (r.isPtr()) for (const PT &t : r.pts) if (!readOnlyObj(t.obj)) { ObjState &o = mut(S, t.obj); o.kb.clear(); o.vague = true; if (!benign) for (TL &l : o.taint) l.why |= W_FOUNDCHAR; }
    for (unsigned i = (name == "strsep" ? 0 : 2); i < n; ++i) if (i != 1) forgetFrom(S, args[i]);
    AV t = AV::top();
    if (r.isPtr()) { t = shifted(r, UNK); t.mayNull = true; t.unk = true; t.foundBad = true; t.marks.clear(); t.dm.clear(); derive(S, t, r); }
    return t;
  }
  if ((name == "memcpy" || name == "memmove" || name == "__memcpy_chk" || name == "__memmove_chk" || name == "mempcpy") && n >= 3) { memCopy(fr, S, args[0], args[1], args[2]); return args[0]; }
  if ((name == "wmemcpy" || name == "wmemmove") && n == 3) { unsigned w = wOf(0); memCopy(fr, S, args[0], args[1], args[2].isInt() ? AV::integer(args[2].iv * w) : AV::top()); return args[0]; }
  if (name == "bcopy" && n == 3) { memCopy(fr, S, args[1], args[0], args[2]); return top(); }
  if ((name == "memset" || name == "__memset_chk") && n >= 3) { memSet(fr, S, args[0], args[1], args[2]); return args[0]; }
  if (name == "wmemset" && n == 3) { memSet(fr, S, args[0], args[1].isInt() && args[1].iv == 0 ? args[1] : AV::top(), args[2].isInt() ? AV::integer(args[2].iv * wOf(0)) : AV::top()); return args[0]; }
  if (name == "bzero" && n == 2) { memSet(fr, S, args[0], AV::integer(0), args[1]); return top(); }
  struct CopyApi { const char *name; int d, s, lim; bool cat, wide, pad; };
  static const CopyApi COPY[] = {
    {"strcpy", 0, 1, -1, false, false, false}, {"wcscpy", 0, 1, -1, false, true, false}, {"stpcpy", 0, 1, -1, false, false, false},
    {"__strcpy_chk", 0, 1, -1, false, false, false}, {"__stpcpy_chk", 0, 1, -1, false, false, false},
    {"lstrcpyA", 0, 1, -1, false, false, false}, {"lstrcpyW", 0, 1, -1, false, true, false}, {"_mbscpy", 0, 1, -1, false, false, false},
    {"strncpy", 0, 1, 2, false, false, true}, {"wcsncpy", 0, 1, 2, false, true, true}, {"__strncpy_chk", 0, 1, 2, false, false, true},
    {"stpncpy", 0, 1, 2, false, false, true}, {"lstrcpynA", 0, 1, 2, false, false, false}, {"lstrcpynW", 0, 1, 2, false, true, false},
    {"strlcpy", 0, 1, 2, false, false, false}, {"wcslcpy", 0, 1, 2, false, true, false},
    {"strcat", 0, 1, -1, true, false, false}, {"wcscat", 0, 1, -1, true, true, false}, {"__strcat_chk", 0, 1, -1, true, false, false},
    {"lstrcatA", 0, 1, -1, true, false, false}, {"lstrcatW", 0, 1, -1, true, true, false},
    {"strncat", 0, 1, 2, true, false, false}, {"wcsncat", 0, 1, 2, true, true, false}, {"__strncat_chk", 0, 1, 2, true, false, false},
    {"strlcat", 0, 1, -2, true, false, false}, {"wcslcat", 0, 1, -2, true, true, false},
    {"strcpy_s", 0, 2, -1, false, false, false}, {"wcscpy_s", 0, 2, -1, false, true, false},
    {"strcat_s", 0, 2, -1, true, false, false}, {"wcscat_s", 0, 2, -1, true, true, false},
    {"strncpy_s", 0, 2, 3, false, false, false}, {"wcsncpy_s", 0, 2, 3, false, true, false},
    {"strncat_s", 0, 2, 3, true, false, false}, {"wcsncat_s", 0, 2, 3, true, true, false},
  };
  for (const CopyApi &c : COPY) {
    if (name != c.name) continue;
    if ((int)n <= std::max(c.d, std::max(c.s, c.lim))) break;
    unsigned w = c.wide ? wOf(c.d) : 1;
    AV unknownLimit = AV::top();
    const AV *lim = c.lim >= 0 ? &args[c.lim] : (c.lim == -2 ? &unknownLimit : nullptr);
    strCopy(fr, S, args[c.d], args[c.s], c.cat, w, lim, c.pad);
    if (F->getReturnType()->isPointerTy()) return (name == "stpcpy" || name == "stpncpy" || name == "__stpcpy_chk") ? shifted(args[c.d], UNK) : args[c.d];
    return top();
  }
  if ((name == "toupper" || name == "tolower" || name == "towupper" || name == "towlower") && n == 1) { AV r = AV::top(); r.taint = args[0].taint; r.marks = args[0].marks; r.dm = args[0].dm; return r; }
  if ((name == "strtol" || name == "strtoul" || name == "strtoll" || name == "strtoull" || name == "strtod" || name == "strtof" || name == "wcstol" || name == "wcstoul" ||
       name == "__isoc99_strtol" || name == "strtoimax" || name == "strtoumax") && n >= 2) {
    AV e = shifted(args[0], UNK);
    if (e.isPtr()) { e.marks.clear(); e.dm.clear(); derive(S, e, args[0]); e.foundBad = true; }
    if (!args[1].isNull()) memStore(fr, S, args[1], PS, e, false, true);
    return topMarks({0});
  }

  // ---- sinks
  if (const SinkApi *sa = sinkApi(name)) {
    sinkCall(fr, S, CB, *sa, name, args);
    if (name == "fopen_s" || name == "_wfopen_s") forgetFrom(S, args[0]);
    if ((sa->kind == K_CMD && sa->flavour == 5) || name.find("posix_spawn") == 0) { for (unsigned i = 0; i < n; ++i) if (i != (unsigned)sa->op && i != (unsigned)sa->op2 && isPtrArg(i)) forgetFrom(S, args[i]); }
    if (name.find("ldap_search") == 0 && n > 0 && isPtrArg(n - 1)) forgetFrom(S, args[n - 1]);
    AV r = AV::top();
    // whether the call succeeded (file exists, command ran) is a status, not a check of the operand's bytes
    if (name == "putenv" || name == "_putenv" || name == "_wputenv") {
      // the string becomes part of the environment (retained)
      if (args[0].isPtr()) for (const PT &t : args[0].pts) if (!readOnlyObj(t.obj)) mut(S, t.obj).escaped = true;
    }
    return r;
  }
  if (cxxStreamOpen(name) && n >= 2) {
    Verdict v = taintOf(fr, S, args[1], 1, 1);
    json::Object d;
    if (args[1].isPtr() && args[1].pts.size() == 1) {
      unsigned ow = objs[args[1].pts[0].obj].ew;
      if (ow > 1) {
        d["element_width_mismatch"] = json::Object{{"buffer", (int64_t)ow}, {"api", 1}};
        if (v.prefixKnown) { bool cut = false; d["api_view"] = apiPrefix(v, 1, cut); d["input_in_api_string"] = !cut; }
      }
    }
    if (v.prefixKnown) d["traversal"] = v.prefix.empty() ? "absolute (input starts the path)" : "relative (input follows a constant prefix)";
    std::string pretty = name.find("ifstream") != std::string::npos ? "std::ifstream::open" : name.find("ofstream") != std::string::npos ? "std::ofstream::open" : name.find("filebuf") != std::string::npos ? "std::filebuf::open" : "std::fstream::open";
    reportTaint(fr, CB, "tainted_path", v, pretty, 1, 0, std::move(d));
    return top();
  }

  // ---- C++ library primitives
  {
    AV r;
    if (cxxModel(fr, S, CB, name, args, r)) return r;
  }
  if (name == "__dynamic_cast" && n >= 1) { AV r = shifted(args[0], UNK); if (r.isPtr()) r.mayNull = true; return r; }
  if (name == "WSAStartup" && n == 2) { forgetFrom(S, args[1]); return top(); }
  if ((name == "time" || name == "_time64" || name == "_time32") && n == 1) { if (!args[0].isNull()) forgetFrom(S, args[0]); return top(); }
  if (name == "accept" && n == 3) { for (unsigned i = 1; i < 3; ++i) if (!args[i].isNull()) forgetFrom(S, args[i]); return top(); }
  // File-system probes (access, stat, opendir ...): the result describes the file system, not the bytes of the
  // name, so a test of it is no test of the input; only the status buffer is written.
  {
    int outArg = -2;
    if (fsProbe(name, outArg)) {
      AV r = AV::top();
      for (unsigned i = 0; i < n; ++i) { marksJoin(r.marks, args[i].marks); marksJoin(r.dm, args[i].dm); }
      if (outArg >= 0 && (unsigned)outArg < n && !args[outArg].isNull()) forgetFrom(S, args[outArg]);
      return r;
    }
  }
  if (pureName(name) || cxxStreamBenign(name)) {
    AV r = AV::top();
    for (unsigned i = 0; i < n; ++i) { marksJoin(r.marks, args[i].marks); marksJoin(r.dm, args[i].dm); if (isPtrArg(i)) derive(S, r, args[i]); }
    // status results of output / housekeeping calls do not describe the input
    static const std::set<std::string> content = {"strcmp", "strncmp", "strcasecmp", "strncasecmp", "wcscmp", "wcsncmp", "_stricmp", "_strnicmp", "_wcsicmp",
      "_wcsnicmp", "stricmp", "strnicmp", "memcmp", "wmemcmp", "bcmp", "strcoll", "strspn", "strcspn", "wcsspn", "wcscspn", "atoi", "atol", "atoll", "atof",
      "_wtoi", "_wtol", "_atoi64", "isalnum", "isalpha", "isdigit", "isxdigit", "isspace", "isupper", "islower", "ispunct", "isprint", "isgraph", "iscntrl",
      "isblank", "isascii", "iswalnum", "iswalpha", "iswdigit", "iswspace", "iswxdigit", "iswupper", "iswlower", "iswpunct", "iswprint"};
    if (!content.count(name)) { r.marks.clear(); r.dm.clear(); }
    return r;
  }

  // ---- anything else: unknown external
  AV r = AV::top();
  for (unsigned i = 0; i < n; ++i) { marksJoin(r.marks, args[i].marks); marksJoin(r.dm, args[i].dm); if (isPtrArg(i)) derive(S, r, args[i]); }
  unknownCall(S, args, false);
  return r;
}

AV Analyzer::callDefined(Frame &fr, State &S, const CallBase &CB, const Function *F, ArrayRef<AV> args, bool &returns) {
  returns = true;
  unsigned rec = std::count(stack.begin(), stack.end(), F);
  if (stack.size() >= opt.depth || rec >= opt.recursion || F->isInterposable() == true) {
    callSeen[{fr.ctx, &CB}].unanalysed = true;
    unknownCall(S, args, true);
    AV r = AV::top();
    return r;
  }
  if (F->doesNotReturn()) { /* still analysed for sinks */ }
  int ctx = ctxFor(fr.ctx, &CB);
  Ret r = analyze(F, ctx, args, S, &fr, &CB, &fr);
  returns = r.returns;
  if (!r.guard.empty()) {
    // whether the callee returned may have depended on the input
    marksJoin(fr.dyn, r.guard);
    marksJoin(fr.ctl, r.guard);
    marksJoin(fr.ctlStrict, r.guard);
  }
  if (!r.guardDef.empty()) {
    // ... and did so on every returning path: everything after the call is guarded
    marksJoin(fr.dynDef, r.guardDef);
    marksJoin(fr.dynAt[fr.curBB], r.guardDef);
    marksJoin(fr.dctl, r.guardDef);
    marksJoin(fr.guard, r.guardDef);
    marksJoin(fr.guardStrict, r.guardDef);
  }
  return r.val.isBot() ? AV::top() : r.val;
}

AV Analyzer::handleCall(Frame &fr, State &S, const CallBase &CB, bool &dead) {
  cur.erase({fr.ctx, &CB});
  if (!S.since.empty()) forgetPseudo(fr, S, &CB);
  SmallVector<AV, 8> args;
  for (const Use &U : CB.args()) args.push_back(eval(fr, U.get()));
  const Value *cv = CB.getCalledOperand()->stripPointerCasts();
  SmallVector<const Function *, 2> targets;
  bool unknownTarget = false;
  if (auto *F = dyn_cast<Function>(cv)) targets.push_back(F);
  else if (isa<InlineAsm>(cv)) unknownTarget = true;
  else {
    AV c = eval(fr, cv);
    if (c.isPtr()) {
      for (const PT &t : c.pts) { if (objs[t.obj].kind == O_FUNC && t.off == 0) targets.push_back(cast<Function>(objs[t.obj].site)); else unknownTarget = true; }
      if (c.unk) unknownTarget = true;
    } else unknownTarget = true;
    if (targets.size() > 8) { targets.clear(); unknownTarget = true; }
  }
  {
    CallRec &rec = callSeen[{fr.ctx, &CB}];
    for (const Function *F : targets) if (std::find(rec.targets.begin(), rec.targets.end(), F) == rec.targets.end()) rec.targets.push_back(F);
    if (unknownTarget) rec.unknown = true;
  }
  AV ret;
  bool anyReturns = false;
  State S0;
  if (targets.size() + unknownTarget > 1) S0 = S;
  State acc;
  bool first = true;
  auto runOne = [&](std::function<AV(State &, bool &)> f) {
    State Si = first ? std::move(S) : S0;
    bool returns = true;
    AV r = f(Si, returns);
    if (returns) {
      avJoin(ret, r.isBot() ? AV::top() : r);
      if (!anyReturns) acc = std::move(Si); else joinState(acc, Si);
      anyReturns = true;
    }
    first = false;
  };
  for (const Function *F : targets) {
    if (aborted) break;
    if (F->isDeclaration()) runOne([&](State &Si, bool &returns) { return callExternal(fr, Si, CB, F, args, returns); });
    else runOne([&](State &Si, bool &returns) { return callDefined(fr, Si, CB, F, args, returns); });
  }
  if (unknownTarget) runOne([&](State &Si, bool &) { unknownCall(Si, args, true); return AV::top(); });
  if (!anyReturns) { dead = true; return AV::top(); }
  callSeen[{fr.ctx, &CB}].returned = true;
  S = std::move(acc);
  return ret;
}

// ------------------------------------------------------------------ instructions

static bool foldICmp(CmpInst::Predicate p, const APInt &x, const APInt &y) {
  switch (p) {
  case CmpInst::ICMP_EQ: return x == y;
  case CmpInst::ICMP_NE: return x != y;
  case CmpInst::ICMP_UGT: return x.ugt(y);
  case CmpInst::ICMP_UGE: return x.uge(y);
  case CmpInst::ICMP_ULT: return x.ult(y);
  case CmpInst::ICMP_ULE: return x.ule(y);
  case CmpInst::ICMP_SGT: return x.sgt(y);
  case CmpInst::ICMP_SGE: return x.sge(y);
  case CmpInst::ICMP_SLT: return x.slt(y);
  default: return x.sle(y);
  }
}

AV Analyzer::execInst(Frame &fr, State &S, const Instruction &I, bool &dead) {
  auto carry = [](AV r, const AV &a) { tsJoin(r.taint, a.taint); marksJoin(r.marks, a.marks); marksJoin(r.dm, a.dm); r.foundBad |= a.foundBad; return r; };
  switch (I.getOpcode()) {
  case Instruction::Alloca: return AV::ptr(objFor(O_ALLOCA, &I, fr.ctx), 0);
  case Instruction::Load: {
    auto &L = cast<LoadInst>(I);
    return loadTyped(S, eval(fr, L.getPointerOperand()), L.getType());
  }
  case Instruction::Store: {
    auto &St = cast<StoreInst>(I);
    AV v = eval(fr, St.getValueOperand());
    marksJoin(v.marks, fr.ctl);
    marksJoin(v.dm, fr.dctl);
    if (!fr.ctlStrict.empty()) v.foundBad = true;
    Type *VT = St.getValueOperand()->getType();
    storeSrc = (VT->isIntegerTy() || VT->isPointerTy()) ? St.getValueOperand() : nullptr;
    storeTyped(fr, S, eval(fr, St.getPointerOperand()), VT, v);
    storeSrc = nullptr;
    return AV();
  }
  case Instruction::GetElementPtr: {
    auto &G = cast<GetElementPtrInst>(I);
    AV b = eval(fr, G.getPointerOperand());
    int64_t off = 0;
    Marks m, dmm;
    bool bad = false;
    for (gep_type_iterator it = gep_type_begin(G), e = gep_type_end(G); it != e; ++it) {
      AV ix = eval(fr, it.getOperand());
      marksJoin(m, ix.marks);
      marksJoin(dmm, ix.dm);
      bad |= ix.foundBad;
      if (StructType *ST = it.getStructTypeOrNull()) {
        if (ix.isInt() && off != UNK) off += DL.getStructLayout(ST)->getElementOffset((unsigned)ix.iv); else off = UNK;
      } else {
        if (ix.isInt() && off != UNK && it.getIndexedType()->isSized()) off += ix.iv * (int64_t)DL.getTypeAllocSize(it.getIndexedType()); else off = UNK;
      }
    }
    AV r = shifted(b, off);
    marksJoin(r.marks, m);
    marksJoin(r.dm, dmm);
    r.foundBad |= bad;
    return r;
  }
  case Instruction::BitCast: case Instruction::AddrSpaceCast: case Instruction::PtrToInt: case Instruction::IntToPtr: {
    AV a = eval(fr, I.getOperand(0));
    if (I.getType()->isVectorTy() || I.getOperand(0)->getType()->isVectorTy()) return carry(AV::top(), a);
    if (I.getOpcode() == Instruction::PtrToInt && a.isPtr() && I.getType()->getIntegerBitWidth() < 8 * PS) return carry(AV::top(), a);
    return a;
  }
  case Instruction::Trunc: case Instruction::ZExt: case Instruction::SExt: {
    AV a = eval(fr, I.getOperand(0));
    Type *ST = I.getOperand(0)->getType(), *DT = I.getType();
    if (!ST->isIntegerTy() || !DT->isIntegerTy()) return carry(AV::top(), a);
    unsigned sw = ST->getIntegerBitWidth(), dw = DT->getIntegerBitWidth();
    if (a.isInt() && sw <= 64 && dw <= 64) {
      APInt x(sw, (uint64_t)a.iv, true), y;
      y = I.getOpcode() == Instruction::Trunc ? x.trunc(dw) : I.getOpcode() == Instruction::ZExt ? x.zext(dw) : x.sext(dw);
      return carry(AV::integer(dw == 1 ? (int64_t)y.getZExtValue() : y.getSExtValue()), a);
    }
    if (a.isPtr() && dw >= 8 * PS) return a;
    return carry(AV::top(), a);
  }
  case Instruction::ICmp: {
    auto &C = cast<ICmpInst>(I);
    AV a = eval(fr, C.getOperand(0)), b = eval(fr, C.getOperand(1));
    AV r = AV::top();
    Type *T = C.getOperand(0)->getType();
    unsigned w = T->isPointerTy() ? 8 * PS : T->isIntegerTy() ? T->getIntegerBitWidth() : 0;
    auto definite = [](const AV &p) { return p.isPtr() && !p.mayNull && !p.unk && !p.pts.empty(); };
    if (w && w <= 64 && a.isInt() && b.isInt()) r = AV::integer(foldICmp(C.getPredicate(), APInt(w, (uint64_t)a.iv, true), APInt(w, (uint64_t)b.iv, true)));
    else if (C.isEquality() && ((definite(a) && b.isNull()) || (definite(b) && a.isNull()))) r = AV::integer(C.getPredicate() == CmpInst::ICMP_NE);
    else if (w && definite(a) && definite(b)) {
      PT x, y;
      if (exactPT(a, x) && exactPT(b, y) && strongObj(x.obj) && strongObj(y.obj)) {
        if (x.obj == y.obj) r = AV::integer(foldICmp(C.getPredicate(), APInt(64, (uint64_t)x.off, true), APInt(64, (uint64_t)y.off, true)));
        else if (C.isEquality()) {
          auto inb = [&](const PT &p) { const ObjInfo &o = objs[p.obj]; return !o.unnamedAddr && p.off >= 0 && (o.size ? (uint64_t)p.off < o.size : p.off == 0); };
          if (inb(x) && inb(y)) r = AV::integer(C.getPredicate() == CmpInst::ICMP_NE);
        }
      }
    }
    marksJoin(r.marks, a.marks); marksJoin(r.marks, b.marks);
    marksJoin(r.marks, tsIds(a.taint)); marksJoin(r.marks, tsIds(b.taint));
    marksJoin(r.dm, a.dm); marksJoin(r.dm, b.dm);
    marksJoin(r.dm, tsIds(a.taint)); marksJoin(r.dm, tsIds(b.taint));
    return r;
  }
  case Instruction::FCmp: {
    AV r = AV::top();
    for (const Use &U : I.operands()) { AV a = eval(fr, U.get()); marksJoin(r.marks, a.marks); marksJoin(r.dm, a.dm); }
    return r;
  }
  case Instruction::Select: {
    AV c = eval(fr, I.getOperand(0)), a = eval(fr, I.getOperand(1)), b = eval(fr, I.getOperand(2));
    AV r = c.isInt() ? ((c.iv & 1) ? a : b) : avJoined(a, b);
    if (!c.isInt()) flagValueJoin(r, a, b, S.created, S.created);
    marksJoin(r.marks, c.marks);
    marksJoin(r.dm, c.dm);
    Marks cm = c.marks;
    marksJoin(cm, tsIds(c.taint));
    if (!cm.empty() && !benignCond(fr, I.getOperand(0))) {  // a branch-free test of the input
      if (r.k != AV::Agg) r.foundBad = true;
      marksJoin(r.marks, cm);
      marksJoin(S.checked, cm);
      for (uint32_t id : cm) noteSan(id, W_CHECKED | W_SELECTED | W_GUARDCOPY, &I);
    }
    return r;
  }
  case Instruction::PHI: return AV();  // handled on edges
  case Instruction::Call: case Instruction::Invoke: case Instruction::CallBr: return handleCall(fr, S, cast<CallBase>(I), dead);
  case Instruction::ExtractValue: {
    auto &E = cast<ExtractValueInst>(I);
    AV a = eval(fr, E.getAggregateOperand());
    for (unsigned i : E.indices()) {
      if (a.k == AV::Agg && a.agg && i < a.agg->size()) { AV n = (*a.agg)[i]; a = n; }
      else { AV t = AV::top(); t.marks = a.marks; t.dm = a.dm; a = t; break; }
    }
    return a.isBot() ? AV::top() : a;
  }
  case Instruction::InsertValue: {
    auto &IV = cast<InsertValueInst>(I);
    AV a = eval(fr, IV.getAggregateOperand()), v = eval(fr, IV.getInsertedValueOperand());
    std::function<AV(AV, Type *, ArrayRef<unsigned>)> ins = [&](AV agg, Type *T, ArrayRef<unsigned> idx) -> AV {
      if (idx.empty()) return v;
      unsigned n = 0;
      if (auto *ST = dyn_cast<StructType>(T)) n = ST->getNumElements(); else if (auto *AT = dyn_cast<ArrayType>(T)) n = AT->getNumElements();
      if (n == 0 || n > 16) return AV::top();
      std::vector<AV> f(n, AV::top());
      if (agg.k == AV::Agg && agg.agg && agg.agg->size() == n) f = *agg.agg;
      Type *ET = isa<StructType>(T) ? cast<StructType>(T)->getElementType(idx[0]) : cast<ArrayType>(T)->getElementType();
      f[idx[0]] = ins(f[idx[0]], ET, idx.slice(1));
      AV r; r.k = AV::Agg; r.agg = std::make_shared<std::vector<AV>>(std::move(f));
      return r;
    };
    return ins(a, IV.getType(), IV.getIndices());
  }
  case Instruction::LandingPad: case Instruction::VAArg: return AV::top();
  case Instruction::AtomicCmpXchg: case Instruction::AtomicRMW: {
    AV p = eval(fr, I.getOperand(0));
    forgetFrom(S, p);
    return AV::top();
  }
  default: break;
  }
  if (auto *B = dyn_cast<BinaryOperator>(&I)) {
    AV a = eval(fr, B->getOperand(0)), b = eval(fr, B->getOperand(1));
    AV r = AV::top();
    Type *T = B->getType();
    unsigned w = T->isIntegerTy() ? T->getIntegerBitWidth() : 0;
    if (w && w <= 64 && a.isInt() && b.isInt()) {
      APInt x(w, (uint64_t)a.iv, true), y(w, (uint64_t)b.iv, true), z(w, 0);
      bool ok = true;
      switch (B->getOpcode()) {
      case Instruction::Add: z = x + y; break;
      case Instruction::Sub: z = x - y; break;
      case Instruction::Mul: z = x * y; break;
      case Instruction::UDiv: if (y == 0) ok = false; else z = x.udiv(y); break;
      case Instruction::SDiv: if (y == 0 || (x.isMinSignedValue() && y.isAllOnesValue())) ok = false; else z = x.sdiv(y); break;
      case Instruction::URem: if (y == 0) ok = false; else z = x.urem(y); break;
      case Instruction::SRem: if (y == 0 || (x.isMinSignedValue() && y.isAllOnesValue())) ok = false; else z = x.srem(y); break;
      case Instruction::Shl: if (y.uge(w)) ok = false; else z = x.shl(y); break;
      case Instruction::LShr: if (y.uge(w)) ok = false; else z = x.lshr(y); break;
      case Instruction::AShr: if (y.uge(w)) ok = false; else z = x.ashr(y); break;
      case Instruction::And: z = x & y; break;
      case Instruction::Or: z = x | y; break;
      case Instruction::Xor: z = x ^ y; break;
      default: ok = false;
      }
      if (ok) r = AV::integer(w == 1 ? (int64_t)z.getZExtValue() : z.getSExtValue());
    } else if (w == 8 * PS && B->getOpcode() == Instruction::Add && a.isPtr() != b.isPtr()) {
      const AV &p = a.isPtr() ? a : b, &o = a.isPtr() ? b : a;
      r = shifted(p, o.isInt() ? o.iv : UNK);
      r.taint.clear();
    } else if (w == 8 * PS && B->getOpcode() == Instruction::Sub && a.isPtr()) {
      PT x, y;
      if (b.isInt()) { r = shifted(a, -b.iv); r.taint.clear(); }
      else if (exactPT(a, x) && exactPT(b, y) && x.obj == y.obj && strongObj(x.obj) && !a.mayNull && !b.mayNull) r = AV::integer(x.off - y.off);
      else if (!b.isPtr()) { r = shifted(a, UNK); r.taint.clear(); }
    }
    {
      // The result of arithmetic on an input byte is a computed value, not a copy of the byte, unless
      // the other operand is the identity of the operation (x + 0, x | 0, x ^ 0, x << 0, x & 0xff...).
      bool identity = false;
      const AV *k = b.isInt() ? &b : (a.isInt() && B->isCommutative() ? &a : nullptr);
      if (k && k->taint.empty()) {
        switch (B->getOpcode()) {
        case Instruction::Add: case Instruction::Sub: case Instruction::Or: case Instruction::Xor:
        case Instruction::Shl: case Instruction::LShr: case Instruction::AShr: identity = k->iv == 0; break;
        case Instruction::And: identity = (k->iv & 0xff) == 0xff && ((k->iv + 1) & k->iv) == 0; break;
        case Instruction::Mul: case Instruction::UDiv: case Instruction::SDiv: identity = k->iv == 1; break;
        default: break;
        }
      }
      for (const AV *x : {&a, &b}) for (TL t : x->taint) { if (!identity) t.why |= W_TRANSFORM | W_STICKY; tsAdd(r.taint, t); }
      for (const AV *x : {&a, &b}) marksJoin(r.marks, tsIds(x->taint));
    }
    marksJoin(r.marks, a.marks); marksJoin(r.marks, b.marks);
    marksJoin(r.dm, a.dm); marksJoin(r.dm, b.dm);
    r.foundBad = a.foundBad || b.foundBad;
    if (r.isPtr()) r.taint.clear();
    return r;
  }
  AV r = AV::top();
  for (const Use &U : I.operands()) { if (isa<BasicBlock>(U.get())) continue; AV a = eval(fr, U.get()); marksJoin(r.marks, a.marks); marksJoin(r.dm, a.dm); }
  return r;
}

// ------------------------------------------------------------------ functions

FuncInfo *Analyzer::info(const Function *F) {
  auto &p = finfo[F];
  if (p) return p.get();
  p.reset(new FuncInfo());
  FuncInfo *fi = p.get();
  fi->F = F;
  for (const Argument &A : F->args()) fi->idx[&A] = fi->n++;
  for (const BasicBlock &B : *F) for (const Instruction &I : B) { fi->idx[&I] = fi->n++; if (auto *A = dyn_cast<AllocaInst>(&I)) fi->allocas.push_back(A); }
  unsigned k = 0;
  ReversePostOrderTraversal<const Function *> rpot(F);
  for (const BasicBlock *B : rpot) fi->rpo[B] = k++;
  for (const BasicBlock &B : *F) if (!fi->rpo.count(&B)) fi->rpo[&B] = k++;
  {
    unsigned comp = 0;
    for (scc_iterator<const Function *> it = scc_begin(F); !it.isAtEnd(); ++it)
      if (it.hasLoop()) { ++comp; for (const BasicBlock *B : *it) fi->cyc[B] = comp; }
  }
  for (const BasicBlock &B : *F) {
    const Instruction *T = B.getTerminator();
    if (!T || T->getNumSuccessors() < 2) continue;
    EdgeTest t;
    if (!decodeEdge(&B, T->getSuccessor(0), t)) continue;
    // the tested value, or the value a tested comparison with a constant (or a cast) is made of
    const Value *X = t.base;
    for (unsigned g = 0; g < 4; ++g) {
      if (auto *C = dyn_cast<CastInst>(X)) { X = C->getOperand(0); continue; }
      if (auto *IC = dyn_cast<ICmpInst>(X)) {
        if (isa<Constant>(IC->getOperand(1))) { X = IC->getOperand(0); continue; }
        if (isa<Constant>(IC->getOperand(0))) { X = IC->getOperand(1); continue; }
      }
      break;
    }
    if (auto *L = dyn_cast<LoadInst>(X)) { if (L->getParent() == &B) fi->testedLoads.insert(L); else fi->remoteLoads.insert(L); }
  }
  for (const Instruction *L : fi->testedLoads) fi->shapeLoads.insert(L);
  for (const Instruction *L : fi->remoteLoads) fi->shapeLoads.insert(L);
  // calls whose result decides something the views follow: tested by a branch (possibly through casts and
  // comparisons with constants), stored, returned or an incoming value of a returned phi
  {
    auto strip = [](const Value *V) {
      for (unsigned g = 0; g < 6; ++g) {
        if (auto *C = dyn_cast<CastInst>(V)) { V = C->getOperand(0); continue; }
        if (auto *IC = dyn_cast<ICmpInst>(V)) {
          if (isa<Constant>(IC->getOperand(1))) { V = IC->getOperand(0); continue; }
          if (isa<Constant>(IC->getOperand(0))) { V = IC->getOperand(1); continue; }
        }
        if (auto *BO = dyn_cast<BinaryOperator>(V)) if (isa<ConstantInt>(BO->getOperand(1))) { V = BO->getOperand(0); continue; }
        break;
      }
      return V;
    };
    for (const BasicBlock &B : *F)
      for (const Instruction &I : B) {
        const Value *V = nullptr;
        if (auto *Br = dyn_cast<BranchInst>(&I)) { if (Br->isConditional()) V = Br->getCondition(); }
        else if (auto *Sw = dyn_cast<SwitchInst>(&I)) V = Sw->getCondition();
        else if (auto *St = dyn_cast<StoreInst>(&I)) V = St->getValueOperand();
        else if (auto *R = dyn_cast<ReturnInst>(&I)) V = R->getReturnValue();
        else if (auto *P = dyn_cast<PHINode>(&I)) { for (const Value *iv : P->incoming_values()) if (auto *C = dyn_cast<CallBase>(strip(iv))) fi->resultCalls.insert(C); continue; }
        if (!V) continue;
        if (auto *C = dyn_cast<CallBase>(strip(V))) fi->resultCalls.insert(C);
      }
  }
  // returned values: a load (a getter) gives its cell the shape of a flag; a phi is watched (see recordPhis)
  for (const BasicBlock &B : *F) {
    auto *R = dyn_cast<ReturnInst>(B.getTerminator());
    if (!R || !R->getReturnValue()) continue;
    SmallVector<const Value *, 4> work{R->getReturnValue()};
    for (unsigned g = 0; !work.empty() && g < 16; ++g) {
      const Value *V = work.pop_back_val();
      while (auto *C = dyn_cast<CastInst>(V)) V = C->getOperand(0);
      if (auto *L = dyn_cast<LoadInst>(V)) fi->shapeLoads.insert(L);
      else if (auto *P = dyn_cast<PHINode>(V)) {
        if (!fi->watched.insert(P).second) continue;
        fi->watchedBlocks.insert(P->getParent());
        for (const Value *iv : P->incoming_values()) work.push_back(iv);
      }
    }
  }
  PostDominatorTree PDT;
  PDT.recalculate(const_cast<Function &>(*F));
  fi->DT.reset(new DominatorTree(const_cast<Function &>(*F)));
  fi->LI.reset(new LoopInfo(*fi->DT));
  DenseMap<const BasicBlock *, SmallVector<const BasicBlock *, 2>> direct;
  for (const BasicBlock &B : *F) {
    const Instruction *T = B.getTerminator();
    if (!T || !(isa<BranchInst>(T) || isa<SwitchInst>(T) || isa<IndirectBrInst>(T)) || T->getNumSuccessors() < 2) continue;
    auto *stop = PDT.getNode(const_cast<BasicBlock *>(&B)) ? PDT.getNode(const_cast<BasicBlock *>(&B))->getIDom() : nullptr;
    for (unsigned i = 0; i < T->getNumSuccessors(); ++i) {
      auto *run = PDT.getNode(const_cast<BasicBlock *>(T->getSuccessor(i)));
      unsigned guard = 0;
      while (run && run != stop && run->getBlock() && guard++ < 100000) {
        auto &v = direct[run->getBlock()];
        if (std::find(v.begin(), v.end(), &B) == v.end()) v.push_back(&B);
        run = run->getIDom();
      }
    }
  }
  // transitive closure
  for (const BasicBlock &B : *F) {
    SmallVector<const BasicBlock *, 2> all;
    SmallVector<const BasicBlock *, 8> work(direct[&B].begin(), direct[&B].end());
    DenseSet<const BasicBlock *> seen;
    while (!work.empty()) {
      const BasicBlock *X = work.pop_back_val();
      if (!seen.insert(X).second) continue;
      all.push_back(X);
      for (const BasicBlock *Y : direct[X]) work.push_back(Y);
    }
    fi->cd[&B] = all;
    SmallVector<const BasicBlock *, 2> dom;
    for (const BasicBlock *X : all) if (X != &B && fi->DT->dominates(X, &B)) dom.push_back(X);
    fi->cdDom[&B] = dom;
  }
  return fi;
}

// Canonical text of a tested expression: the same text at two branches means the same value, provided
// the memory it reads (globals, stack slots, strings given to comparison functions) is not changed in
// between - an assumption that can only turn a must into a potential. A value computed on a CFG cycle has
// a new instance per iteration: a test made inside that cycle (branch block `tester` in the same strongly
// connected component) may concern an earlier instance than a later test, so it gets no key (empty
// string); a test made after the cycle sees the final instance. scoped: the text names values of this
// activation. A formal parameter (and a stack slot that only holds a copy of one) is written as a
// placeholder that pathCond replaces by the text of the actual argument at the call site of the frame; a call
// of an analysed function that only reads memory and returns one expression is written as that expression.
static std::string ptrText(const void *p) { return std::to_string((uintptr_t)p); }
static std::string argText(unsigned n) { return "\x01" + std::to_string(n) + "\x01"; }

bool Analyzer::constText(const Value *V, std::string &out) {
  // a constant C string (narrow or wide) addressed by a constant pointer
  auto *C = dyn_cast<Constant>(V);
  if (!C) return false;
  APInt off(DL.getIndexSizeInBits(0), 0);
  const Value *base = C->stripAndAccumulateConstantOffsets(DL, off, true);
  auto *G = dyn_cast<GlobalVariable>(base);
  if (!G || !G->isConstant() || !G->hasInitializer() || G->isInterposable()) return false;
  auto *CDS = dyn_cast<ConstantDataSequential>(G->getInitializer());
  if (!CDS) { if (isa<ConstantAggregateZero>(G->getInitializer()) && off == 0) { out.clear(); return true; } return false; }
  unsigned ew = CDS->getElementByteSize();
  uint64_t o = off.getZExtValue();
  if (o % ew) return false;
  out.clear();
  for (unsigned i = o / ew; i < CDS->getNumElements(); ++i) {
    uint64_t ch = CDS->getElementAsInteger(i);
    if (!ch) return true;
    out += std::to_string(ch) + ".";
    if (out.size() > 512) return false;
  }
  return false;
}

static bool recomputedAt(FuncInfo *fi, const BasicBlock *tester, const Instruction *I) {
  auto d = fi->cyc.find(I->getParent());
  if (d == fi->cyc.end()) return false;
  auto t = fi->cyc.find(tester);
  return t != fi->cyc.end() && t->second == d->second;
}

// A stack slot that only holds a copy of a formal parameter (a struct passed by value in registers is stored
// into a local copy on entry): exactly one store, in the entry block, of the parameter at the offset and with
// the size of the load, and every other use of the slot is a load. Returns the parameter number or -1.
int Analyzer::paramCopy(const AllocaInst *AI, int64_t off, const LoadInst *L) {
  auto key = std::make_pair((const Value *)AI, std::make_pair(off, (unsigned)DL.getTypeStoreSize(L->getType())));
  auto it = paramCopies.find(key);
  if (it != paramCopies.end()) return it->second;
  int res = -1;
  const StoreInst *only = nullptr;
  int64_t onlyOff = 0;
  bool ok = true;
  SmallVector<std::pair<const Value *, int64_t>, 8> work{{AI, 0}};
  for (unsigned g = 0; ok && !work.empty() && g < 64; ++g) {
    auto cur = work.pop_back_val();
    for (const User *U : cur.first->users()) {
      if (auto *Ld = dyn_cast<LoadInst>(U)) { if (Ld->isVolatile()) ok = false; continue; }
      if (auto *St = dyn_cast<StoreInst>(U)) {
        if (St->getPointerOperand() != cur.first || only || St->isVolatile()) { ok = false; break; }
        only = St; onlyOff = cur.second;
        continue;
      }
      if (auto *BC = dyn_cast<BitCastInst>(U)) { work.push_back({BC, cur.second}); continue; }
      if (auto *GEP = dyn_cast<GetElementPtrInst>(U)) {
        APInt o(DL.getIndexSizeInBits(GEP->getPointerAddressSpace()), 0);
        if (GEP->getPointerOperand() != cur.first || !GEP->accumulateConstantOffset(DL, o)) { ok = false; break; }
        work.push_back({GEP, cur.second + o.getSExtValue()});
        continue;
      }
      if (auto *II = dyn_cast<IntrinsicInst>(U)) if (II->isLifetimeStartOrEnd() || isa<DbgInfoIntrinsic>(II)) continue;
      ok = false;
      break;
    }
  }
  if (ok && work.empty() && only && onlyOff == off && only->getParent() == &AI->getFunction()->getEntryBlock()) {
    const Value *v = only->getValueOperand();
    if (auto *A = dyn_cast<Argument>(v))
      if (DL.getTypeStoreSize(v->getType()) == DL.getTypeStoreSize(L->getType()) && v->getType() == L->getType()) res = (int)A->getArgNo();
  }
  return paramCopies[key] = res;
}

// An analysed function that only reads memory (stores only into its own stack slots, calls only side-effect free
// library functions) and has one return of a value.
bool Analyzer::getterLike(const Function *F) {
  auto it = getterCache.find(F);
  if (it != getterCache.end()) return it->second;
  getterCache[F] = false;  // (recursion)
  bool ok = !F->isDeclaration() && !F->isInterposable() && !F->getReturnType()->isVoidTy() && !F->isVarArg();
  unsigned rets = 0;
  for (const BasicBlock &B : *F) {
    if (!ok) break;
    for (const Instruction &I : B) {
      if (isa<ReturnInst>(I)) { ++rets; continue; }
      if (auto *S = dyn_cast<StoreInst>(&I)) { if (S->isVolatile() || !isa<AllocaInst>(S->getPointerOperand()->stripInBoundsOffsets())) { ok = false; break; } continue; }
      if (auto *Ld = dyn_cast<LoadInst>(&I)) { if (Ld->isVolatile() || Ld->isAtomic()) { ok = false; break; } continue; }
      if (auto *C = dyn_cast<CallBase>(&I)) {
        auto *G = dyn_cast<Function>(C->getCalledOperand()->stripPointerCasts());
        bool fine = G && ((G->isIntrinsic() && !C->mayWriteToMemory()) || isa<DbgInfoIntrinsic>(C) ||
                          (G->isDeclaration() && (comparisonName(G->getName().str()) || pureName(G->getName().str()))) ||
                          (!G->isDeclaration() && getterLike(G)));
        if (!fine) { ok = false; break; }
        continue;
      }
      if (I.mayWriteToMemory() || isa<InvokeInst>(I)) { ok = false; break; }
    }
  }
  ok &= rets == 1;
  return getterCache[F] = ok;
}

// replaces every placeholder of a formal parameter in k by f(n); empty if f has no text for one of them
static std::string substArgs(const std::string &k, const std::function<std::string(unsigned)> &f) {
  std::string out;
  for (size_t i = 0; i < k.size();) {
    if (k[i] != '\x01') { out.push_back(k[i++]); continue; }
    size_t j = k.find('\x01', i + 1);
    if (j == std::string::npos) return "";
    std::string a = f((unsigned)std::stoul(k.substr(i + 1, j - i - 1)));
    if (a.empty()) return "";
    out += a;
    i = j + 1;
  }
  return out;
}

std::string Analyzer::exprKey(FuncInfo *fi, const BasicBlock *tester, const Value *X, bool &scoped, unsigned depth) {
  while (auto *C = dyn_cast<CastInst>(X)) X = C->getOperand(0);
  if (auto *CI = dyn_cast<ConstantInt>(X)) return CI->getBitWidth() <= 64 ? "#" + std::to_string(CI->getSExtValue()) : std::string();
  if (isa<ConstantPointerNull>(X)) return "#0";
  if (isa<Constant>(X)) { std::string t; if (constText(X, t)) return "s:" + t; return "c:" + ptrText(X->stripPointerCasts()); }
  if (auto *A = dyn_cast<Argument>(X)) return argText(A->getArgNo());
  if (auto *XI = dyn_cast<Instruction>(X)) if (recomputedAt(fi, tester, XI)) return "";
  if (auto *L = dyn_cast<LoadInst>(X)) {
    const Value *P = L->getPointerOperand();
    APInt off(DL.getIndexSizeInBits(L->getPointerAddressSpace()), 0);
    const Value *base = P->stripAndAccumulateConstantOffsets(DL, off, true);
    // a global is named as the memory cell pathCond names an exactly known tested load
    if (auto *G = dyn_cast<GlobalVariable>(base)) return "m:" + std::to_string(objFor(O_GLOBAL, G, 0)) + ":" + std::to_string(off.getSExtValue());
    if (auto *AI = dyn_cast<AllocaInst>(base)) {
      int an = L->getType()->isSized() ? paramCopy(AI, off.getSExtValue(), L) : -1;
      if (an >= 0) return argText((unsigned)an);
    }
    scoped = true;
    if (isa<AllocaInst>(base)) return "a:" + ptrText(base) + ":" + std::to_string(off.getSExtValue());
    if (depth < 4 && base != P) { std::string b = exprKey(fi, tester, base, scoped, depth + 1); if (!b.empty()) return "ld(" + b + "+" + std::to_string(off.getSExtValue()) + ")"; }
    return "v:" + ptrText(X);
  }
  if (depth < 4) {
    if (auto *BO = dyn_cast<BinaryOperator>(X)) {
      std::string a = exprKey(fi, tester, BO->getOperand(0), scoped, depth + 1), b = exprKey(fi, tester, BO->getOperand(1), scoped, depth + 1);
      if (a.empty() || b.empty()) return "";
      return "(" + std::to_string(BO->getOpcode()) + " " + a + "," + b + ")";
    }
    if (auto *IC = dyn_cast<ICmpInst>(X)) {
      std::string a = exprKey(fi, tester, IC->getOperand(0), scoped, depth + 1), b = exprKey(fi, tester, IC->getOperand(1), scoped, depth + 1);
      if (a.empty() || b.empty()) return "";
      CmpInst::Predicate p = IC->getPredicate();
      if (b < a) { std::swap(a, b); p = CmpInst::getSwappedPredicate(p); }  // a < b is b > a
      return "(i" + std::to_string((int)p) + " " + a + "," + b + ")";
    }
    if (auto *CB = dyn_cast<CallBase>(X)) {
      auto *F = dyn_cast<Function>(CB->getCalledOperand()->stripPointerCasts());
      if (F && F->isDeclaration() && (comparisonName(F->getName().str()) || stableQueryName(F->getName().str())) && CB->arg_size() <= 3) {
        std::string k = F->getName().str() + "(";
        for (const Use &U : CB->args()) { std::string a = exprKey(fi, tester, U.get(), scoped, depth + 1); if (a.empty()) return ""; k += a + ","; }
        return k + ")";
      }
      if (F && !F->isDeclaration() && depth < 3 && getterLike(F)) {
        // the returned expression of the callee, over its parameters (= this call's arguments) and memory
        const ReturnInst *R = nullptr;
        for (const BasicBlock &B : *F) if (auto *RI = dyn_cast<ReturnInst>(B.getTerminator())) R = RI;
        bool gsc = false;
        std::string k = R && R->getReturnValue() ? exprKey(info(F), R->getParent(), R->getReturnValue(), gsc, depth + 1) : std::string();
        if (!k.empty() && !gsc) {
          bool asc = false;
          std::string r = substArgs(k, [&](unsigned n) -> std::string { return n < CB->arg_size() ? exprKey(fi, tester, CB->getArgOperand(n), asc, depth + 1) : std::string(); });
          if (!r.empty()) { scoped |= asc; return "f(" + r + ")"; }
        }
      }
    }
  }
  scoped = true;
  return "v:" + ptrText(X);
}

// The facts that taking the edge X -> D puts on the values X's terminator tests (added to out; facts on the
// same key are met).
void Analyzer::edgeConstraint(FuncInfo *fi, const BasicBlock *X, const BasicBlock *D, std::vector<Fact> &out) {
  const BasicBlock *tester = X;
  auto recomputed = [&](const Instruction *I) { return recomputedAt(fi, tester, I); };
  std::function<std::string(const Value *, bool &, unsigned)> exprKeyL = [&](const Value *V, bool &scoped, unsigned depth) { return exprKey(fi, tester, V, scoped, depth); };
  auto valueKey = [&](const Value *V, bool &scoped) -> std::string {
    scoped = false;
    return exprKeyL(V, scoped, 0);
  };
  auto selfKey = [&](const Value *V) -> std::string {
    if (isa<Constant>(V)) return "";
    if (auto *A = dyn_cast<Argument>(V)) return argText(A->getArgNo());
    if (auto *VI = dyn_cast<Instruction>(V)) if (recomputed(VI)) return "";
    return "v:" + ptrText(V);
  };
  auto add = [&](const std::string &key0, bool scoped, Cons c, const Value *tested = nullptr, const std::string &dom = std::string()) {
    c.norm();
    if (!c.any() || key0.empty() || key0[0] == '#') return;  // no key, or a test of a constant
    std::string key = dom + key0;
    const Value *ptr = nullptr;
    if (tested && key0[0] != '\x01') {  // (a parameter copy is named by the parameter)
      while (auto *C = dyn_cast<CastInst>(tested)) tested = C->getOperand(0);
      if (auto *L = dyn_cast<LoadInst>(tested)) ptr = L->getPointerOperand();
    }
    for (auto &t : out) if (t.key == key) { t.c = Cons::meet(t.c, c); return; }
    out.push_back(Fact{key, scoped, c, ptr, dom});
  };
  // The unsigned view of a tested integer operand: its own bit width and the casts between it and the
  // key's base value (a zero- and a sign-extended copy of one value are different unsigned values).
  auto udom = [&](const Value *X0) -> std::string {
    if (!X0->getType()->isIntegerTy() || X0->getType()->getIntegerBitWidth() > 64) return std::string();
    std::string d = "u" + std::to_string(X0->getType()->getIntegerBitWidth());
    for (const Value *V = X0; auto *C = dyn_cast<CastInst>(V); V = C->getOperand(0)) d += "." + std::to_string(C->getOpcode()) + "/" + std::to_string(C->getSrcTy()->isIntegerTy() ? C->getSrcTy()->getIntegerBitWidth() : 0);
    return d + ":";
  };
  const Instruction *T = X->getTerminator();
  if (auto *Br = dyn_cast_or_null<BranchInst>(T)) {
    if (!Br->isConditional() || Br->getSuccessor(0) == Br->getSuccessor(1)) return;
    bool truth = Br->getSuccessor(0) == D;
    const Value *V = Br->getCondition();
    for (;;) {
      // !x, and a boolean widened to int and tested again ((int)(a == b) != 0)
      auto *BO = dyn_cast<BinaryOperator>(V);
      if (BO && BO->getOpcode() == Instruction::Xor && isa<ConstantInt>(BO->getOperand(1)) && cast<ConstantInt>(BO->getOperand(1))->isOne()) { V = BO->getOperand(0); truth = !truth; continue; }
      auto *IC0 = dyn_cast<ICmpInst>(V);
      if (IC0 && IC0->isEquality() && isa<ConstantInt>(IC0->getOperand(1)) && cast<ConstantInt>(IC0->getOperand(1))->isZero()) {
        const Value *In = IC0->getOperand(0);
        while (auto *Z = dyn_cast<ZExtInst>(In)) In = Z->getOperand(0);
        if (In != IC0->getOperand(0) && In->getType()->isIntegerTy(1)) { V = In; if (IC0->getPredicate() == CmpInst::ICMP_EQ) truth = !truth; continue; }
      }
      break;
    }
    bool scoped = true;
    Cons c;
    if (auto *IC = dyn_cast<ICmpInst>(V)) {
      const Value *X0 = IC->getOperand(0), *K = IC->getOperand(1);
      CmpInst::Predicate pred = IC->getPredicate();
      if (isa<Constant>(X0) && !isa<Constant>(K)) { std::swap(X0, K); pred = CmpInst::getSwappedPredicate(pred); }
      if (!(isa<ConstantInt>(K) || isa<ConstantPointerNull>(K)) || (isa<ConstantInt>(K) && cast<ConstantInt>(K)->getBitWidth() > 64)) {
        // comparison of two variables: only its own truth value is known. Canonical form: operands ordered by
        // their text (a < b is b > a) and of a predicate and its inverse the smaller one (a >= b is !(a < b)).
        bool sc = false;
        std::string ka = exprKeyL(X0, sc, 1), kb = exprKeyL(K, sc, 1);
        if (ka.empty() || kb.empty()) return;
        if (kb < ka) { std::swap(ka, kb); pred = CmpInst::getSwappedPredicate(pred); }
        CmpInst::Predicate inv = CmpInst::getInversePredicate(pred);
        if ((int)inv < (int)pred) { pred = inv; truth = !truth; }
        if (truth) c.out.push_back(0); else { c.hasIn = true; c.in.push_back(0); }
        add("(i" + std::to_string((int)pred) + " " + ka + "," + kb + ")", sc, c);
        return;
      }
      int64_t k = isa<ConstantInt>(K) ? cast<ConstantInt>(K)->getSExtValue() : 0;
      if (!truth) pred = CmpInst::getInversePredicate(pred);
      // the same outcome in the unsigned domain of the operand (equalities hold in both domains)
      if (isa<ConstantInt>(K)) {
        std::string ud = udom(X0);
        unsigned w = X0->getType()->isIntegerTy() ? X0->getType()->getIntegerBitWidth() : 0;
        if (!ud.empty() && w >= 1 && w <= 64) {
          uint64_t u = cast<ConstantInt>(K)->getZExtValue();
          uint64_t umax = w == 64 ? ~0ull : ((1ull << w) - 1);
          Cons uc;
          bool ok = true;
          switch (pred) {
          case CmpInst::ICMP_EQ: uc.hasIn = true; uc.in.push_back(umap(u)); break;
          case CmpInst::ICMP_NE: uc.out.push_back(umap(u)); break;
          case CmpInst::ICMP_UGT: if (u >= umax) ok = false; else { uc.lo = umap(u + 1); uc.hi = umap(umax); } break;
          case CmpInst::ICMP_UGE: uc.lo = umap(u); uc.hi = umap(umax); break;
          case CmpInst::ICMP_ULT: if (u == 0) ok = false; else { uc.lo = umap(0); uc.hi = umap(u - 1); } break;
          case CmpInst::ICMP_ULE: uc.lo = umap(0); uc.hi = umap(u); break;
          default: ok = false; break;
          }
          if (ok) { bool usc = true; std::string ukey = valueKey(X0, usc); add(ukey, usc, uc, X0, ud); }
        }
      }
      switch (pred) {
      case CmpInst::ICMP_EQ: c.hasIn = true; c.in.push_back(k); break;
      case CmpInst::ICMP_NE: c.out.push_back(k); break;
      case CmpInst::ICMP_SLT: if (k == INT64_MIN) return; c.hi = k - 1; break;
      case CmpInst::ICMP_SLE: c.hi = k; break;
      case CmpInst::ICMP_SGT: if (k == INT64_MAX) return; c.lo = k + 1; break;
      case CmpInst::ICMP_SGE: c.lo = k; break;
      case CmpInst::ICMP_ULT: if (k <= 0) return; c.lo = 0; c.hi = k - 1; break;
      case CmpInst::ICMP_ULE: if (k < 0) return; c.lo = 0; c.hi = k; break;
      default: return;  // unsigned lower bounds are not ranges of the signed value
      }
      std::string key = valueKey(X0, scoped);
      add(key, scoped, c, X0);
      // x compared with a string literal: equal to it / different from it
      const Value *X1 = X0;
      while (auto *C = dyn_cast<CastInst>(X1)) X1 = C->getOperand(0);
      auto *SC = dyn_cast<CallBase>(X1);
      auto *SF = SC ? dyn_cast<Function>(SC->getCalledOperand()->stripPointerCasts()) : nullptr;
      if (SF && SF->isDeclaration() && SC->arg_size() == 2 && k == 0 && (pred == CmpInst::ICMP_EQ || pred == CmpInst::ICMP_NE) && !recomputed(SC)) {
        int cls = stringEqualityName(SF->getName().str());
        std::string lit;
        for (unsigned li = 0; cls && li < 2; ++li) {
          if (!constText(SC->getArgOperand(li), lit)) continue;
          bool sc2 = false;
          std::string other = exprKeyL(SC->getArgOperand(1 - li), sc2, 1);
          if (other.empty() || other[0] == 's') break;
          if (cls == 2) { std::string low; size_t p0 = 0; while (p0 < lit.size()) { size_t q = lit.find('.', p0); unsigned long ch = std::stoul(lit.substr(p0, q - p0)); if (ch >= 'A' && ch <= 'Z') ch += 32; low += std::to_string(ch) + "."; p0 = q + 1; } lit = low; }
          auto ins = litIds.insert({lit, (int64_t)litIds.size()});
          Cons e;
          if (pred == CmpInst::ICMP_EQ) { e.hasIn = true; e.in.push_back(ins.first->second); } else e.out.push_back(ins.first->second);
          add("streq" + std::to_string(cls) + ":" + other, sc2, e);
          break;
        }
      }
    } else {
      // truth value of V: a bool held in an i8 is 0 or 1, anything else is keyed by itself
      const Value *X0 = V;
      if (auto *Tr = dyn_cast<TruncInst>(V)) if (Tr->getOperand(0)->getType()->isIntegerTy(8)) X0 = Tr->getOperand(0);
      if (truth) c.out.push_back(0); else { c.hasIn = true; c.in.push_back(0); }
      std::string key = X0 == V ? selfKey(V) : valueKey(X0, scoped);
      if (X0 == V && !key.empty() && key[0] == '\x01') scoped = false;
      add(key, scoped, c, X0);
    }
  } else if (auto *Sw = dyn_cast_or_null<SwitchInst>(T)) {
    if (Sw->getCondition()->getType()->getIntegerBitWidth() > 64) return;
    Cons c;
    if (Sw->getDefaultDest() == D) {
      for (auto &cs : Sw->cases()) if (cs.getCaseSuccessor() != D) c.out.push_back(cs.getCaseValue()->getSExtValue());
    } else {
      c.hasIn = true;
      for (auto &cs : Sw->cases()) if (cs.getCaseSuccessor() == D) c.in.push_back(cs.getCaseValue()->getSExtValue());
    }
    bool scoped = true;
    std::string key = valueKey(Sw->getCondition(), scoped);
    add(key, scoped, c, Sw->getCondition());
    // the case values in the unsigned domain of the condition
    std::string ud = udom(Sw->getCondition());
    if (!ud.empty()) {
      Cons uc;
      if (Sw->getDefaultDest() == D) {
        for (auto &cs : Sw->cases()) if (cs.getCaseSuccessor() != D) uc.out.push_back(umap(cs.getCaseValue()->getZExtValue()));
      } else {
        uc.hasIn = true;
        for (auto &cs : Sw->cases()) if (cs.getCaseSuccessor() == D) uc.in.push_back(umap(cs.getCaseValue()->getZExtValue()));
      }
      bool usc = true;
      std::string ukey = valueKey(Sw->getCondition(), usc);
      add(ukey, usc, uc, Sw->getCondition(), ud);
    }
  }
}

// Facts about tested values that hold at B: for every branch edge (X -> D) that dominates B (D
// dominates B and every other predecessor of D is dominated by D), the constraint that taking
// this edge puts on the value X tests. Values are keyed by the SSA value, or by the global /
// stack slot a tested load reads (assumed unchanged between two tests of it).
const std::vector<Fact> &Analyzer::edgeFacts(FuncInfo *fi, const BasicBlock *B) {
  auto it = fi->pcx.find(B);
  if (it != fi->pcx.end()) return it->second;
  std::vector<Fact> out;
  auto *node = fi->DT->getNode(const_cast<BasicBlock *>(B));
  for (; node && node->getBlock(); node = node->getIDom()) {
    const BasicBlock *D = node->getBlock();
    SmallVector<const BasicBlock *, 4> preds(pred_begin(D), pred_end(D));
    for (const BasicBlock *X : preds) {
      bool only = true;
      for (const BasicBlock *P : preds) if (P != X && !(fi->DT->getNode(const_cast<BasicBlock *>(P)) && fi->DT->dominates(D, P))) { only = false; break; }
      if (!only) continue;
      edgeConstraint(fi, X, D, out);
    }
  }
  return fi->pcx[B] = out;
}

// The text of SSA value V of frame q (at block `at`) as pathCond names it: a load of an exactly known memory
// cell by the cell, parameters by the actual arguments of the calling frames, scoped text with its context.
std::string Analyzer::valueKeyIn(Frame *q, const Value *V, const BasicBlock *at, unsigned depth) {
  if (depth > 8) return "";
  while (auto *C = dyn_cast<CastInst>(V)) V = C->getOperand(0);
  if (auto *L = dyn_cast<LoadInst>(V)) {
    AV pv = eval(*q, L->getPointerOperand());
    PT cell;
    APInt off(DL.getIndexSizeInBits(L->getPointerAddressSpace()), 0);
    auto *AI = dyn_cast<AllocaInst>(L->getPointerOperand()->stripAndAccumulateConstantOffsets(DL, off, true));
    bool copy = AI && L->getType()->isSized() && paramCopy(AI, off.getSExtValue(), L) >= 0;
    if (!copy && exactPT(pv, cell) && !pv.mayNull && strongObj(cell.obj)) return "m:" + std::to_string(cell.obj) + ":" + std::to_string(cell.off);
  }
  bool sc = false;
  std::string k = exprKey(q->fi, at, V, sc, 0);
  if (k.empty()) return "";
  k = resolveArgs(q, k, depth);
  if (k.empty()) return "";
  if (sc) k += "@" + std::to_string(q->ctx);
  return k;
}

// Replaces the placeholders of formal parameters in key k of frame p by the text of the actual arguments at the
// frame's call site (in the calling frame), or - in a root frame, or when the argument has no text - by the
// parameter itself, scoped by the frame's context.
std::string Analyzer::resolveArgs(Frame *p, const std::string &k, unsigned depth) {
  if (k.find('\x01') == std::string::npos) return k;
  auto *CB = p->site ? dyn_cast<CallBase>(p->site) : nullptr;
  return substArgs(k, [&](unsigned n) -> std::string {
    std::string a;
    if (CB && p->parent && n < CB->arg_size() && n < p->fi->F->arg_size()) a = valueKeyIn(p->parent, CB->getArgOperand(n), p->site->getParent(), depth + 1);
    if (a.empty() && n < p->fi->F->arg_size()) a = "v:" + ptrText(p->fi->F->getArg(n)) + "@" + std::to_string(p->ctx);
    return a;
  });
}

// The key of fact t in frame p (see pathCond).
std::string Analyzer::factKey(Frame *p, const Fact &t) {
  std::string key = t.key;
  bool scoped = t.scoped;
  if (t.ptr) {
    // the tested value is read from one exactly known memory cell: name the cell (the same flag is
    // then recognised through a pointer in a callee and by its own name in the caller)
    AV pv = eval(*p, t.ptr);
    PT cell;
    if (exactPT(pv, cell) && !pv.mayNull && strongObj(cell.obj)) return t.dom + "m:" + std::to_string(cell.obj) + ":" + std::to_string(cell.off);
  }
  // a test of a formal parameter (possibly cast): the actual argument, with the casts of the argument in the
  // unsigned domain's description
  std::string key0 = key.substr(t.dom.size());
  if (key0.size() > 2 && key0[0] == '\x01' && key0.find('\x01', 1) == key0.size() - 1) {
    unsigned n = (unsigned)std::stoul(key0.substr(1, key0.size() - 2));
    auto *CB = p->site ? dyn_cast<CallBase>(p->site) : nullptr;
    if (CB && p->parent && n < CB->arg_size() && n < p->fi->F->arg_size()) {
      const Value *a = CB->getArgOperand(n);
      std::string dom = t.dom;
      if (!dom.empty()) {
        dom.pop_back();  // ':'
        for (const Value *V = a; auto *C = dyn_cast<CastInst>(V); V = C->getOperand(0))
          dom += "." + std::to_string(C->getOpcode()) + "/" + std::to_string(C->getSrcTy()->isIntegerTy() ? C->getSrcTy()->getIntegerBitWidth() : 0);
        dom += ":";
      }
      std::string ak = valueKeyIn(p->parent, a, p->site->getParent(), 0);
      if (!ak.empty() && ak[0] == '#') return "";  // a constant argument: the test is decided in this context
      if (!ak.empty()) return dom + ak;
    }
  }
  key = resolveArgs(p, key, 0);
  if (key.empty()) return "";
  if (scoped) key += "@" + std::to_string(p->ctx);
  return key;
}

std::map<std::string, Cons> Analyzer::pathCond(Frame &fr, const BasicBlock *B) {
  std::map<std::string, Cons> out;
  const BasicBlock *blk = B;
  for (Frame *p = &fr; p; p = p->parent) {
    for (const Fact &t : edgeFacts(p->fi, blk)) {
      std::string key = factKey(p, t);
      if (key.empty()) continue;
      auto o = out.find(key);
      if (o == out.end()) out[key] = t.c; else o->second = Cons::meet(o->second, t.c);
    }
    if (!p->site) break;
    blk = p->site->getParent();
  }
  return out;
}

// (d) over a disjunction: in the use's function or a calling frame, every edge into the block of the use (of the
// call leading to it) comes with facts - those dominating the edge's source, the edge's own test, and those of the
// other frames - that contradict the facts at the input (a use under `x == 0 || x == 1`, the input under x > 1).
bool Analyzer::correlatedByPreds(Frame &fr, const BasicBlock *B, uint32_t lid) {
  auto ck = std::make_tuple(lid, fr.ctx, B);
  auto cit = predCache.find(ck);
  if (cit != predCache.end()) return cit->second;
  const std::map<std::string, Cons> &pc = labels[lid].pc;
  auto contradicts = [&](const std::map<std::string, Cons> &h) {
    for (auto &kv : pc) { auto x = h.find(kv.first); if (x != h.end() && Cons::meet(kv.second, x->second).empty()) return true; }
    return false;
  };
  auto addFact = [&](std::map<std::string, Cons> &m, Frame *p, const Fact &t) {
    std::string key = factKey(p, t);
    if (key.empty()) return;
    auto o = m.find(key);
    if (o == m.end()) m[key] = t.c; else o->second = Cons::meet(o->second, t.c);
  };
  std::vector<std::pair<Frame *, const BasicBlock *>> levels;
  {
    const BasicBlock *blk = B;
    for (Frame *p = &fr; p; p = p->parent) {
      levels.push_back({p, blk});
      if (!p->site) break;
      blk = p->site->getParent();
    }
  }
  bool r = false;
  for (size_t j = 0; j < levels.size() && !r; ++j) {
    Frame *p = levels[j].first;
    const BasicBlock *blk = levels[j].second;
    SmallVector<const BasicBlock *, 4> preds;
    for (const BasicBlock *P : predecessors(blk)) if (std::find(preds.begin(), preds.end(), P) == preds.end()) preds.push_back(P);
    if (preds.size() < 2 || preds.size() > 8) continue;
    std::map<std::string, Cons> rest;
    for (size_t i = 0; i < levels.size(); ++i)
      if (i != j) for (const Fact &t : edgeFacts(levels[i].first->fi, levels[i].second)) addFact(rest, levels[i].first, t);
    bool all = true;
    for (const BasicBlock *P : preds) {
      std::map<std::string, Cons> h = rest;
      for (const Fact &t : edgeFacts(p->fi, P)) addFact(h, p, t);
      std::vector<Fact> e;
      edgeConstraint(p->fi, P, blk, e);
      for (const Fact &t : e) addFact(h, p, t);
      if (!contradicts(h)) { all = false; break; }
    }
    r = all;
  }
  return predCache[ck] = r;
}

// A condition that only tests for a line end / the string end / the string length does not
// describe a neutralisation: comparing a character with NUL, CR or LF, the result of a
// search for CR/LF with null, or a strlen result with a constant.
bool Analyzer::benignCond(Frame &fr, const Value *cond, unsigned depth) {
  if (depth > 6) return false;
  if (isa<ConstantInt>(cond)) return true;
  // a value that was selected under a content-dependent condition (a flag) is the outcome of that test
  if (!isa<Constant>(cond) && eval(fr, cond).foundBad) return false;
  // a tested load must read a character of the input itself, not a variable that was set depending on it
  auto inputChar = [&](const LoadInst *L) {
    if (eval(fr, L->getPointerOperand()).foundBad) return false;
    AV v = eval(fr, L);
    for (uint32_t m : v.marks) { bool data = false; for (const TL &t : v.taint) data |= t.id == m; if (!data) return false; }
    return true;
  };
  if (auto *P = dyn_cast<PHINode>(cond)) {  // short-circuit && / ||
    for (const Use &U : P->incoming_values()) if (!benignCond(fr, U.get(), depth + 1)) return false;
    return true;
  }
  if (auto *Sel = dyn_cast<SelectInst>(cond)) return benignCond(fr, Sel->getTrueValue(), depth + 1) && benignCond(fr, Sel->getFalseValue(), depth + 1) && benignCond(fr, Sel->getCondition(), depth + 1);
  if (auto *BO = dyn_cast<BinaryOperator>(cond)) {
    // logical combination of two conditions (not a bit test of a character)
    if (BO->getType()->isIntegerTy(1) && (BO->getOpcode() == Instruction::Xor || BO->getOpcode() == Instruction::And || BO->getOpcode() == Instruction::Or))
      return benignCond(fr, BO->getOperand(0), depth + 1) && benignCond(fr, BO->getOperand(1), depth + 1);
    return false;
  }
  if (auto *C = dyn_cast<CastInst>(cond)) {
    // truth value of a character / of a search result used directly as a condition
    const Value *X = C->getOperand(0);
    if (isa<LoadInst>(X) && X->getType()->isIntegerTy() && X->getType()->getIntegerBitWidth() <= 32) return inputChar(cast<LoadInst>(X));
    return benignCond(fr, X, depth + 1);
  }
  auto *IC = dyn_cast<ICmpInst>(cond);
  if (!IC) return false;
  const Value *X = IC->getOperand(0), *K = IC->getOperand(1);
  if (isa<Constant>(X) && !isa<Constant>(K)) std::swap(X, K);
  auto lengthCall = [](const Value *V) {
    auto *CB = dyn_cast<CallBase>(V);
    if (!CB) return false;
    auto *F = dyn_cast<Function>(CB->getCalledOperand()->stripPointerCasts());
    if (!F) return false;
    StringRef n = F->getName();
    return n == "strlen" || n == "wcslen" || n == "strnlen" || n == "wcsnlen" || n == "lstrlenA" || n == "lstrlenW";
  };
  // A bound test: both sides are constants, string lengths, values independent of the input, or
  // pure counters (an SSA value built only from constants and +/- constant steps of itself, not
  // selected under a content test) - the latter depend on the input only through the number of
  // iterations of a loop that ends at the string end, i.e. through its length.
  if (X->getType()->isIntegerTy()) {
    std::function<bool(const Value *, SmallPtrSet<const Value *, 8> &, unsigned)> counter = [&](const Value *V, SmallPtrSet<const Value *, 8> &seen, unsigned d) -> bool {
      while (auto *C = dyn_cast<CastInst>(V)) V = C->getOperand(0);
      if (isa<ConstantInt>(V) || lengthCall(V)) return true;
      if (d > 8) return false;
      if (auto *P = dyn_cast<PHINode>(V)) {
        if (!seen.insert(P).second) return true;
        for (const Use &U : P->incoming_values()) if (!counter(U.get(), seen, d + 1)) return false;
        return true;
      }
      if (auto *BO = dyn_cast<BinaryOperator>(V))
        if ((BO->getOpcode() == Instruction::Add || BO->getOpcode() == Instruction::Sub) && isa<ConstantInt>(BO->getOperand(1)))
          return counter(BO->getOperand(0), seen, d + 1);
      return false;
    };
    auto lengthLike = [&](const Value *V) {
      while (auto *C = dyn_cast<CastInst>(V)) V = C->getOperand(0);
      if (isa<ConstantInt>(V) || lengthCall(V)) return true;
      if (isa<Constant>(V)) return false;
      AV v = eval(fr, V);
      if (v.foundBad || !v.taint.empty()) return false;
      if (v.marks.empty()) return true;
      SmallPtrSet<const Value *, 8> seen;
      return (isa<PHINode>(V) || isa<BinaryOperator>(V)) && counter(V, seen, 0);
    };
    if (lengthLike(X) && lengthLike(K)) return true;
  }
  if (isa<ConstantPointerNull>(K)) {
    AV x = eval(fr, X);
    return x.isPtr() && !x.foundBad;
  }
  auto *CI = dyn_cast<ConstantInt>(K);
  if (!CI) return false;
  while (auto *C = dyn_cast<CastInst>(X)) X = C->getOperand(0);
  if (auto *L = dyn_cast<LoadInst>(X)) {
    if (!L->getType()->isIntegerTy() || L->getType()->getIntegerBitWidth() > 32) return false;
    int64_t k = CI->getSExtValue();
    return (k == 0 || k == 10 || k == 13) && inputChar(L);
  }
  if (lengthCall(X)) return true;
  if (auto *GC = dyn_cast<CallBase>(X)) {
    // a character obtained directly from a getc-style input call, compared with EOF, NUL, CR or LF
    auto *F = dyn_cast<Function>(GC->getCalledOperand()->stripPointerCasts());
    int64_t k = CI->getSExtValue();
    if (F && F->isDeclaration() && (k == 0 || k == 10 || k == 13 || k == -1)) {
      StringRef n = F->getName();
      if (n == "getchar" || n == "fgetc" || n == "getc" || n == "fgetwc" || n == "getwc" || n == "_IO_getc" || n == "getwchar") return true;
    }
  }
  if (auto *BO = dyn_cast<BinaryOperator>(X)) {
    if (BO->getOpcode() == Instruction::Add || BO->getOpcode() == Instruction::Sub) {
      const Value *a = BO->getOperand(0), *b = BO->getOperand(1);
      while (auto *C = dyn_cast<CastInst>(a)) a = C->getOperand(0);
      while (auto *C = dyn_cast<CastInst>(b)) b = C->getOperand(0);
      if ((lengthCall(a) && isa<ConstantInt>(b)) || (lengthCall(b) && isa<ConstantInt>(a))) return true;
    }
  }
  return false;
}

Marks Analyzer::ctlOf(Frame &fr, const BasicBlock *B, bool local, bool strict) {
  Marks m;
  if (!local) { m = strict ? fr.inheritedStrict : fr.inherited; marksJoin(m, fr.dyn); }
  auto it = fr.fi->cd.find(B);
  if (it != fr.fi->cd.end()) for (const BasicBlock *X : it->second) {
    auto c = fr.condMarks.find(X);
    if (c == fr.condMarks.end()) continue;
    if (strict) { auto s = fr.condStrict.find(X); if (s == fr.condStrict.end() || !s->second) continue; }
    marksJoin(m, c->second);
  }
  return m;
}

// Labels of conditions that definitely depend on the input and decide whether B runs. domOnly:
// only conditions that are evaluated on every path to B (a "check before use").
Marks Analyzer::defOf(Frame &fr, const BasicBlock *B, bool local, bool domOnly, bool strict) {
  Marks m;
  if (!local) {
    if (domOnly) {
      m = strict ? fr.inheritedGuardStrict : fr.inheritedGuard;
      for (auto &kv : fr.dynAt) if (kv.first != B && fr.fi->DT->dominates(kv.first, B)) marksJoin(m, kv.second);
    } else { m = fr.inheritedDctl; marksJoin(m, fr.dynDef); }
  }
  auto &table = domOnly ? fr.fi->cdDom : fr.fi->cd;
  auto it = table.find(B);
  if (it != table.end()) for (const BasicBlock *X : it->second) {
    auto c = fr.condDM.find(X);
    if (c == fr.condDM.end()) continue;
    if (strict) { auto s = fr.condStrict.find(X); if (s == fr.condStrict.end() || !s->second) continue; }
    marksJoin(m, c->second);
  }
  return m;
}

void Analyzer::notifyUsers(Frame &fr, const Value *V) {
  FixCtx *fx = fr.fix;
  if (!fx) return;
  for (const User *U : V->users()) {
    auto *UI = dyn_cast<Instruction>(U);
    if (!UI || UI->getFunction() != fr.fi->F) continue;
    if (auto *P = dyn_cast<PHINode>(UI)) {
      bool changed = false;
      AV nv = fr.env[fr.fi->idx[P]];
      auto in = fx->in.find(P->getParent());
      const Marks none;
      const Marks &cr = in != fx->in.end() ? in->second.created : none;
      for (unsigned i = 0; i < P->getNumIncomingValues(); ++i) {
        if (P->getIncomingValue(i) != V || !fx->edges.count({P->getIncomingBlock(i), P->getParent()})) continue;
        AV inc = phiIncoming(fr, *P, P->getIncomingBlock(i));
        AV j = avJoined(nv, inc);
        flagValueJoin(j, nv, inc, cr, cr);
        if (!(j == nv)) { nv = std::move(j); changed = true; }
      }
      if (changed) { setVal(fr, P, nv); fx->wl.insert({fr.fi->rpo[P->getParent()], P->getParent()}); }
      continue;
    }
    const BasicBlock *UB = UI->getParent();
    if (!fx->in.count(UB)) continue;
    if (UB == fr.curBB) { auto *VI = dyn_cast<Instruction>(V); if (VI && VI->getParent() == UB && !isa<PHINode>(VI)) continue; }
    fx->wl.insert({fr.fi->rpo[UB], UB});
  }
}

void Analyzer::setVal(Frame &fr, const Value *V, AV v) {
  AV &slot = fr.env[fr.fi->idx[V]];
  if (slot == v) return;
  slot = std::move(v);
  notifyUsers(fr, V);
}

AV Analyzer::phiIncoming(Frame &fr, const PHINode &P, const BasicBlock *pred) {
  AV v = eval(fr, P.getIncomingValueForBlock(pred));
  marksJoin(v.marks, ctlOf(fr, pred, true));
  marksJoin(v.dm, defOf(fr, pred, true, false, false));
  { auto dc = fr.condDM.find(pred); if (dc != fr.condDM.end()) marksJoin(v.dm, dc->second); }
  bool strict = !ctlOf(fr, pred, true, true).empty();
  auto c = fr.condMarks.find(pred);
  if (c != fr.condMarks.end()) {
    marksJoin(v.marks, c->second);
    auto s = fr.condStrict.find(pred);
    if (!c->second.empty() && s != fr.condStrict.end() && s->second) strict = true;
  }
  if (strict && v.k != AV::Agg) v.foundBad = true;  // which value arrives was decided by the input's contents
  return v;
}

// Value of a load that its block's terminator tests, on the paths of every live label view alternative.
void Analyzer::stashLoad(Frame &fr, State &S, const LoadInst &L) {
  auto &slot = fr.lstash[&L];
  slot.clear();
  if (S.since.empty() || !L.getType()->isSized()) return;
  AV pv = eval(fr, L.getPointerOperand());
  PT cell;
  if (!exactPT(pv, cell) || !strongObj(cell.obj)) return;
  uint64_t size = DL.getTypeStoreSize(L.getType());
  if (size > 8) return;
  for (auto &kv : S.since)
    for (auto &ap : kv.second.alts) {
      AV v = viewValue(*ap, cell.obj, cell.off, (unsigned)size);
      if (decisive(v)) slot.push_back(std::make_tuple(kv.first, ap->gen, v));
    }
}

// The value of V on the paths of the view alternative E of label lab, at instruction `at` of frame fr (Top
// without alternatives: not known): a pseudo cell of this activation (the result of a call, recorded when the
// callee returned; a returned phi, recorded on the edge into its block), a load of an exactly known cell
// (stashed when it ran, or with no write since) evaluated in the view, casts of such values and their
// comparisons with constants; otherwise the value the analysis has on every path, when it decides a test.
AV Analyzer::altValue(Frame &fr, uint32_t lab, const LabelMem &E, const Value *V, const Instruction *at, unsigned depth) {
  if (auto *C = dyn_cast<Constant>(V)) { AV c = evalConst(C); return decisive(c) ? bare(c) : AV::top(); }
  if (depth > 6) return AV::top();
  if (int pid = pseudoFind(fr.ctx, V)) {
    auto w = E.wr.find(pseudoKey(pid));
    if (w != E.wr.end() && !w->second.second) return w->second.first;
  }
  if (auto *L = dyn_cast<LoadInst>(V)) {
    if (at && L->getParent() == at->getParent() && L->getType()->isSized() && !L->isVolatile()) {
      auto st = fr.lstash.find(L);
      if (st != fr.lstash.end()) {
        AV r;
        for (auto &e : st->second) if (std::get<0>(e) == lab && std::get<1>(e) == E.gen) avJoin(r, std::get<2>(e));
        if (decisive(r)) return bare(r);
      }
      bool clean = true;
      for (const Instruction *I = L->getNextNode(); I && I != at; I = I->getNextNode())
        if (I->mayWriteToMemory()) { clean = false; break; }
      uint64_t size = DL.getTypeStoreSize(L->getType());
      AV pv = eval(fr, L->getPointerOperand());
      PT cell;
      if (clean && size <= 8 && exactPT(pv, cell) && strongObj(cell.obj) && !pv.mayNull) {
        AV r = viewValue(E, cell.obj, cell.off, (unsigned)size);
        if (L->getType()->isIntegerTy(1)) { SmallVector<int64_t, 8> v; if (avIntAlts(r, v)) { for (int64_t &x : v) x &= 1; avSetInts(r, v); } else r = AV::top(); }
        if (decisive(r)) return r;
      }
    }
  } else if (auto *CI = dyn_cast<CastInst>(V)) {
    if ((isa<ZExtInst>(CI) || isa<SExtInst>(CI) || isa<TruncInst>(CI)) && CI->getSrcTy()->isIntegerTy() && CI->getDestTy()->isIntegerTy()) {
      unsigned sw = CI->getSrcTy()->getIntegerBitWidth(), dw = CI->getDestTy()->getIntegerBitWidth();
      if (sw <= 64 && dw <= 64) {
        AV a = altValue(fr, lab, E, CI->getOperand(0), at, depth + 1);
        SmallVector<int64_t, 8> v;
        if (avIntAlts(a, v)) {
          for (int64_t &x : v) {
            APInt X(sw, (uint64_t)x, true);
            APInt Y = isa<TruncInst>(CI) ? X.trunc(dw) : isa<ZExtInst>(CI) ? X.zext(dw) : X.sext(dw);
            x = dw == 1 ? (int64_t)Y.getZExtValue() : Y.getSExtValue();
          }
          AV r;
          avSetInts(r, v);
          if (decisive(r)) return r;
        }
      }
    } else if (isa<BitCastInst>(CI) && CI->getSrcTy()->isPointerTy()) {
      AV a = altValue(fr, lab, E, CI->getOperand(0), at, depth + 1);
      if (decisive(a)) return a;
    }
  } else if (auto *IC = dyn_cast<ICmpInst>(V)) {
    const Value *X = IC->getOperand(0), *K = IC->getOperand(1);
    CmpInst::Predicate p = IC->getPredicate();
    if (isa<Constant>(X) && !isa<Constant>(K)) { std::swap(X, K); p = CmpInst::getSwappedPredicate(p); }
    Type *T = X->getType();
    unsigned w = T->isPointerTy() ? 64 : T->isIntegerTy() ? T->getIntegerBitWidth() : 0;
    if (w && w <= 64 && (isa<ConstantInt>(K) || isa<ConstantPointerNull>(K))) {
      APInt k = isa<ConstantInt>(K) ? cast<ConstantInt>(K)->getValue() : APInt(w, 0);
      AV a = altValue(fr, lab, E, X, at, depth + 1);
      SmallVector<int64_t, 8> v, res;
      if (avIntAlts(a, v)) { for (int64_t x : v) res.push_back(foldICmp(p, APInt(w, (uint64_t)x, true), k)); }
      else if (a.isPtr() && decisive(a) && IC->isEquality() && k.isNullValue()) res.push_back(p == CmpInst::ICMP_NE);
      if (!res.empty()) { AV r; avSetInts(r, res); return r; }
    }
  }
  AV m = eval(fr, V);
  return decisive(m) ? bare(m) : AV::top();
}

// Values a label view alternative can decide (see altValue): loads, pseudo cells, casts and comparisons of them.
bool Analyzer::viewTestable(Frame &fr, const Value *X, const BasicBlock *B, unsigned depth) {
  if (depth > 6) return false;
  if (pseudoFind(fr.ctx, X)) return true;
  if (auto *L = dyn_cast<LoadInst>(X)) return L->getParent() == B;
  if (auto *C = dyn_cast<CastInst>(X)) return viewTestable(fr, C->getOperand(0), B, depth + 1);
  if (auto *IC = dyn_cast<ICmpInst>(X)) {
    if (isa<Constant>(IC->getOperand(1))) return viewTestable(fr, IC->getOperand(0), B, depth + 1);
    if (isa<Constant>(IC->getOperand(0))) return viewTestable(fr, IC->getOperand(1), B, depth + 1);
  }
  return false;
}

// The alternatives of a label view that cannot take the edge pred -> succ: the edge tests a value (a flag
// loaded from memory, the result of a call, see altValue) whose value on all of their paths fails the test.
bool Analyzer::killViews(Frame &fr, const BasicBlock *pred, const BasicBlock *succ, const State &S, State &out) {
  if (S.since.empty()) return false;
  EdgeTest t;
  if (!decodeEdge(pred, succ, t)) return false;
  const Value *X = t.base;
  if (!viewTestable(fr, X, pred, 0)) return false;
  Type *T = X->getType();
  unsigned w = T->isIntegerTy() ? T->getIntegerBitWidth() : T->isPointerTy() ? 64 : 0;
  if (!w || w > 64) return false;
  const Instruction *at = pred->getTerminator();
  bool any = false;
  for (auto &kv : S.since) {
    const LabelView &V = kv.second;
    SmallVector<unsigned, 4> drop;
    for (unsigned i = 0; i < V.alts.size(); ++i) {
      AV v = altValue(fr, kv.first, *V.alts[i], X, at, 0);
      SmallVector<int64_t, 8> vals;
      bool fails;
      if (avIntAlts(v, vals)) {
        fails = true;
        for (int64_t x : vals) if (testHolds(t, Cand{true, false, APInt(w, (uint64_t)x, true)})) { fails = false; break; }
      } else if (v.isPtr() && decisive(v)) fails = !testHolds(t, Cand{false, true, APInt()});
      else fails = false;
      if (fails) drop.push_back(i);
    }
    if (drop.empty()) continue;
    if (!any) { out = S; any = true; }
    LabelView &W = out.since[kv.first];
    for (auto i = drop.rbegin(); i != drop.rend(); ++i) W.alts.erase(W.alts.begin() + *i);
  }
  return any;
}

// Records, on the edge pred -> succ, the incoming value of each returned phi of succ in every view alternative.
void Analyzer::recordPhis(Frame &fr, const BasicBlock *pred, const BasicBlock *succ, State &S) {
  SmallVector<std::pair<int, const Value *>, 2> ps;
  for (const PHINode &P : succ->phis()) if (fr.fi->watched.count(&P)) ps.push_back({pseudoId(fr.ctx, &P), P.getIncomingValueForBlock(pred)});
  if (ps.empty()) return;
  const Instruction *at = pred->getTerminator();
  for (auto &kv : S.since) {
    LabelView &LV = kv.second;
    if (LV.dead()) continue;
    for (unsigned i = 0; i < LV.alts.size(); ++i) {
      SmallVector<AV, 2> vals;
      for (auto &p : ps) vals.push_back(altValue(fr, kv.first, *LV.alts[i], p.second, at, 0));
      for (unsigned j = 0; j < ps.size(); ++j) setPseudo(LV, i, ps[j].first, vals[j]);
    }
    canonView(LV);
  }
}

// At a return: the returned value of every view alternative becomes the pseudo cell of the call site in the
// caller's activation, and the pseudo cells of this activation end.
void Analyzer::viewsAtReturn(Frame &fr, State &S, const BasicBlock *B) {
  auto *R = dyn_cast<ReturnInst>(B->getTerminator());
  int pid = (R && R->getReturnValue() && fr.wantResult) ? pseudoId(fr.parent->ctx, fr.site) : 0;
  for (auto &kv : S.since) {
    LabelView &LV = kv.second;
    if (LV.dead()) continue;
    for (unsigned i = 0; i < LV.alts.size(); ++i) {
      if (pid) setPseudo(LV, i, pid, altValue(fr, kv.first, *LV.alts[i], R->getReturnValue(), R, 0));
      bool has = false;
      for (auto &w : LV.alts[i]->wr) { if (std::get<0>(w.first) >= 0) break; if (pseudoCtx[-std::get<0>(w.first) - 1] == fr.ctx) { has = true; break; } }
      if (!has) continue;
      LabelMem &M = own(LV.alts[i]);
      for (auto it = M.wr.begin(); it != M.wr.end() && std::get<0>(it->first) < 0;) {
        if (pseudoCtx[-std::get<0>(it->first) - 1] == fr.ctx) it = M.wr.erase(it); else ++it;
      }
    }
    canonView(LV);
  }
}

// A load whose value a branch in another block tests: its value in every view alternative becomes a pseudo cell.
void Analyzer::recordLoad(Frame &fr, State &S, const LoadInst &L) {
  int pid = pseudoId(fr.ctx, &L);
  AV pv = eval(fr, L.getPointerOperand());
  PT cell;
  bool ok = L.getType()->isSized() && !L.isVolatile() && exactPT(pv, cell) && strongObj(cell.obj) && !pv.mayNull;
  uint64_t size = ok ? DL.getTypeStoreSize(L.getType()) : 0;
  ok &= size > 0 && size <= 8;
  // the value the analysis has on every path (the load's result): recording it would add nothing
  AV all = bare(eval(fr, &L));
  for (auto &kv : S.since) {
    LabelView &LV = kv.second;
    if (LV.dead()) continue;
    bool any = false;
    for (unsigned i = 0; i < LV.alts.size(); ++i) {
      AV v = ok ? viewValue(*LV.alts[i], cell.obj, cell.off, (unsigned)size) : AV::top();
      if (L.getType()->isIntegerTy(1)) { SmallVector<int64_t, 8> x; if (avIntAlts(v, x)) { for (int64_t &y : x) y &= 1; avSetInts(v, x); } else v = AV::top(); }
      if (decisive(v) && sameValue(v, all)) v = AV::top();
      if (!decisive(v) && !LV.alts[i]->wr.count(pseudoKey(pid))) continue;
      setPseudo(LV, i, pid, v);
      any = true;
    }
    if (any) canonView(LV);
  }
}

// A call site starts a new value of its result: the pseudo cell recorded at its last execution is forgotten.
void Analyzer::forgetPseudo(Frame &fr, State &S, const Value *V) {
  int pid = pseudoFind(fr.ctx, V);
  if (!pid) return;
  for (auto &kv : S.since) {
    LabelView &LV = kv.second;
    bool any = false;
    for (unsigned i = 0; i < LV.alts.size(); ++i)
      if (LV.alts[i]->wr.count(pseudoKey(pid))) { own(LV.alts[i]).wr.erase(pseudoKey(pid)); any = true; }
    if (any) canonView(LV);
  }
}

// In the fixpoint phase, the exit test X of a loop L whose scalar-evolution exit count at X is a constant EC: when the
// fixpoint phase began inside L in iteration j (back edges taken since the path-exact phase entered L), and the
// fixpoint phase has not entered L from outside, every later execution of X is in iteration j or later (j + 1 if X
// already ran in iteration j); if that is at least EC, X takes its exit there (iteration EC) - the loop variable's
// slot, which also holds the value of the path-exact iterations, would otherwise let the fixpoint run an iteration
// the loop does not have.
bool Analyzer::countedExit(Frame &fr, const BasicBlock *B, SmallVectorImpl<const BasicBlock *> &succs) {
  if (!fr.switchB) return false;
  loopFacts(fr.fi);
  if (fr.fi->exitAfter.empty()) return false;
  for (const Loop *L = fr.fi->LI->getLoopFor(B); L; L = L->getParentLoop()) {
    auto e = fr.fi->exitAfter.find({L, B});
    if (e == fr.fi->exitAfter.end()) continue;
    if (!L->contains(fr.switchB)) continue;
    const BasicBlock *H = L->getHeader();
    bool reentered = false;
    for (const BasicBlock *P : predecessors(H)) if (!L->contains(P) && fr.fix->edges.count({P, H})) reentered = true;
    if (reentered) continue;
    auto it = fr.p1iter.find(L);
    auto hl = fr.p1last.find(H);
    if (it == fr.p1iter.end() || hl == fr.p1last.end()) continue;
    auto bl = fr.p1last.find(B);
    int64_t lower = it->second + ((bl != fr.p1last.end() && bl->second >= hl->second) ? 1 : 0);
    if (lower < e->second) continue;
    SmallVector<const BasicBlock *, 2> out;
    for (const BasicBlock *S : succs) if (!L->contains(S)) out.push_back(S);
    if (out.empty()) continue;
    succs.assign(out.begin(), out.end());
    return true;
  }
  return false;
}

void Analyzer::arrive(Frame &fr, const BasicBlock *pred, const BasicBlock *succ, const State &S0) {
  State tmp;
  const State *Sp = &S0;
  if (pred && killViews(fr, pred, succ, S0, tmp)) Sp = &tmp;
  if (pred && !Sp->created.empty()) {
    // certain reachability: on the failure edge of the input call's own success test the input event did not
    // happen; on the failure edge of an allocation / open the path is not followed (the claim assumes success)
    bool alloc = false;
    if (const CallBase *fc = failureEdge(fr.ctx, pred, succ, alloc)) {
      if (Sp != &tmp) { tmp = S0; Sp = &tmp; }
      if (alloc) { tmp.created.clear(); tmp.fresh.clear(); }
      else for (uint32_t l : Marks(tmp.fresh)) if (labels[l].src == fc) { marksRemove(tmp.fresh, l); marksRemove(tmp.created, l); }
    }
  }
  if (pred && fr.wantResult && !Sp->since.empty() && fr.fi->watchedBlocks.count(succ)) {
    if (Sp != &tmp) { tmp = S0; Sp = &tmp; }
    recordPhis(fr, pred, succ, tmp);
  }
  const State &S = *Sp;
  FixCtx *fx = fr.fix;
  bool changed = false;
  auto it = fx->in.find(succ);
  Marks before;
  if (it == fx->in.end()) { fx->in[succ] = S; changed = true; }
  else { before = it->second.created; if (getenv("LEESA_DBG_SP")) errs() << "join at " << succ->getName() << " " << where(succ->getFirstNonPHI()) << " from " << pred->getName() << " a.created " << it->second.created.size() << " b.created " << S.created.size() << "\n"; changed |= joinState(it->second, S); }
  if (fx->edges.insert({pred, succ}).second) changed = true;  // a new incoming edge (see countedExit)
  for (const PHINode &P : succ->phis()) {
    AV old = fr.env[fr.fi->idx[&P]];
    AV inc = phiIncoming(fr, P, pred);
    AV nv = avJoined(old, inc);
    flagValueJoin(nv, old, inc, before, S.created);
    if (!(nv == old)) { setVal(fr, &P, nv); changed = true; }
  }
  if (changed) fx->wl.insert({fr.fi->rpo[succ], succ});
}

// A label that an instruction executed under a condition on that very input removed or put in
// doubt stays in doubt at later merges: the path that skips the instruction is the path on which
// the input passed the program's own test.
void Analyzer::stickyAfter(Frame &fr, const State &before, State &S) {
  for (auto &kv : before.m) {
    const TSet &was = kv.second->taint;
    if (was.empty()) continue;
    auto it = S.m.find(kv.first);
    const ObjState *now = it == S.m.end() ? defaultState(kv.first).get() : it->second.get();
    if (now == kv.second.get() || now->taint == was) continue;
    TSet fixed = now->taint;
    bool changed = false;
    for (const TL &b : was) {
      if (!marksHas(fr.ctl, b.id)) continue;
      auto f = std::find_if(fixed.begin(), fixed.end(), [&](const TL &t) { return t.id == b.id; });
      if (f == fixed.end()) { TL k = b; k.why |= W_OVERWRITE | W_STICKY; tsAdd(fixed, k); changed = true; }
      else if (f->why != 0 && f->why != b.why && !(f->why & W_STICKY)) { f->why |= W_STICKY; changed = true; }
    }
    if (changed) mut(S, kv.first).taint = fixed;
  }
}

// Executes the instructions of B on S. Returns false if the path ends inside the block.
bool Analyzer::execBlock(Frame &fr, State &S, const BasicBlock *B, SmallVectorImpl<const BasicBlock *> &succs, bool &isRet, AV &retVal) {
  fr.curBB = B;
  fr.ctl = ctlOf(fr, B, false);
  fr.ctlStrict = ctlOf(fr, B, false, true);
  fr.guard = defOf(fr, B, false, true, false);
  fr.guardStrict = defOf(fr, B, false, true, true);
  fr.dctl = defOf(fr, B, false, false, false);
  isRet = false;
  for (const Instruction &I : *B) {
    if (isa<PHINode>(I)) continue;
    if (!tick()) return false;
    if (I.isTerminator() && !isa<InvokeInst>(I) && !isa<CallBrInst>(I)) break;
    bool dead = false;
    bool watch = !fr.ctl.empty() && !isa<LoadInst>(I) && (isa<StoreInst>(I) || isa<CallBase>(I) || isa<AtomicCmpXchgInst>(I) || isa<AtomicRMWInst>(I));
    State before;
    if (watch) before = S;
    const Instruction *savedI = recI;
    auto savedTouched = std::move(touched);
    touched.clear();
    recI = &I;
    AV v = execInst(fr, S, I, dead);
    bool stop = aborted || dead;
    if (!justCreated.empty()) { if (stop) justCreated.clear(); else createViews(S); }
    if (!stop && isa<LoadInst>(I) && fr.fi->testedLoads.count(&I)) stashLoad(fr, S, cast<LoadInst>(I));
    if (!stop && isa<LoadInst>(I) && !S.since.empty() && fr.fi->remoteLoads.count(&I)) recordLoad(fr, S, cast<LoadInst>(I));
    if (!stop && watch) stickyAfter(fr, before, S);
    if (!stop) noteTouched(S);
    recI = savedI;
    touched = std::move(savedTouched);
    if (stop) return false;
    if (!I.getType()->isVoidTy()) setVal(fr, &I, v.isBot() ? AV::top() : v);
  }
  const Instruction *T = B->getTerminator();
  if (!T) return false;
  auto setCond = [&](const AV &c, const Value *condV, bool otherValues = false) {
    Marks m = c.marks;
    marksJoin(m, tsIds(c.taint));
    Marks &slot = fr.condMarks[B];
    bool changed = marksJoin(slot, m);
    Marks d = c.dm;
    marksJoin(d, tsIds(c.taint));
    Marks &dslot = fr.condDM[B];
    if (!(dslot == d)) { dslot = d; changed = true; }
    // (positions of W_GUARD are taken from the use's own control dependences when a record is made)
    if (!m.empty() && (otherValues || !benignCond(fr, condV))) {
      for (uint32_t id : m) noteSan(id, W_CHECKED, T);
      bool &st = fr.condStrict[B];
      if (!st) { st = true; changed = true; }
      // the path crosses a test of these inputs: every later use of them is "checked", on both outcomes and
      // whether or not the use is control dependent on the branch (the failure arm may call a function that
      // does not return, or the test may have been made on one of several paths only)
      marksJoin(S.checked, m);
    }
    if (changed && fr.fix) {
      for (auto &kv : fr.fix->in) {
        auto cd = fr.fi->cd.find(kv.first);
        if (cd != fr.fi->cd.end() && std::find(cd->second.begin(), cd->second.end(), B) != cd->second.end()) fr.fix->wl.insert({fr.fi->rpo[kv.first], kv.first});
      }
    }
  };
  if (auto *R = dyn_cast<ReturnInst>(T)) {
    isRet = true;
    retVal = R->getReturnValue() ? eval(fr, R->getReturnValue()) : AV();
    return true;
  }
  if (auto *Br = dyn_cast<BranchInst>(T)) {
    if (Br->isUnconditional()) { succs.push_back(Br->getSuccessor(0)); return true; }
    AV c = eval(fr, Br->getCondition());
    setCond(c, Br->getCondition());
    if (c.isInt()) succs.push_back(Br->getSuccessor((c.iv & 1) ? 0 : 1));
    else { succs.push_back(Br->getSuccessor(0)); if (Br->getSuccessor(1) != Br->getSuccessor(0)) succs.push_back(Br->getSuccessor(1)); }
    if (succs.size() > 1 && fr.fix) countedExit(fr, B, succs);
    { auto &seen = brSeen[{fr.ctx, B}]; for (const BasicBlock *X : succs) if (std::find(seen.begin(), seen.end(), X) == seen.end()) seen.push_back(X); }
    return true;
  }
  if (auto *Sw = dyn_cast<SwitchInst>(T)) {
    AV c = eval(fr, Sw->getCondition());
    // a switch on an input character is a line-end / string-end test only if every case value is NUL, CR or LF
    bool other = false;
    for (auto &cs : Sw->cases()) { int64_t k = cs.getCaseValue()->getBitWidth() <= 64 ? cs.getCaseValue()->getSExtValue() : -1; other |= !(k == 0 || k == 10 || k == 13); }
    setCond(c, Sw->getCondition(), other);
    if (c.isInt()) {
      const BasicBlock *dst = Sw->getDefaultDest();
      for (auto &cs : Sw->cases()) if (cs.getCaseValue()->getSExtValue() == c.iv) { dst = cs.getCaseSuccessor(); break; }
      succs.push_back(dst);
    } else for (unsigned i = 0; i < Sw->getNumSuccessors(); ++i) if (std::find(succs.begin(), succs.end(), Sw->getSuccessor(i)) == succs.end()) succs.push_back(Sw->getSuccessor(i));
    if (succs.size() > 1 && fr.fix) countedExit(fr, B, succs);
    { auto &seen = brSeen[{fr.ctx, B}]; for (const BasicBlock *X : succs) if (std::find(seen.begin(), seen.end(), X) == seen.end()) seen.push_back(X); }
    return true;
  }
  if (auto *Inv = dyn_cast<InvokeInst>(T)) { succs.push_back(Inv->getNormalDest()); return true; }  // unwind edges are not followed
  if (isa<UnreachableInst>(T) || isa<ResumeInst>(T)) return false;
  for (unsigned i = 0; i < T->getNumSuccessors(); ++i) if (std::find(succs.begin(), succs.end(), T->getSuccessor(i)) == succs.end()) succs.push_back(T->getSuccessor(i));
  return !succs.empty();
}

Ret Analyzer::analyze(const Function *F, int ctx, ArrayRef<AV> args, State &S, Frame *parent, const Instruction *site, Frame *caller) {
  FuncInfo *fi = info(F);
  visited.insert(F);
  ctxRan.insert(ctx);
  Frame fr;
  fr.fi = fi;
  fr.ctx = ctx;
  fr.env.resize(fi->n);
  fr.parent = parent;
  fr.site = site;
  fr.wantResult = site && parent && parent->fi->resultCalls.count(site);
  if (caller) {
    fr.inherited = caller->ctl; fr.inheritedStrict = caller->ctlStrict;
    fr.inheritedGuard = caller->guard; fr.inheritedGuardStrict = caller->guardStrict;
    fr.inheritedDctl = caller->dctl;
  }
  unsigned i = 0;
  for (const Argument &A : F->args()) { fr.env[fi->idx[&A]] = i < args.size() ? (args[i].isBot() ? AV::top() : args[i]) : AV::top(); ++i; }
  for (; i < args.size(); ++i) fr.varargs.push_back(args[i]);
  fr.args.assign(args.begin(), args.end());
  for (const AllocaInst *A : fi->allocas) {
    auto it = objIndex.find(std::make_tuple((int)O_ALLOCA, (const Value *)A, ctx));
    if (it != objIndex.end()) { S.m.erase(it->second); viewsDirty(S, it->second); }
  }
  frames.push_back(&fr);
  stack.push_back(F);
  Ret ret;
  State retState;
  auto doRet = [&](State &St, const AV &v0, const BasicBlock *B) {
    if (!St.since.empty()) viewsAtReturn(fr, St, B);
    Marks local = defOf(fr, B, true, false, false);
    Marks before = ret.returns ? retState.created : Marks();
    if (!ret.returns) retState = St; else joinState(retState, St);
    marksJoin(ret.guardDef, local);
    bool first = !ret.returns;
    ret.returns = true;
    AV v = v0;
    marksJoin(v.marks, ctlOf(fr, B, true));
    if (!v.isBot() && v.k != AV::Agg && !ctlOf(fr, B, true, true).empty()) v.foundBad = true;  // which return ran was decided by a test of the input
    if (!v.isBot()) marksJoin(v.dm, local);
    if (first) avJoin(ret.val, v);
    else { AV j = avJoined(ret.val, v); flagValueJoin(j, ret.val, v, before, St.created); ret.val = std::move(j); }
    marksJoin(ret.guard, ctlOf(fr, B, true));
  };
  // phase 1: path-exact execution while every branch condition is a constant
  FixCtx fx;
  DenseMap<const BasicBlock *, unsigned> visits;
  const BasicBlock *curB = &F->getEntryBlock(), *pred = nullptr;
  State St = std::move(S);
  uint64_t seq = 0;
  while (curB && !aborted) {
    if (++visits[curB] > opt.detVisits) {
      fr.fix = &fx;
      fr.switchB = pred;
      arrive(fr, pred, curB, St);
      break;
    }
    fr.p1last[curB] = ++seq;
    if (const Loop *L = fi->LI->getLoopFor(curB))
      if (L->getHeader() == curB) { if (pred && L->contains(pred)) ++fr.p1iter[L]; else fr.p1iter[L] = 0; }
    if (pred) {
      if (fr.wantResult && !St.since.empty() && fi->watchedBlocks.count(curB)) recordPhis(fr, pred, curB, St);
      SmallVector<std::pair<const PHINode *, AV>, 4> vals;
      for (const PHINode &P : curB->phis()) vals.push_back({&P, phiIncoming(fr, P, pred)});
      for (auto &pv : vals) setVal(fr, pv.first, pv.second);
    }
    SmallVector<const BasicBlock *, 2> succs;
    bool isRet = false;
    AV rv;
    if (!execBlock(fr, St, curB, succs, isRet, rv)) break;
    if (isRet) { doRet(St, rv, curB); break; }
    if (succs.size() == 1) { pred = curB; curB = succs[0]; continue; }
    fr.fix = &fx;
    fr.switchB = curB;
    for (const BasicBlock *X : succs) arrive(fr, curB, X, St);
    break;
  }
  // phase 2: fixpoint over the remaining control flow
  unsigned rounds = 0;
  while (fr.fix && !fx.wl.empty() && !aborted) {
    auto top = *fx.wl.begin();
    fx.wl.erase(fx.wl.begin());
    const BasicBlock *B = top.second;
    if (++rounds > 200000) { aborted = true; break; }
    State Sb = fx.in[B];
    SmallVector<const BasicBlock *, 2> succs;
    bool isRet = false;
    AV rv;
    if (!execBlock(fr, Sb, B, succs, isRet, rv)) continue;
    if (isRet) { doRet(Sb, rv, B); continue; }
    for (const BasicBlock *X : succs) arrive(fr, B, X, Sb);
  }
  marksJoin(ret.guard, fr.dyn);
  if (ret.returns) marksJoin(ret.guardDef, fr.dynDef);
  {
    bool exact = !fr.fix && ret.returns && !aborted;
    auto e = ctxExact.find(ctx);
    if (e == ctxExact.end()) ctxExact[ctx] = exact; else e->second = e->second && exact;
  }
  stack.pop_back();
  frames.pop_back();
  S = std::move(retState);
  return ret;
}

// ------------------------------------------------------------------ driver

void Analyzer::runRoot(const Function *F, bool isMain) {
  // LEESA_OPEN_PROGRAM (set by the harness for one translation unit of a larger program): code of other units
  // (constructors, other entry points) may have changed the externally visible globals before main runs
  mainRoot = isMain;
  openProgram = getenv("LEESA_OPEN_PROGRAM") != nullptr;
  for (auto &d : defaults) d.reset();
  steps = 0;
  aborted = false;
  cur.clear();
  frames.clear();
  stack.clear();
  State S;
  int ctx = ctxFor(-1, F);
  SmallVector<AV, 4> args;
  for (const Argument &A : F->args()) {
    if (A.getType()->isPointerTy()) { AV p = AV::ptr(objFor(O_PARAM, &A, ctx), UNK); p.unk = true; args.push_back(p); }
    else args.push_back(AV::top());
  }
  analyze(F, ctx, args, S, nullptr, nullptr, nullptr);
  ++rootsRun;
  if (aborted) ++rootsAborted;
  totalSteps += steps;
  auto take = [&](Finding &f) {
    if (aborted) {
      if (f.must) { f.must = false; f.detail["not_established"] = whyList(W_BUDGET); }
    } else if (f.must && !f.crLabs.empty()) crApply(f);
    auto key = std::make_tuple(f.file, f.line, f.san ? f.kind + "\x01sanitized" : f.kind);
    auto it = out.find(key);
    if (it == out.end() || (f.must && !it->second.must)) out[key] = std::move(f);
  };
  for (auto &kv : cur) for (Finding &f : kv.second) take(f);
  cur.clear();
}

void Analyzer::run() {
  started = std::chrono::steady_clock::now();
  for (const DICompileUnit *CU : M.debug_compile_units()) {
    if (!CU->getFile()) continue;
    SmallString<256> path;
    if (!sys::path::is_absolute(CU->getFilename())) path = CU->getDirectory();
    sys::path::append(path, CU->getFilename());
    sys::path::remove_dots(path, true);
    primaryFiles.insert(path.str().str());
  }
  // direct call graph facts: which functions can reach an input API / a sink
  auto isSource = [](StringRef n) {
    static const std::set<std::string> s = {"recv", "recvfrom", "fgets", "fgetws", "fgets_unlocked", "gets", "gets_s", "_getws", "read", "_read", "pread", "pread64",
      "fread", "fread_unlocked", "ReadFile", "ReadConsoleA", "ReadConsoleW", "getenv", "_wgetenv", "secure_getenv", "__secure_getenv", "GetEnvironmentVariableA",
      "GetEnvironmentVariableW", "getline", "getdelim", "__getdelim", "getchar", "fgetc", "getc", "fgetwc", "getwc", "_IO_getc", "getwchar", "scanf", "fscanf", "wscanf",
      "fwscanf", "__isoc99_scanf", "__isoc99_fscanf", "__isoc99_wscanf", "__isoc99_fwscanf"};
    return s.count(n.str()) != 0;
  };
  auto isConstSink = [](StringRef n) {
    return n == "LoadLibraryA" || n == "LoadLibraryW" || n == "LoadLibraryExA" || n == "LoadLibraryExW" || n == "system" || n == "_wsystem" || n == "popen" || n == "_popen" ||
           n == "_wpopen" || n.startswith("execlp") || n.startswith("execvp") || n.startswith("_execlp") || n.startswith("_execvp") || n.startswith("_spawnlp") || n.startswith("_spawnvp") ||
           n.startswith("_wexeclp") || n.startswith("_wexecvp") || n.startswith("_wspawnlp") || n.startswith("_wspawnvp") || n == "posix_spawnp";
  };
  auto isSink = [&](StringRef n) { std::string s = n.str(); return sinkApi(s) || fmtApi(s) || cxxStreamOpen(s); };
  DenseMap<const Function *, unsigned> flags;  // 1 source, 2 sink, 4 constant-rule sink, 8 indirect call
  DenseMap<const Function *, SmallVector<const Function *, 4>> callees;
  DenseSet<const Function *> called, addressTaken;
  for (const Function &F : M) {
    if (F.isDeclaration()) continue;
    unsigned fl = 0;
    for (const BasicBlock &B : F) for (const Instruction &I : B) {
      auto *CB = dyn_cast<CallBase>(&I);
      if (!CB) continue;
      auto *C = dyn_cast<Function>(CB->getCalledOperand()->stripPointerCasts());
      if (!C) { fl |= 8; continue; }
      if (C->isDeclaration()) { StringRef n = C->getName(); if (isSource(n)) fl |= 1; if (isSink(n)) fl |= 2; if (isConstSink(n)) fl |= 4; }
      else { callees[&F].push_back(C); called.insert(C); }
    }
    flags[&F] = fl;
    for (const Use &U : F.uses()) {
      auto *CB = dyn_cast<CallBase>(U.getUser());
      if (!CB || !CB->isCallee(&U)) { addressTaken.insert(&F); break; }
    }
  }
  bool anyIndirect = false;
  for (auto &kv : flags) anyIndirect |= (kv.second & 8) != 0;
  for (bool changed = true; changed;) {
    changed = false;
    for (auto &kv : callees) for (const Function *C : kv.second) {
      unsigned add = flags[C] & 7 & ~flags[kv.first];
      if (add) { flags[kv.first] |= add; changed = true; }
    }
  }
  unsigned reachableIndirect = 0;
  for (const Function *F : addressTaken) reachableIndirect |= flags[F] & 7;
  auto interesting = [&](const Function *F) {
    unsigned fl = flags[F];
    if (fl & 8) fl |= reachableIndirect;
    return ((fl & 1) && (fl & 2)) || (fl & 4);
  };
  std::vector<const Function *> roots;
  const Function *mainF = M.getFunction("main");
  if (!mainF) mainF = M.getFunction("wmain");
  if (mainF && mainF->isDeclaration()) mainF = nullptr;
  if (mainF) roots.push_back(mainF);
  for (const Function &F : M) if (!F.isDeclaration() && &F != mainF && !called.count(&F)) roots.push_back(&F);
  for (const Function &F : M) if (!F.isDeclaration() && &F != mainF && called.count(&F)) roots.push_back(&F);
  for (const Function *F : roots) {
    if (visited.count(F) && F != mainF) continue;
    if (!interesting(F)) continue;
    if (totalSteps > opt.moduleSteps) break;
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count();
    if (el > opt.seconds) break;
    runRoot(F, F == mainF);
  }
}

void Analyzer::emit(raw_ostream &os) {
  for (auto &kv : out) {
    Finding &f = kv.second;
    if (f.san) {
      // a sanitizer record is moot where the same flow is established in another calling context
      auto m = out.find(std::make_tuple(f.file, f.line, f.kind));
      if (m != out.end() && m->second.must) continue;
    }
    json::Object o{{"file", f.file}, {"line", (int64_t)f.line}, {"kind", f.kind}, {"tier", f.san ? "sanitized" : f.must ? "must" : "potential"}, {"detail", std::move(f.detail)}};
    os << json::Value(std::move(o)) << "\n";
  }
  if (opt.stats) errs() << "roots=" << rootsRun << " aborted=" << rootsAborted << " steps=" << totalSteps << " objects=" << objs.size() << "\n";
}

}  // namespace

int main(int argc, char **argv) {
  if (argc < 2) { errs() << "usage: typed-injection <module.bc> [--steps N] [--depth N] [--seconds N] [--stats]\n"; return 2; }
  Options o;
  for (int i = 2; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--stats") o.stats = true;
    else if (a == "--steps" && i + 1 < argc) o.steps = strtoull(argv[++i], nullptr, 10);
    else if (a == "--module-steps" && i + 1 < argc) o.moduleSteps = strtoull(argv[++i], nullptr, 10);
    else if (a == "--depth" && i + 1 < argc) o.depth = (unsigned)strtoul(argv[++i], nullptr, 10);
    else if (a == "--seconds" && i + 1 < argc) o.seconds = strtod(argv[++i], nullptr);
    else { errs() << "unknown option " << a << "\n"; return 2; }
  }
  LLVMContext C;
  SMDiagnostic err;
  std::unique_ptr<Module> M = parseIRFile(argv[1], err, C);
  if (!M) { err.print(argv[0], errs()); return 1; }
  Analyzer A(*M, o);
  A.run();
  A.emit(outs());
  return 0;
}
