// Abstract domain of the typed injection checker (see typed_injection.cpp).
// Values: integer constants, pointer sets (object, byte offset), aggregates, unknown.
// Memory: per-object known bytes (must), stored scalars at known offsets, a weak
// "smash" value for unknown offsets, and the set of input labels whose bytes the
// object may hold.
#ifndef LEESA_TYPED_INJECTION_DOMAIN_H
#define LEESA_TYPED_INJECTION_DOMAIN_H
#include "llvm/ADT/SmallVector.h"
#include <algorithm>
#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <tuple>
#include <vector>

namespace inj {
using llvm::SmallVector;

const int64_t UNK = INT64_MIN;

// Reasons why a label on an object / a flow is not established on a concrete path.
enum Why : uint32_t {
  W_WEAKDST = 1,      // written through a pointer with several possible targets / unknown offset model
  W_ESCAPE = 2,       // buffer was reachable by an unanalysed function after the input
  W_GUARDCOPY = 4,    // copied under a branch whose condition depends on the input bytes
  W_OVERWRITE = 8,    // possibly overwritten / modified after the input
  W_ALIAS = 16,       // a write through an untracked pointer may have changed the buffer
  W_SUMMARY = 32,     // object stands for several run-time objects (heap summary, caller memory)
  W_FMT = 64,         // copied by a formatter whose format is not a known constant
  W_VA = 128,         // copied through a va_list
  W_FOUNDCHAR = 256,  // truncated at a searched character (possible neutralisation)
  W_MULTI = 512,      // sink operand has several possible targets or may be untracked
  W_GUARD = 1024,     // sink is control dependent on a condition derived from the input bytes
  W_BUDGET = 2048,    // analysis budget exhausted before the fixpoint
  W_NOTSHELL = 4096,  // exec-family argument of a program that is not a known command interpreter
  W_ENVNAME = 8192,   // environment variable is not a known search-path variable / name unknown
  W_CONVENTION = 16384,  // standard environment variable used for the purpose its definition gives it
  W_CORRELATED = 32768,  // input and use are guarded by contradictory constraints on the same tested value
  W_CHECKED = 1u << 16,    // a branch whose condition depends on the input's bytes was crossed on some path to here
  W_TRANSFORM = 1u << 17,  // the stored value was computed from input bytes by arithmetic
  W_FILTERED = 1u << 18,   // the input API / conversion accepts only a set of characters chosen by the program
  W_SELECTED = 1u << 19,   // the copied source was selected under a condition on the input (validated-or-default)
  W_ARGPOS = 1u << 20,     // exec argument after the command string of a POSIX shell (a positional parameter)
  W_CUT = 1u << 21,        // a terminator in the constant text before the input ends the string the API reads
  W_POS = 1u << 22,        // the operand's position relative to the input inside the buffer is not known
  W_COUNT = 1u << 23,      // the size / count / precision is chosen among values of which one leaves no room for input
  W_FLAGMEM = 1u << 24,    // a flag in memory set where the input is read rules the use out (see LabelMem)
  W_LOOPSTATE = 1u << 25,  // input and use lie in one loop and only a later iteration could carry the input to the use
  W_SOMEPATH = 1u << 26,   // on some path on which the input was read the bytes were changed / are not where the operand
                           // points (a path merge where the other side lacks or doubts them): not on every continuation
  W_NOCR = 1u << 27,       // certain reachability not established (see crCheck): a continuation from the input may miss the use
  W_STALEPTR = 1u << 28,   // the operand pointer is the initializer of a global that a call the analysis does not follow may have changed
  W_STICKY = 1u << 31,   // the doubt arose under a condition on the input itself: it holds for all paths through the merge
};

struct TL {
  uint32_t id;
  uint32_t why;
  int64_t from;    // byte offset in the object where input bytes may start (a lower bound if prefix == -2)
  int32_t prefix;  // interned bytes [0, from) known when the input arrived, -1 unknown, -2 position not exact
  int64_t end;     // > 0: exclusive upper bound of the byte offsets that may hold this input; 0: one contiguous write
                   // from `from` on that may reach the end of the object; -1: not known (bytes stored at unknown offsets)
  bool conn;       // prefix == -2 only: one string written by a single append / formatter starts at `from` and
                   // contains the input (its position inside that string is not known)
  bool operator==(const TL &o) const { return id == o.id && why == o.why && from == o.from && prefix == o.prefix && end == o.end && conn == o.conn; }
};
typedef SmallVector<TL, 1> TSet;
typedef SmallVector<uint32_t, 2> Marks;

inline bool marksAdd(Marks &a, uint32_t id) {
  auto it = std::lower_bound(a.begin(), a.end(), id);
  if (it != a.end() && *it == id) return false;
  a.insert(it, id);
  return true;
}
inline bool marksJoin(Marks &a, const Marks &b) {
  bool c = false;
  for (uint32_t x : b) c |= marksAdd(a, x);
  return c;
}
inline bool marksHas(const Marks &a, uint32_t id) { return std::binary_search(a.begin(), a.end(), id); }
inline bool marksRemove(Marks &a, uint32_t id) {
  auto it = std::lower_bound(a.begin(), a.end(), id);
  if (it == a.end() || *it != id) return false;
  a.erase(it);
  return true;
}

inline int64_t endJoin(int64_t a, int64_t b) { return (a < 0 || b < 0) ? -1 : (a == 0 || b == 0) ? 0 : std::max(a, b); }

inline TL tlMerge(const TL &x, const TL &y) {
  // existential semantics: a clean entry (established on some path) wins over a doubtful one, unless
  // the doubt is a modification made under a condition on the input (then the unmodified path is
  // the one on which the input passed that condition)
  if (!((x.why | y.why) & (W_STICKY | W_SOMEPATH))) {
    if (x.why == 0 && y.why != 0) return x;
    if (y.why == 0 && x.why != 0) return y;
  }
  TL r = x;
  r.why = x.why | y.why;
  // deterministic choice between two equally valid descriptions
  bool xk = x.prefix >= 0, yk = y.prefix >= 0;
  const TL &pick = (xk != yk) ? (xk ? x : y) : (x.prefix != y.prefix ? (x.prefix < y.prefix ? x : y) : (x.from <= y.from ? x : y));
  r.from = pick.from;
  r.prefix = pick.prefix;
  r.conn = pick.conn;
  r.end = endJoin(x.end, y.end);
  return r;
}
inline bool tsAdd(TSet &a, const TL &t) {
  auto it = std::lower_bound(a.begin(), a.end(), t, [](const TL &p, const TL &q) { return p.id < q.id; });
  if (it != a.end() && it->id == t.id) {
    TL m = tlMerge(*it, t);
    if (m == *it) return false;
    *it = m;
    return true;
  }
  a.insert(it, t);
  return true;
}
inline bool tsJoin(TSet &a, const TSet &b) {
  bool c = false;
  for (const TL &t : b) c |= tsAdd(a, t);
  return c;
}
inline Marks tsIds(const TSet &a) {
  Marks m;
  for (const TL &t : a) m.push_back(t.id);
  return m;
}

struct PT {
  int obj;
  int64_t off;
  bool operator==(const PT &o) const { return obj == o.obj && off == o.off; }
  bool operator<(const PT &o) const { return obj != o.obj ? obj < o.obj : off < o.off; }
};

struct AV {
  enum K : uint8_t { Bot, Int, Ptr, Top, Agg };
  K k = Bot;
  bool mayNull = false;   // Ptr: may also be null
  bool unk = false;       // Ptr: may also be an untracked / stale pointer
  bool foundBad = false;  // position possibly chosen by a content-dependent search other than for CR/LF or the string end
  int64_t iv = 0;
  SmallVector<PT, 1> pts;
  TSet taint;   // input labels whose bytes the scalar carries (explicit data flow)
  Marks marks;  // input labels the value may depend on in any way (data or control)
  Marks dm;     // input labels that count for "checked before use": joined by union as well, because a value that
                // is independent of the input on one path (flag still 0) may simply make the use unreachable there
  std::shared_ptr<std::vector<AV>> agg;
  SmallVector<int64_t, 2> alts;  // Top only: the value is one of these integers (sorted, at most ALTS_MAX); empty: any value

  static AV top() { AV a; a.k = Top; return a; }
  static AV integer(int64_t v) { AV a; a.k = Int; a.iv = v; return a; }
  static AV ptr(int obj, int64_t off) { AV a; a.k = Ptr; a.pts.push_back({obj, off}); return a; }
  bool isBot() const { return k == Bot; }
  bool isInt() const { return k == Int; }
  bool isPtr() const { return k == Ptr; }
  bool isNull() const { return k == Int && iv == 0; }
  bool operator==(const AV &o) const {
    if (k != o.k || mayNull != o.mayNull || unk != o.unk || foundBad != o.foundBad) return false;
    if (k == Int && iv != o.iv) return false;
    if (!(pts == o.pts) || !(taint == o.taint) || !(marks == o.marks) || !(dm == o.dm) || !(alts == o.alts)) return false;
    if (k == Agg) {
      if (!agg || !o.agg) return agg == o.agg;
      if (agg->size() != o.agg->size()) return false;
      for (size_t i = 0; i < agg->size(); ++i) if (!((*agg)[i] == (*o.agg)[i])) return false;
    }
    return true;
  }
  bool operator!=(const AV &o) const { return !(*this == o); }
};

inline void ptsNormalise(SmallVector<PT, 1> &p) {
  std::sort(p.begin(), p.end());
  p.erase(std::unique(p.begin(), p.end()), p.end());
  // widening: many offsets into one object collapse to "some offset"
  SmallVector<PT, 1> out;
  for (size_t i = 0; i < p.size();) {
    size_t j = i;
    bool unk = false;
    while (j < p.size() && p[j].obj == p[i].obj) { unk |= p[j].off == UNK; ++j; }
    if (unk || j - i > 4) out.push_back({p[i].obj, UNK});
    else for (size_t t = i; t < j; ++t) out.push_back(p[t]);
    i = j;
  }
  p = out;
}

const size_t ALTS_MAX = 8;

// The integers an integer-like value may be: a constant, or Top with a bounded set of alternatives.
inline bool avIntAlts(const AV &x, SmallVector<int64_t, 8> &out) {
  if (x.k == AV::Int) { out.push_back(x.iv); return true; }
  if (x.k == AV::Top && !x.alts.empty()) { out.append(x.alts.begin(), x.alts.end()); return true; }
  return false;
}
// a value that is one of the integers in v (sorted, unique): a constant, Top with alternatives, or plain Top
inline void avSetInts(AV &r, SmallVector<int64_t, 8> v) {
  std::sort(v.begin(), v.end());
  v.erase(std::unique(v.begin(), v.end()), v.end());
  r.alts.clear();
  if (v.size() == 1) { r.k = AV::Int; r.iv = v[0]; return; }
  r.k = AV::Top;
  if (!v.empty() && v.size() <= ALTS_MAX) r.alts.append(v.begin(), v.end());
}

inline AV avJoined(const AV &a, const AV &b) {
  if (b.k == AV::Bot) return a;
  if (a.k == AV::Bot) return b;
  AV r;
  if (a.k == AV::Agg && b.k == AV::Agg && a.agg && b.agg && a.agg->size() == b.agg->size()) {
    r.k = AV::Agg;
    r.agg = std::make_shared<std::vector<AV>>();
    for (size_t i = 0; i < a.agg->size(); ++i) r.agg->push_back(avJoined((*a.agg)[i], (*b.agg)[i]));
  } else if (a.k == AV::Int && b.k == AV::Int) {
    if (a.iv == b.iv) { r.k = AV::Int; r.iv = a.iv; }
    else { SmallVector<int64_t, 8> v{a.iv, b.iv}; avSetInts(r, v); }
  } else if ((a.k == AV::Int || a.k == AV::Top) && (b.k == AV::Int || b.k == AV::Top)) {
    SmallVector<int64_t, 8> v;
    if (avIntAlts(a, v) && avIntAlts(b, v)) avSetInts(r, v); else r.k = AV::Top;
  } else if (a.k == AV::Ptr || b.k == AV::Ptr) {
    r.k = AV::Ptr;
    for (const AV *x : {&a, &b}) {
      if (x->k == AV::Ptr) {
        r.pts.append(x->pts.begin(), x->pts.end());
        r.mayNull |= x->mayNull; r.unk |= x->unk;
      } else if (x->k == AV::Int && x->iv == 0) r.mayNull = true;
      else r.unk = true;
    }
    ptsNormalise(r.pts);
  } else r.k = AV::Top;
  r.foundBad = a.foundBad || b.foundBad;
  r.taint = a.taint; tsJoin(r.taint, b.taint);
  r.marks = a.marks; marksJoin(r.marks, b.marks);
  r.dm = a.dm; marksJoin(r.dm, b.dm);
  return r;
}
inline bool avJoin(AV &a, const AV &b) {
  AV r = avJoined(a, b);
  if (r == a) return false;
  a = r;
  return true;
}

struct Cell {
  AV v;
  uint8_t size;
  bool operator==(const Cell &o) const { return size == o.size && v == o.v; }
};

const size_t KB_CAP = 2048;

struct ObjState {
  std::vector<int16_t> kb;        // known byte values, -1 unknown; bytes past the vector are unknown
  std::map<int64_t, Cell> cells;  // scalars that are not integer constants, by byte offset
  AV smash;                       // join of everything stored at unknown offsets
  TSet taint;
  Marks marks;                    // input labels the contents may depend on through control flow (never removed)
  Marks dm;                       // labels of conditions that decided whether / what was written (kept on every path)
  std::vector<std::string> alts;  // when paths disagree: known leading bytes on some path each (valid until the next write)
  bool escaped = false;           // address known to unanalysed code
  bool vague = false;             // some bytes were overwritten with unknown content
  bool operator==(const ObjState &o) const {
    return kb == o.kb && cells == o.cells && smash == o.smash && taint == o.taint && marks == o.marks && dm == o.dm && alts == o.alts && escaped == o.escaped && vague == o.vague;
  }
  int kbAt(int64_t off) const { return off >= 0 && (size_t)off < kb.size() ? kb[off] : -1; }
  void kbTrim() { while (!kb.empty() && kb.back() == -1) kb.pop_back(); }
  void kbSet(int64_t off, int v) {
    if (off < 0 || (size_t)off >= KB_CAP) return;
    if ((size_t)off >= kb.size()) { if (v < 0) return; kb.resize(off + 1, -1); }
    kb[off] = (int16_t)v;
    if (v < 0) kbTrim();
  }
  void kbForget(int64_t lo, int64_t hi) {  // [lo, hi), hi == UNK: to the end
    if (lo < 0) lo = 0;
    if (hi == UNK || (size_t)hi >= kb.size()) { if ((size_t)lo < kb.size()) kb.resize(lo); kbTrim(); return; }
    for (int64_t i = lo; i < hi; ++i) kb[i] = -1;
    kbTrim();
  }
  bool kbKnown(int64_t off, unsigned n) const {
    for (unsigned i = 0; i < n; ++i) if (kbAt(off + i) < 0) return false;
    return true;
  }
  void eraseCells(int64_t lo, int64_t hi) {  // cells overlapping [lo, hi), hi == UNK: to the end
    for (auto it = cells.begin(); it != cells.end();) {
      int64_t a = it->first, b = a + it->second.size;
      if (b > lo && (hi == UNK || a < hi)) it = cells.erase(it); else ++it;
    }
  }
};

// Value a path sees at [off, off+size) when it holds no cell there.
inline AV absentValue(const ObjState &s, int64_t off, unsigned size, bool uninit) {
  if (size <= 8 && s.kbKnown(off, size)) {
    uint64_t v = 0;
    for (unsigned i = 0; i < size; ++i) v |= (uint64_t)(uint8_t)s.kbAt(off + i) << (8 * i);
    if (size < 8) { unsigned sh = 64 - 8 * size; v = (uint64_t)(((int64_t)(v << sh)) >> sh); }
    return AV::integer((int64_t)v);
  }
  if (uninit && !s.vague) return AV();
  return AV::top();
}

inline bool objJoin(ObjState &a, const ObjState &b, bool uninitDefault) {
  bool c = false;
  // cells first (they consult the known bytes of the other side)
  for (auto it = a.cells.begin(); it != a.cells.end(); ++it) {
    auto jt = b.cells.find(it->first);
    AV other = (jt != b.cells.end() && jt->second.size == it->second.size) ? jt->second.v
               : (jt != b.cells.end() ? AV::top() : absentValue(b, it->first, it->second.size, uninitDefault));
    c |= avJoin(it->second.v, other);
  }
  for (auto &kv : b.cells) {
    if (a.cells.count(kv.first)) continue;
    Cell n = kv.second;
    avJoin(n.v, absentValue(a, kv.first, n.size, uninitDefault));
    a.cells[kv.first] = n;
    c = true;
  }
  std::vector<int16_t> old = a.kb;
  {
    // contents that hold on some path into the merge
    auto cands = [](const ObjState &s) {
      std::vector<std::string> v = s.alts;
      if (v.empty()) { std::string p; for (size_t i = 0; i < s.kb.size() && i < 512 && s.kb[i] >= 0; ++i) p.push_back((char)s.kb[i]); if (!p.empty()) v.push_back(p); }
      return v;
    };
    std::vector<std::string> na;
    if (a.kb != b.kb || !a.alts.empty() || !b.alts.empty()) {
      na = cands(a);
      for (const std::string &x : cands(b)) na.push_back(x);
      std::sort(na.begin(), na.end());
      na.erase(std::unique(na.begin(), na.end()), na.end());
      if (na.size() > 4) na.resize(4);
    }
    if (na != a.alts) { a.alts = na; c = true; }
  }
  size_t n = std::min(a.kb.size(), b.kb.size());
  a.kb.resize(n);
  for (size_t i = 0; i < n; ++i) if (a.kb[i] != b.kb[i]) a.kb[i] = -1;
  a.kbTrim();
  c |= old != a.kb;
  c |= avJoin(a.smash, b.smash);
  c |= tsJoin(a.taint, b.taint);
  c |= marksJoin(a.marks, b.marks);
  c |= marksJoin(a.dm, b.dm);
  if (b.escaped && !a.escaped) { a.escaped = true; c = true; }
  if (b.vague && !a.vague) { a.vague = true; c = true; }
  return c;
}

typedef std::map<int, std::shared_ptr<ObjState>> ObjMap;

// What memory holds on the paths on which one input label was created (the "label view"), used to decide
// that a flag kept in memory rules a use of that input out. The value of a cell (object, offset, size) on
// those paths is: the value recorded in `wr` by an exact store after the creation (with `maybeOld`: or the
// value it had at a creation, on some path), else - unless the object is `dirty` (changed in a way that was
// not recorded) - its value in the memory snapshots taken when the label was created. Cells with a negative
// object id are pseudo cells: the value an SSA value (a call result, a returned phi) has on those paths.
struct LabelMem {
  std::vector<std::shared_ptr<const ObjMap>> snaps;
  std::map<std::tuple<int, int64_t, unsigned>, std::pair<AV, bool>> wr;  // cell -> (value, maybeOld)
  std::vector<int> dirty;  // sorted object ids
  bool overflow = false;   // too many snapshots: only exactly recorded cells are known
  uint64_t gen = 0;        // identity of this set of paths (changes when the label is created again, at a join, and
                           // when a pseudo cell is recorded)
  bool isDirty(int id) const { return std::binary_search(dirty.begin(), dirty.end(), id); }
  bool sameAs(const LabelMem &o) const {
    if (overflow != o.overflow || dirty != o.dirty || snaps != o.snaps || wr.size() != o.wr.size()) return false;
    auto a = wr.begin(), b = o.wr.begin();
    for (; a != wr.end(); ++a, ++b) if (a->first != b->first || a->second.second != b->second.second || a->second.first != b->second.first) return false;
    return true;
  }
};

// The label view as a disjunction: every path on which the label was created is described by one of the
// alternatives. Alternatives are kept apart by the values of their pseudo cells (the result of a call, a
// returned value), so that a later test of such a value excludes some of them; more than VIEW_ALTS of them
// are merged into one (`collapsed`, which then stays a single alternative). No alternative: no path on which
// the label was created reaches this point (a branch on a flag excluded all of them; `dead`).
const size_t VIEW_ALTS = 4;
struct LabelView {
  SmallVector<std::shared_ptr<LabelMem>, 1> alts;
  bool collapsed = false;
  bool dead() const { return alts.empty(); }
};

struct State {
  std::map<int, std::shared_ptr<ObjState>> m;
  // input labels that a branch tested (other than for CR/LF, NUL or the length) on some path to this point;
  // joined by union, never removed: a label counts as checked if any analysed path to here crossed such a branch
  Marks checked;
  // label views of the labels created on some path to this point (see LabelMem, LabelView)
  std::map<uint32_t, LabelView> since;
  // on some path to this point ran: 1 an external function that is not modelled (it may have changed the globals
  // of external linkage), 2 a call that was not analysed (it may have changed any global). Globals that the state
  // does not hold yet (still at their initializers) are then not known constants (see constStrings).
  uint8_t unknownSeen = 0;
  // certain reachability: labels created (the input call ran and wrote) on some path to this point, joined by union;
  // `fresh`: those whose creation on every such path was its first one (a failure edge of the input call's own
  // success test then removes it from `created`: on that path the input event did not happen)
  Marks created, fresh;
};

}  // namespace inj
#endif
