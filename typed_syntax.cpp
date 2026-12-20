// Statement-level facts read from the clang AST of one translation unit.
// Build: clang++-10 $(llvm-config-10 --cxxflags) -std=c++14 -O1 typed_syntax.cpp -o build/typed-syntax \
//          $(llvm-config-10 --ldflags) -l:libclang-cpp.so.10 $(llvm-config-10 --libs --system-libs)
// Usage: typed-syntax FILE -- compiler flags
//
// Records (JSON array, one per line of the main file):
//   assignment_as_condition  the controlling expression of if/while/do/for (or
//                            an operand of !, && or || in it) is a plain
//                            assignment, not wrapped in an extra pair of parentheses
//   comparison_as_statement  an expression statement whose value is a ==, !=,
//                            <, <=, > or >= comparison: its result is discarded
//   misleading_indentation   an if/else/while/for body without braces is followed,
//                            on a later line, by a statement starting in the same
//                            column as the body (it looks guarded and is not)
//   case_fall_through        a non-empty case of a switch reaches the next case
//                            label: its last statement can complete normally
//   switch_without_default   a switch on an integer (not enumeration) type
//                            has no default label
//   sizeof_pointer_allocation  malloc/calloc/realloc/new-size argument is
//                            sizeof of a pointer-typed variable P and the
//                            result is assigned to P (pointer size, not pointee)
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Frontend/FrontendActions.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Lex/Lexer.h"
#include "clang/Lex/Preprocessor.h"
#include "clang/Tooling/CompilationDatabase.h"
#include "clang/Tooling/Tooling.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <cstring>
#include <functional>
#include <map>
#include <set>
using namespace clang;
using namespace tooling;

static llvm::json::Array out;
// The identifier of a declaration, or "" for operators, constructors and other special names.
static StringRef ident(const NamedDecl *d) { return d && d->getIdentifier() ? d->getName() : StringRef(); }

class Facts : public RecursiveASTVisitor<Facts> {
  ASTContext &c;
  SourceManager &sm;
  bool main_file(SourceLocation l) { l = sm.getExpansionLoc(l); return l.isValid() && sm.isWrittenInMainFile(l); }
  void emit(SourceLocation l, const char *kind, llvm::json::Object extra = {}) {
    l = sm.getExpansionLoc(l);
    if (!main_file(l)) return;
    PresumedLoc p = sm.getPresumedLoc(l);
    if (p.isInvalid()) return;
    extra["kind"] = kind;
    extra["where"] = llvm::json::Array{p.getFilename(), int64_t(p.getLine()), int64_t(p.getColumn())};
    out.push_back(std::move(extra));
  }
  // A plain assignment in a condition (one level of parentheses is the language's own if (...)).
  void condition(const Expr *e) {
    if (!e) return;
    e = e->IgnoreImpCasts();
    if (auto *b = dyn_cast<BinaryOperator>(e)) {
      if (b->getOpcode() == BO_Assign && !b->getBeginLoc().isMacroID()) { emit(b->getOperatorLoc(), "assignment_as_condition"); return; }
      if (b->getOpcode() == BO_LAnd || b->getOpcode() == BO_LOr) { condition(b->getLHS()); condition(b->getRHS()); }
      return;
    }
    if (auto *u = dyn_cast<UnaryOperator>(e)) if (u->getOpcode() == UO_LNot) condition(u->getSubExpr());
  }
  unsigned col(SourceLocation l) { return sm.getExpansionColumnNumber(l); }
  // Leading whitespace of l's line, as written; is l the first token on it?
  StringRef indent(SourceLocation l) {
    l = sm.getExpansionLoc(l);
    bool bad = false;
    const char *start = sm.getCharacterData(l, &bad);
    if (bad) return "";
    unsigned c = sm.getExpansionColumnNumber(l);
    const char *bol = start - (c - 1);
    const char *p = bol;
    while (*p == ' ' || *p == '\t') ++p;
    return StringRef(bol, p - bol);
  }
  bool first_on_line(SourceLocation l) { return indent(l).size() + 1 == col(l); }
  unsigned line(SourceLocation l) { return sm.getExpansionLineNumber(l); }
  // Body without braces, and the statement after the controlling statement in its compound parent.
  void indentation(const Stmt *ctl, const Stmt *body, const CompoundStmt *parent) {
    if (!body || isa<CompoundStmt>(body) || !parent || body->getBeginLoc().isMacroID() || ctl->getBeginLoc().isMacroID()) return;
    const Stmt *next = nullptr; bool after = false;
    for (auto *s : parent->body()) { if (after) { next = s; break; } if (s == ctl) after = true; }
    if (!next || next->getBeginLoc().isMacroID()) return;
    // `if (c);` directly followed by a braced block: the block looks guarded and is not.
    if (auto *ns = dyn_cast<NullStmt>(body)) {
      if (!ns->hasLeadingEmptyMacro() && isa<CompoundStmt>(next) && line(ns->getSemiLoc()) == line(ctl->getBeginLoc()) &&
          line(next->getBeginLoc()) > line(ns->getSemiLoc())) {
        emit(ctl->getBeginLoc(), "empty_body", llvm::json::Object{{"block_line", int64_t(line(next->getBeginLoc()))}});
        emit(ns->getSemiLoc(), "empty_body", llvm::json::Object{{"block_line", int64_t(line(next->getBeginLoc()))}});
      }
      return;
    }
    unsigned lc = line(ctl->getBeginLoc()), lb = line(body->getBeginLoc()), le = line(body->getEndLoc()), ln = line(next->getBeginLoc());
    // `if (c) a; b;` all on one line (style-dependent: potential), or b on the line after a, with exactly a's
    // leading whitespace, which is deeper than the controlling statement's (tabs compared as written).
    bool one_line = lc == lb && lb == le && le == ln && isa<Expr>(next);
    bool next_line = lb > lc && le == lb && ln > le && ln <= le + 2 && first_on_line(body->getBeginLoc()) && first_on_line(next->getBeginLoc()) &&
                     indent(body->getBeginLoc()) == indent(next->getBeginLoc()) &&
                     indent(body->getBeginLoc()).size() > indent(ctl->getBeginLoc()).size() &&
                     indent(body->getBeginLoc()).startswith(indent(ctl->getBeginLoc()));
    if (!one_line && !next_line) return;
    llvm::json::Object d{{"guarded_line", int64_t(lb)}, {"unguarded_line", int64_t(ln)}, {"tier", next_line ? "must" : "potential"}};
    emit(ctl->getBeginLoc(), "misleading_indentation", llvm::json::Object(d));
    emit(next->getBeginLoc(), "misleading_indentation", std::move(d));
  }
  // Can control fall off the end of statement s?
  bool completes(const Stmt *s) {
    if (!s) return true;
    if (isa<BreakStmt>(s) || isa<ReturnStmt>(s) || isa<GotoStmt>(s) || isa<ContinueStmt>(s) || isa<CXXThrowExpr>(s)) return false;
    if (auto *cs = dyn_cast<CompoundStmt>(s)) return cs->body_empty() || completes(cs->body_back());
    if (auto *i = dyn_cast<IfStmt>(s)) return !i->getElse() || completes(i->getThen()) || completes(i->getElse());
    if (auto *ce = dyn_cast<CallExpr>(s)) if (auto *f = ce->getDirectCallee()) if (f->isNoReturn()) return false;
    if (auto *ex = dyn_cast<ExprWithCleanups>(s)) return completes(ex->getSubExpr());
    if (auto *a = dyn_cast<AttributedStmt>(s)) {
      for (auto *at : a->getAttrs()) if (isa<FallThroughAttr>(at)) return false;   // [[fallthrough]]: intended
      return completes(a->getSubStmt());
    }
    return true;
  }
public:
  explicit Facts(ASTContext &c) : c(c), sm(c.getSourceManager()) {}
  // An empty block: {} with nothing in it (comments do not count).
  // Empty unless its source holds a preprocessor directive (the body depends on the configuration).
  bool empty_block(const Stmt *s) {
    auto *c = dyn_cast_or_null<CompoundStmt>(s);
    if (!c || !c->body_empty() || c->getLBracLoc().isMacroID() || c->getRBracLoc().isMacroID()) return false;
    bool bad = false;
    StringRef text = Lexer::getSourceText(CharSourceRange::getTokenRange(c->getSourceRange()), sm, c_lang(), &bad);
    if (bad) return false;
    SmallVector<StringRef, 8> lines; text.split(lines, '\n');
    for (auto l : lines) if (l.ltrim().startswith("#")) return false;
    return true;
  }
  const LangOptions &c_lang() { return c.getLangOpts(); }
  // Does the condition test a failure indicator: errno, or the result of a routine that reports failure
  // through it (directly, or through a local assigned from such a call in the same function)?
  const FunctionDecl *cur_fn = nullptr;
  static bool reports_failure(const FunctionDecl *f) {
    if (!f) return false;
    static const std::set<std::string> t = {"fgets", "fgetws", "fopen", "freopen", "fdopen", "tmpfile", "malloc", "calloc", "realloc",
        "strdup", "fread", "fwrite", "fscanf", "scanf", "sscanf", "socket", "accept", "bind", "listen", "connect", "open", "read",
        "write", "recv", "send", "fclose", "fputs", "fputc", "puts", "printf", "fprintf", "remove", "rename", "getenv", "popen",
        "CreateFileA", "CreateFileW", "RegOpenKeyExA", "RegOpenKeyExW"};
    return t.count(ident(f).str()) > 0;
  }
  bool assigned_from_failure_call(const VarDecl *v) {
    if (!v || !cur_fn || !cur_fn->hasBody()) return false;
    if (auto *init = v->getInit()) if (auto *ce = dyn_cast<CallExpr>(init->IgnoreParenCasts())) if (reports_failure(ce->getDirectCallee())) return true;
    struct Find : RecursiveASTVisitor<Find> {
      const VarDecl *v; bool hit = false;
      bool VisitBinaryOperator(BinaryOperator *b) {
        if (b->getOpcode() != BO_Assign) return true;
        auto *l = dyn_cast<DeclRefExpr>(b->getLHS()->IgnoreParenImpCasts());
        if (l && l->getDecl() == v) if (auto *ce = dyn_cast<CallExpr>(b->getRHS()->IgnoreParenCasts())) if (reports_failure(ce->getDirectCallee())) hit = true;
        return true;
      }
    } fnd; fnd.v = v; fnd.TraverseStmt(cur_fn->getBody());
    return fnd.hit;
  }
  bool tests_failure(const Expr *e) {
    struct Find : RecursiveASTVisitor<Find> {
      Facts *self; bool hit = false;
      bool VisitCallExpr(CallExpr *ce) { if (reports_failure(ce->getDirectCallee())) hit = true; if (auto *f = ce->getDirectCallee()) if (ident(f) == "__errno_location") hit = true; return true; }
      bool VisitDeclRefExpr(DeclRefExpr *d) {
        if (ident(d->getDecl()) == "errno") hit = true;
        if (auto *v = dyn_cast<VarDecl>(d->getDecl())) if (v->hasLocalStorage() && self->assigned_from_failure_call(v)) hit = true;
        return true;
      }
    } fnd; fnd.self = this; fnd.TraverseStmt(const_cast<Expr *>(e));
    return fnd.hit;
  }
  void throw_spec(FunctionDecl *f) {
    if (!main_file(f->getLocation()) || f->getLocation().isMacroID()) return;
    auto *fp = f->getType()->getAs<FunctionProtoType>();
    if (!fp) return;
    bool generic = fp->getExceptionSpecType() == EST_MSAny;
    for (auto t : fp->exceptions()) if (is_std_exception(t)) generic = true;
    if (generic) emit(f->getLocation(), "generic_throw", llvm::json::Object{{"construct", "throw specification"}});
  }
  bool TraverseCXXMethodDecl(CXXMethodDecl *f) { throw_spec(f); auto *saved = cur_fn; cur_fn = f; bool r = RecursiveASTVisitor<Facts>::TraverseCXXMethodDecl(f); cur_fn = saved; return r; }
  // Per-function call-sequence facts (CWE 325, 459, 506), in source order.
  void sequence_facts(FunctionDecl *f) {
    if (!f->doesThisDeclarationHaveABody() || !main_file(f->getBeginLoc())) return;
    struct Calls : RecursiveASTVisitor<Calls> { std::vector<CallExpr *> v; bool VisitCallExpr(CallExpr *c) { v.push_back(c); return true; } } cs;
    cs.TraverseStmt(f->getBody());
    auto addr_var = [&](const Expr *e) -> const VarDecl * {        // &v  or  v (array)
      e = e->IgnoreParenImpCasts();
      if (auto *u = dyn_cast<UnaryOperator>(e)) if (u->getOpcode() == UO_AddrOf) return var_of(u->getSubExpr());
      if (auto *ce = dyn_cast<CStyleCastExpr>(e)) return var_of(ce->getSubExpr()->IgnoreParenImpCasts()) ? var_of(ce->getSubExpr()->IgnoreParenImpCasts()) : nullptr;
      return var_of(e);
    };
    auto literal_var = [&](const VarDecl *v) {
      if (!v || !v->getInit()) return false;
      const Expr *i = v->getInit()->IgnoreParenImpCasts();
      if (isa<StringLiteral>(i)) return true;
      if (auto *il = dyn_cast<InitListExpr>(i)) { if (il->getNumInits() < 4) return false; for (auto *x : il->inits()) if (!isa<IntegerLiteral>(x->IgnoreParenImpCasts())) return false; return true; }
      return false;
    };
    std::set<const VarDecl *> hashes, hashed, keys, opened_files, from_file, decoded, created_temp, removed;
    std::map<const VarDecl *, const VarDecl *> decoded_from;
    bool screen = false;
    const CallExpr *temp_call = nullptr;
    for (auto *ce : cs.v) {
      auto *fd = ce->getDirectCallee(); if (!fd) continue;
      StringRef n = ident(fd); unsigned na = ce->getNumArgs();
      auto arg = [&](unsigned k) -> const VarDecl * { return k < na ? addr_var(ce->getArg(k)) : nullptr; };
      // CWE 325: the steps of hashing, key derivation and encryption.
      if (n == "CryptCreateHash" && na >= 5) { if (auto *v = arg(4)) hashes.insert(v); }
      else if (n == "CryptHashData" && na >= 1) {
        if (auto *v = arg(0)) { if (!hashes.count(v)) emit(ce->getBeginLoc(), "crypto_step_missing", llvm::json::Object{{"routine", n.str()}, {"missing", "CryptCreateHash"}}); hashed.insert(v); }
      } else if (n == "CryptDeriveKey" && na >= 5) {
        if (auto *h = arg(2)) if (hashes.count(h) && !hashed.count(h)) emit(ce->getBeginLoc(), "crypto_step_missing", llvm::json::Object{{"routine", n.str()}, {"missing", "CryptHashData"}});
        if (auto *k = arg(4)) keys.insert(k);
      } else if ((n == "CryptGenKey" && na >= 4) || (n == "CryptImportKey" && na >= 6)) { if (auto *k = arg(na - 1)) keys.insert(k); }
      else if ((n == "CryptEncrypt" || n == "CryptDecrypt") && na >= 1) {
        if (auto *k = arg(0)) if (!keys.count(k) && !k->hasGlobalStorage() && !isa<ParmVarDecl>(k))
          emit(ce->getBeginLoc(), "crypto_step_missing", llvm::json::Object{{"routine", n.str()}, {"missing", "a key (CryptDeriveKey / CryptGenKey / CryptImportKey)"}});
        if (n == "CryptDecrypt" && na >= 5) if (auto *b = arg(4)) if (literal_var(b)) { decoded.insert(b); decoded_from[b] = b; }
      }
      // CWE 506: a literal decoded / decrypted and executed; file times; file contents sent; screen captured to a file.
      if ((n == "CryptStringToBinaryA" || n == "CryptStringToBinaryW") && na >= 5) if (auto *src = arg(0)) if (literal_var(src)) if (auto *o = arg(4)) { decoded.insert(o); decoded_from[o] = src; }
      if ((n == "system" || n == "_wsystem" || n == "WinExec" || n == "popen" || n == "_popen" || n == "ShellExecuteA" || n == "ShellExecuteW" ||
           n == "CreateProcessA" || n == "CreateProcessW" || n.startswith("exec") || n.startswith("_spawn") || n.startswith("_exec"))) {
        for (unsigned k = 0; k < na; ++k) if (auto *v = arg(k)) if (decoded.count(v)) {
          const VarDecl *src = decoded_from[v];
          emit(ce->getBeginLoc(), "hidden_payload_executed", llvm::json::Object{{"routine", n.str()}});
          if (src) emit(src->getLocation(), "hidden_payload_executed", llvm::json::Object{{"routine", n.str()}, {"at", "the encoded literal"}});
        }
      }
      if (n == "SetFileTime") emit(ce->getBeginLoc(), "file_times_modified", llvm::json::Object{});
      if ((n == "fopen" || n == "_wfopen" || n == "CreateFileA" || n == "CreateFileW")) {}
      if ((n == "fgets" || n == "fgetws" || n == "fread") && na >= 1) {
        const Expr *stream = ce->getArg(n == "fread" ? 3 : 2)->IgnoreParenImpCasts();
        auto *sv = var_of(stream);
        bool stdin_ = tokens(ce->getArg(n == "fread" ? 3 : 2)).count("stdin") > 0;
        if (!stdin_ && sv) if (auto *b = arg(0)) from_file.insert(b);
      }
      if (n == "ReadFile" && na >= 2) if (auto *b = arg(1)) from_file.insert(b);
      if ((n == "send" || n == "sendto") && na >= 2) if (auto *b = arg(1)) if (from_file.count(b))
        emit(ce->getBeginLoc(), "file_contents_sent", llvm::json::Object{{"routine", n.str()}});
      if (n == "BitBlt" || n == "StretchBlt" || n == "GetDIBits") screen = true;
      if (n == "WriteFile" && screen) emit(ce->getBeginLoc(), "screen_capture_saved", llvm::json::Object{});
      // CWE 459: a temporary file created and never removed.
      // only a name held in a local variable: a global name may be removed by another function
      if ((n == "mkstemp" || n == "_mktemp" || n == "mkstemps") && !temp_call) if (auto *v = arg(0)) if (v->hasLocalStorage() && !v->isStaticLocal()) { temp_call = ce; created_temp.insert(v); }
      if ((n == "unlink" || n == "remove" || n == "_unlink" || n == "_wunlink" || n == "_wremove" || n == "DeleteFileA" || n == "DeleteFileW") && na >= 1) removed.insert(arg(0));
    }
    if (temp_call && (n_temp_kept(temp_call, created_temp, removed))) {
      // at the closing braces that follow the creation
      struct Braces : RecursiveASTVisitor<Braces> { std::vector<SourceLocation> v; bool VisitCompoundStmt(CompoundStmt *c) { v.push_back(c->getRBracLoc()); return true; } } bs;
      bs.TraverseStmt(f->getBody());
      for (auto l : bs.v) if (sm.isBeforeInTranslationUnit(temp_call->getBeginLoc(), l)) emit(l, "temp_file_not_removed", llvm::json::Object{{"created", int64_t(line(temp_call->getBeginLoc()))}});
    }
  }
  static bool n_temp_kept(const CallExpr *, const std::set<const VarDecl *> &created, const std::set<const VarDecl *> &removed) {
    for (auto *v : created) if (removed.count(v)) return false;
    return removed.empty() || !created.empty();
  }
  bool TraverseFunctionDecl(FunctionDecl *f) {
    throw_spec(f);
    sequence_facts(f);
    auto *saved = cur_fn; cur_fn = f;
    if (f->doesThisDeclarationHaveABody() && main_file(f->getBeginLoc()) && empty_block(f->getBody()) && !f->getBeginLoc().isMacroID() &&
        !isa<CXXMethodDecl>(f) && !f->isMain())
      for (auto l : {f->getBeginLoc(), f->getLocation(), f->getBody()->getBeginLoc()})
        emit(l, "empty_function", llvm::json::Object{{"function", f->getNameAsString()}});
    bool r = RecursiveASTVisitor<Facts>::TraverseFunctionDecl(f);
    cur_fn = saved; return r;
  }
  static bool is_std_exception(QualType t) {
    t = t.getNonReferenceType().getUnqualifiedType();
    auto *rd = t->getAsCXXRecordDecl();
    return rd && ident(rd) == "exception" && rd->isInStdNamespace();
  }
  bool VisitCXXThrowExpr(CXXThrowExpr *e) {
    if (main_file(e->getBeginLoc()) && e->getSubExpr() && is_std_exception(e->getSubExpr()->getType()))
      emit(e->getBeginLoc(), "generic_throw", llvm::json::Object{{"construct", "throw std::exception"}});
    return true;
  }
  // A call's argument as a local variable, if it is one.
  static const VarDecl *var_of(const Expr *e) {
    if (auto *d = dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts())) return dyn_cast<VarDecl>(d->getDecl());
    return nullptr;
  }
  // Is v given the result of (or filled by) a routine that only generates a file name?
  bool temp_name(const VarDecl *v) {
    static const std::set<std::string> gen = {"tmpnam", "tempnam", "mktemp", "_mktemp", "_tmpnam", "_tempnam", "_wtmpnam",
                                              "_wtempnam", "_wmktemp", "GetTempFileNameA", "GetTempFileNameW"};
    if (!v || !cur_fn || !cur_fn->hasBody()) return false;
    auto gen_call = [&](const Expr *e) { auto *ce = dyn_cast<CallExpr>(e->IgnoreParenCasts()); return ce && ce->getDirectCallee() && gen.count(ident(ce->getDirectCallee()).str()); };
    if (v->getInit() && gen_call(v->getInit())) return true;
    struct Find : RecursiveASTVisitor<Find> {
      const VarDecl *v; std::function<bool(const Expr *)> g; bool hit = false;
      bool VisitBinaryOperator(BinaryOperator *b) {
        if (b->getOpcode() == BO_Assign) if (auto *l = dyn_cast<DeclRefExpr>(b->getLHS()->IgnoreParenImpCasts())) if (l->getDecl() == v && g(b->getRHS())) hit = true;
        return true;
      }
      bool VisitCallExpr(CallExpr *ce) {      // a buffer the routine fills with the name (mktemp(buf), GetTempFileName(..., buf))
        auto *f = ce->getDirectCallee();
        if (!f) return true;
        StringRef n = ident(f);
        unsigned k = n.startswith("GetTempFileName") ? 3 : 0;
        if ((n.contains("mktemp") || n.startswith("GetTempFileName") || n.contains("tmpnam")) && ce->getNumArgs() > k)
          if (auto *d = dyn_cast<DeclRefExpr>(ce->getArg(k)->IgnoreParenImpCasts())) if (d->getDecl() == v) hit = true;
        return true;
      }
    } fnd; fnd.v = v; fnd.g = gen_call; fnd.TraverseStmt(cur_fn->getBody());
    return fnd.hit;
  }
  std::string text(const Expr *e) {
    bool bad = false;
    return Lexer::getSourceText(CharSourceRange::getTokenRange(e->getSourceRange()), sm, c.getLangOpts(), &bad).str();
  }
  // Identifier tokens written in an argument (macro names included, as spelled).
  std::set<std::string> tokens(const Expr *e) {
    std::set<std::string> out; std::string t = text(e), cur;
    for (char ch : t + " ") { if (isalnum((unsigned char)ch) || ch == '_') cur += ch; else { if (!cur.empty()) out.insert(cur); cur.clear(); } }
    return out;
  }
  // Keys produced by a weak cipher in this function: the variable a CryptDeriveKey/CryptGenKey call fills.
  std::set<const VarDecl *> weak_keys, rsa_keys;
  static bool f_extern(const CallExpr *ce) { auto *f = ce->getDirectCallee(); return f && !f->hasBody(); }
  bool from_reverse_lookup(const VarDecl *v) {
    auto rl = [](const Expr *e) { auto *ce = dyn_cast<CallExpr>(e->IgnoreParenCasts()); return ce && ce->getDirectCallee() &&
                                  (ident(ce->getDirectCallee()) == "gethostbyaddr" || ident(ce->getDirectCallee()) == "getnameinfo"); };
    if (v->getInit() && rl(v->getInit())) return true;
    if (!cur_fn || !cur_fn->hasBody()) return false;
    struct Find : RecursiveASTVisitor<Find> {
      const VarDecl *v; std::function<bool(const Expr *)> g; bool hit = false;
      bool VisitBinaryOperator(BinaryOperator *b) {
        if (b->getOpcode() == BO_Assign) if (auto *l = dyn_cast<DeclRefExpr>(b->getLHS()->IgnoreParenImpCasts())) if (l->getDecl() == v && g(b->getRHS())) hit = true;
        return true;
      }
      bool VisitCallExpr(CallExpr *ce) {      // a host-name buffer filled by getnameinfo (third argument)
        if (ce->getDirectCallee() && ident(ce->getDirectCallee()) == "getnameinfo" && ce->getNumArgs() > 2)
          if (auto *d = dyn_cast<DeclRefExpr>(ce->getArg(2)->IgnoreParenImpCasts())) if (d->getDecl() == v) hit = true;
        return true;
      }
    } fnd; fnd.v = v; fnd.g = rl; fnd.TraverseStmt(cur_fn->getBody());
    return fnd.hit;
  }
  void win32(CallExpr *ce, StringRef n) {
    unsigned na = ce->getNumArgs();
    // CWE 284: a request for every access right.
    for (unsigned k = 0; k < na; ++k) for (auto &t : tokens(ce->getArg(k)))
      if (t == "GENERIC_ALL" || t == "STANDARD_RIGHTS_ALL" || (StringRef(t).endswith("_ALL_ACCESS") && t != "PROCESS_ALL_ACCESS_DEPRECATED")) {
        emit(ce->getBeginLoc(), "full_access_request", llvm::json::Object{{"routine", n.str()}, {"right", t}});
        emit(ce->getArg(k)->getBeginLoc(), "full_access_request", llvm::json::Object{{"routine", n.str()}, {"right", t}});
      }
    if ((n == "CreateNamedPipeA" || n == "CreateNamedPipeW") && na > 1 && !tokens(ce->getArg(1)).count("FILE_FLAG_FIRST_PIPE_INSTANCE"))
      emit(ce->getBeginLoc(), "full_access_request", llvm::json::Object{{"routine", n.str()}, {"right", "pipe instance without FILE_FLAG_FIRST_PIPE_INSTANCE"}});
    // CWE 272: machine-wide registry hives; an unquoted executable path with a space.
    bool reg = n.startswith("RegCreateKey") || n.startswith("RegOpenKey");
    if (reg && na > 0 && tokens(ce->getArg(0)).count("HKEY_LOCAL_MACHINE"))
      emit(ce->getBeginLoc(), "machine_wide_privilege", llvm::json::Object{{"routine", n.str()}, {"hive", "HKEY_LOCAL_MACHINE"}});
    if (n.startswith("SHRegCreateUSKey")) for (unsigned k = 0; k < na; ++k) if (tokens(ce->getArg(k)).count("SHREGSET_HKLM") || tokens(ce->getArg(k)).count("SHREGSET_FORCE_HKLM"))
      emit(ce->getBeginLoc(), "machine_wide_privilege", llvm::json::Object{{"routine", n.str()}, {"hive", "SHREGSET_HKLM"}});
    if (n.startswith("SHRegOpenUSKey") && na == 5) { auto t = tokens(ce->getArg(4)); if (t.count("TRUE") || text(ce->getArg(4)) == "1")
      emit(ce->getBeginLoc(), "machine_wide_privilege", llvm::json::Object{{"routine", n.str()}, {"hive", "fIgnoreHKCU"}}); }
    if (n.startswith("CreateProcess")) {
      unsigned app = n.startswith("CreateProcessAsUser") ? 1 : 0;
      if (na > app + 1 && isa<GNUNullExpr>(ce->getArg(app)->IgnoreParenImpCasts()) + ce->getArg(app)->IgnoreParenImpCasts()->isNullPointerConstant(c, Expr::NPC_ValueDependentIsNull))
        if (auto *sl = dyn_cast<StringLiteral>(ce->getArg(app + 1)->IgnoreParenImpCasts())) {
          std::string cmd;
          for (unsigned i = 0; i < sl->getLength(); ++i) { uint32_t u = sl->getCodeUnit(i); cmd += u < 128 ? char(u) : '?'; }
          size_t sp = cmd.find(' ');
          bool quoted = !cmd.empty() && cmd[0] == '"';
          if (quoted) emit(ce->getBeginLoc(), "quoted_command_line", llvm::json::Object{{"tier", "sanitized"}, {"would_be", "ambiguous_command_line"},
                                                                                        {"sanitizer", "the executable path is quoted"}});
          if (!quoted && sp != std::string::npos && cmd.substr(0, sp).find('\\') != std::string::npos) {
            size_t next = cmd.find(' ', sp + 1);
            std::string second = cmd.substr(sp + 1, next == std::string::npos ? std::string::npos : next - sp - 1);
            if (second.find('\\') != std::string::npos || second.find('/') != std::string::npos)
              emit(ce->getBeginLoc(), "ambiguous_command_line", llvm::json::Object{{"routine", n.str()}, {"command", cmd}});
          }
        }
    }
    // CWE 327/328: broken ciphers and reversible hashes.
    static const std::set<std::string> ciphers = {"CALG_DES", "CALG_3DES", "CALG_3DES_112", "CALG_DESX", "CALG_RC2", "CALG_RC4", "CALG_RC5"};
    static const std::set<std::string> hashes = {"CALG_MD2", "CALG_MD4", "CALG_MD5", "CALG_SHA", "CALG_SHA1"};
    if ((n == "CryptDeriveKey" || n == "CryptGenKey") && na >= 2) for (auto &t : tokens(ce->getArg(1))) if (ciphers.count(t)) {
      emit(ce->getBeginLoc(), "weak_cipher", llvm::json::Object{{"routine", n.str()}, {"algorithm", t}});
      auto *last = dyn_cast<UnaryOperator>(ce->getArg(na - 1)->IgnoreParenImpCasts());
      if (last && last->getOpcode() == UO_AddrOf) if (auto *v = var_of(last->getSubExpr())) weak_keys.insert(v);
    }
    if ((n == "CryptEncrypt" || n == "CryptDecrypt") && na > 0) if (auto *v = var_of(ce->getArg(0))) if (weak_keys.count(v))
      emit(ce->getBeginLoc(), "weak_cipher", llvm::json::Object{{"routine", n.str()}, {"use_of_weak_key", true}});
    if (n == "CryptCreateHash" && na >= 2) for (auto &t : tokens(ce->getArg(1))) {
      if (hashes.count(t)) emit(ce->getBeginLoc(), "weak_hash", llvm::json::Object{{"routine", n.str()}, {"algorithm", t}});
      else if (StringRef(t).startswith("CALG_SHA_")) emit(ce->getBeginLoc(), "strong_algorithm", llvm::json::Object{{"tier", "sanitized"},
                                                         {"would_be", "weak_hash"}, {"algorithm", t}, {"sanitizer", "a SHA-2 hash"}});
    }
    if ((n == "CryptDeriveKey" || n == "CryptGenKey") && na >= 2) for (auto &t : tokens(ce->getArg(1))) if (StringRef(t).startswith("CALG_AES"))
      emit(ce->getBeginLoc(), "strong_algorithm", llvm::json::Object{{"tier", "sanitized"}, {"would_be", "weak_cipher"}, {"algorithm", t}, {"sanitizer", "an AES key"}});
    // CWE 780: RSA encryption without OAEP padding.
    if ((n == "CryptDeriveKey" || n == "CryptGenKey") && na >= 2) for (auto &t : tokens(ce->getArg(1))) if (StringRef(t).startswith("CALG_RSA")) {
      auto *last = dyn_cast<UnaryOperator>(ce->getArg(na - 1)->IgnoreParenImpCasts());
      if (last && last->getOpcode() == UO_AddrOf) if (auto *v = var_of(last->getSubExpr())) rsa_keys.insert(v);
    }
    if (n == "CryptEncrypt" && na >= 4) if (auto *v = var_of(ce->getArg(0))) if (rsa_keys.count(v)) {
      if (!tokens(ce->getArg(3)).count("CRYPT_OAEP")) emit(ce->getBeginLoc(), "rsa_without_oaep", llvm::json::Object{{"routine", n.str()}});
      else emit(ce->getBeginLoc(), "rsa_with_oaep", llvm::json::Object{{"tier", "sanitized"}, {"would_be", "rsa_without_oaep"}, {"sanitizer", "CRYPT_OAEP padding"}});
    }
    // CWE 785: a path routine that assumes MAX_PATH characters, given a smaller array.
    if ((n == "PathAppendA" || n == "PathAppendW" || n == "PathCombineA" || n == "PathCombineW" || n == "PathCanonicalizeA" ||
         n == "PathCanonicalizeW" || n == "PathRemoveFileSpecA") && na >= 1) if (auto *v = var_of(ce->getArg(0)))
      if (auto *at = c.getAsConstantArrayType(v->getType())) {
        if (at->getSize().ult(260))
          emit(ce->getBeginLoc(), "path_buffer_below_max_path", llvm::json::Object{{"routine", n.str()}, {"elements", int64_t(at->getSize().getZExtValue())}});
        else emit(ce->getBeginLoc(), "path_buffer_max_path", llvm::json::Object{{"tier", "sanitized"}, {"would_be", "path_buffer_below_max_path"},
                                                                                {"sanitizer", "the array has at least MAX_PATH elements"}});
      }
    // CWE 620: setting a password (USER_INFO_1003) without the old one.
    if (n == "NetUserSetInfo" && na >= 3) { Expr::EvalResult r; if (ce->getArg(2)->EvaluateAsInt(r, c) && r.Val.getInt() == 1003)
      emit(ce->getBeginLoc(), "password_set_without_old", llvm::json::Object{{"routine", n.str()}}); }
    // CWE 338: a statistical PRNG.
    if ((n == "rand" || n == "random" || n == "rand_r" || n == "drand48" || n == "lrand48") && f_extern(ce))
      emit(ce->getBeginLoc(), "weak_prng", llvm::json::Object{{"routine", n.str()}});
    // CWE 247: a string comparison on a host name obtained by reverse lookup.
    if ((n == "strcmp" || n == "strncmp" || n == "strcasecmp" || n == "_stricmp" || n == "stricmp" || n == "lstrcmpA" || n == "wcscmp") && na >= 2)
      for (unsigned k = 0; k < 2; ++k) if (auto *me = dyn_cast<MemberExpr>(ce->getArg(k)->IgnoreParenImpCasts()))
        if (ident(me->getMemberDecl()) == "h_name") if (auto *v = var_of(me->getBase())) if (from_reverse_lookup(v))
          emit(ce->getBeginLoc(), "reverse_dns_decision", llvm::json::Object{{"routine", n.str()}});
  }
  bool VisitCallExpr(CallExpr *ce) {
    if (!main_file(ce->getBeginLoc())) return true;
    auto *f = ce->getDirectCallee();
    if (!f) return true;
    StringRef n = ident(f);
    if (f->isExternC() || f->getBuiltinID() == 0) win32(ce, n);
    format_args(ce, n);
    // CWE 605: SO_REUSEADDR allows another socket to bind the same port.
    if (n == "setsockopt" && ce->getNumArgs() >= 3 && tokens(ce->getArg(2)).count("SO_REUSEADDR"))
      emit(ce->getBeginLoc(), "address_reuse_enabled", llvm::json::Object{{"option", "SO_REUSEADDR"}});
    // CWE 510: the peer's address or host name compared with a literal.
    if ((n == "strcmp" || n == "strncmp" || n == "_stricmp" || n == "strcasecmp") && ce->getNumArgs() >= 2) {
      for (unsigned k = 0; k < 2; ++k) {
        const Expr *a = ce->getArg(k)->IgnoreParenImpCasts(), *o = ce->getArg(1 - k)->IgnoreParenImpCasts();
        if (!isa<StringLiteral>(o)) continue;
        bool peer = false;
        if (auto *cc = dyn_cast<CallExpr>(a)) if (cc->getDirectCallee() && ident(cc->getDirectCallee()) == "inet_ntoa") peer = true;
        if (auto *v = var_of(a)) if (from_reverse_lookup(v)) peer = true;
        if (auto *me = dyn_cast<MemberExpr>(a)) if (ident(me->getMemberDecl()) == "h_name") peer = true;
        if (peer) emit(ce->getBeginLoc(), "peer_identity_compared_with_literal", llvm::json::Object{{"routine", n.str()}});
      }
    }
    if ((n == "gets" || n == "_getws" || n == "getws") && f->isExternC())
      emit(ce->getBeginLoc(), "unbounded_input_read", llvm::json::Object{{"routine", n.str()}});
    // Opening a generated name without exclusive creation: another process can create the file first.
    if ((n == "open" || n == "_open" || n == "_wopen" || n == "open64" || n == "creat" || n == "fopen" || n == "_wfopen" ||
         n == "CreateFileA" || n == "CreateFileW") && ce->getNumArgs() >= 2 && temp_name(var_of(ce->getArg(0)))) {
      bool exclusive;
      if (n == "fopen" || n == "_wfopen") { std::string m = text(ce->getArg(1)); exclusive = m.find('x') != std::string::npos; }
      else if (n.startswith("CreateFile")) { exclusive = ce->getNumArgs() > 4 && text(ce->getArg(4)).find("CREATE_NEW") != std::string::npos; }
      else if (n == "creat") exclusive = false;
      else exclusive = text(ce->getArg(1)).find("EXCL") != std::string::npos;
      if (!exclusive) emit(ce->getBeginLoc(), "insecure_temp_file", llvm::json::Object{{"routine", n.str()}});
      else emit(ce->getBeginLoc(), "exclusive_temp_file", llvm::json::Object{{"tier", "sanitized"}, {"would_be", "insecure_temp_file"},
                                                                             {"routine", n.str()}, {"sanitizer", "exclusive creation (O_EXCL / 'x' / CREATE_NEW)"}});
    }
    return true;
  }
  // CWE 685/688: printf-family arguments against a literal format.
  void format_args(CallExpr *ce, StringRef n) {
    static const std::map<std::string, unsigned> fmt = {{"printf", 0}, {"fprintf", 1}, {"sprintf", 1}, {"snprintf", 2}, {"wprintf", 0},
                                                       {"fwprintf", 1}, {"swprintf", 2}};
    auto it = fmt.find(n.str());
    if (it == fmt.end() || ce->getNumArgs() <= it->second) return;
    auto *sl = dyn_cast<StringLiteral>(ce->getArg(it->second)->IgnoreParenImpCasts());
    if (!sl || ce->getBeginLoc().isMacroID()) return;
    std::string f; for (unsigned i = 0; i < sl->getLength(); ++i) { uint32_t u = sl->getCodeUnit(i); f += u < 128 ? char(u) : '?'; }
    unsigned arg = it->second + 1, need = 0; std::vector<std::pair<char, unsigned>> convs;
    for (size_t k = 0; k < f.size(); ++k) {
      if (f[k] != '%') continue;
      if (++k >= f.size()) return;
      if (f[k] == '%') continue;
      while (k < f.size() && strchr("-+ #0'", f[k])) ++k;
      if (k < f.size() && f[k] == '*') { convs.push_back({'*', arg++}); ++k; } else while (k < f.size() && isdigit((unsigned char)f[k])) ++k;
      if (k < f.size() && f[k] == '.') { ++k; if (k < f.size() && f[k] == '*') { convs.push_back({'*', arg++}); ++k; } else while (k < f.size() && isdigit((unsigned char)f[k])) ++k; }
      bool wide = false;
      while (k < f.size() && strchr("hlLqjzt", f[k])) { if (f[k] == 'l') wide = true; ++k; }
      if (k >= f.size()) return;
      char cv = f[k];
      if (!strchr("diouxXeEfFgGaAcspn", cv)) return;     // unknown conversion: no claim
      convs.push_back({wide && cv == 's' ? 'S' : cv, arg++});
    }
    need = arg;
    if (ce->getNumArgs() < need)
      emit(ce->getBeginLoc(), "format_argument_missing", llvm::json::Object{{"routine", n.str()}, {"conversions_need", int64_t(need - it->second - 1)},
                                                                            {"arguments_given", int64_t(ce->getNumArgs() - it->second - 1)}});
    for (auto &cvp : convs) {
      if (cvp.second >= ce->getNumArgs()) continue;
      QualType t = ce->getArg(cvp.second)->IgnoreParenImpCasts()->getType();
      bool bad = false;
      if (cvp.first == 's' || cvp.first == 'S') bad = !t->isPointerType() && !t->isArrayType();
      else if (strchr("diouxXc*", cvp.first)) bad = t->isPointerType() || t->isArrayType() || t->isRealFloatingType();
      else if (strchr("eEfFgGaA", cvp.first)) bad = !t->isRealFloatingType() && !t->isDependentType();
      if (bad) emit(ce->getBeginLoc(), "format_argument_type", llvm::json::Object{{"routine", n.str()}, {"conversion", std::string(1, cvp.first)},
                                                                                {"argument", int64_t(cvp.second)}});
    }
  }
  bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr *ce) {
    if (!main_file(ce->getBeginLoc()) || ce->getOperator() != OO_GreaterGreater || ce->getNumArgs() != 2) return true;
    QualType t = ce->getArg(1)->IgnoreParenImpCasts()->getType();
    bool str = (t->isArrayType() || t->isPointerType()) && (t->getPointeeOrArrayElementType()->isCharType() || t->getPointeeOrArrayElementType()->isWideCharType());
    auto *rd = ce->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
    if (!str || !rd) return true;
    // A width() set on the same stream earlier in the function bounds the extraction.
    std::string stream = text(ce->getArg(0));
    bool width = false;
    if (cur_fn && cur_fn->hasBody()) {
      struct Find : RecursiveASTVisitor<Find> {
        Facts *self; std::string stream; SourceLocation before; bool hit = false;
        bool VisitCXXMemberCallExpr(CXXMemberCallExpr *m) {
          if (m->getMethodDecl() && ident(m->getMethodDecl()) == "width" && m->getNumArgs() == 1 &&
              self->sm.isBeforeInTranslationUnit(m->getBeginLoc(), before) && self->text(m->getImplicitObjectArgument()) == stream) hit = true;
          return true;
        }
      } fnd; fnd.self = this; fnd.stream = stream; fnd.before = ce->getBeginLoc(); fnd.TraverseStmt(cur_fn->getBody());
      width = fnd.hit;
    }
    if (!width) emit(ce->getBeginLoc(), "unbounded_input_read", llvm::json::Object{{"routine", "operator>>"}});
    else emit(ce->getBeginLoc(), "bounded_input_read", llvm::json::Object{{"tier", "sanitized"}, {"would_be", "unbounded_input_read"},
                                                                           {"sanitizer", "width() is set on the stream before the extraction"}});
    return true;
  }
  bool VisitCStyleCastExpr(CStyleCastExpr *e) {
    if (!main_file(e->getBeginLoc()) || !e->getType()->isPointerType() || e->getBeginLoc().isMacroID()) return true;
    if (auto *lit = dyn_cast<IntegerLiteral>(e->getSubExpr()->IgnoreParenImpCasts()))
      if (!lit->getValue().isNullValue()) emit(e->getBeginLoc(), "fixed_address_pointer", llvm::json::Object{{"address", int64_t(lit->getValue().getZExtValue())}});
    return true;
  }
  bool VisitCXXCatchStmt(CXXCatchStmt *s) {
    if (main_file(s->getBeginLoc()) && (!s->getExceptionDecl() || is_std_exception(s->getCaughtType())))
      emit(s->getBeginLoc(), "generic_catch", llvm::json::Object{{"construct", s->getExceptionDecl() ? "catch std::exception" : "catch (...)"}});
    if (main_file(s->getBeginLoc()) && empty_block(s->getHandlerBlock())) {
      auto *blk = cast<CompoundStmt>(s->getHandlerBlock());
      for (auto l : {s->getBeginLoc(), blk->getLBracLoc(), blk->getRBracLoc()}) emit(l, "error_ignored", llvm::json::Object{{"construct", "empty_catch"}});
    }
    return true;
  }
  // A string the expression denotes for certain: a literal, or a local array initialised from one and only
  // read afterwards (passed to read-only string routines).
  Optional<std::string> const_string(const Expr *e) {
    e = e->IgnoreParenImpCasts();
    if (auto *sl = dyn_cast<StringLiteral>(e)) return sl->getString().str();
    auto *v = var_of(e);
    if (!v || !v->getType()->isArrayType() || !v->hasLocalStorage() || !v->getInit() || !cur_fn || !cur_fn->hasBody()) return None;
    auto *sl = dyn_cast<StringLiteral>(v->getInit()->IgnoreParenImpCasts());
    if (!sl) return None;
    struct Uses : RecursiveASTVisitor<Uses> {
      const VarDecl *v; bool other = false; std::set<const DeclRefExpr *> ok;
      bool VisitCallExpr(CallExpr *ce) {
        auto *f = ce->getDirectCallee(); StringRef n = f && f->getIdentifier() ? f->getName() : "";
        static const std::set<std::string> ro = {"strcmp", "strncmp", "strlen", "puts", "printf", "printLine", "wcscmp", "wcslen", "strchr", "strstr"};
        for (unsigned k = 0; k < ce->getNumArgs(); ++k) if (auto *d = dyn_cast<DeclRefExpr>(ce->getArg(k)->IgnoreParenImpCasts()))
          if (d->getDecl() == v && ro.count(n.str()) && !(n == "printf" && k > 0)) ok.insert(d);
        return true;
      }
      bool VisitDeclRefExpr(DeclRefExpr *d) { if (d->getDecl() == v && !ok.count(d)) other = true; return true; }
    } u; u.v = v;
    u.TraverseStmt(cur_fn->getBody());
    // a second pass: VisitCallExpr runs before the DeclRefExprs it marks, so recount
    Uses u2; u2.v = v; u2.ok = u.ok; u2.TraverseStmt(cur_fn->getBody());
    if (u2.other) return None;
    return sl->getString().str();
  }
  Optional<bool> constant_condition(const Expr *e) {
    if (!e || e->isValueDependent() || e->isTypeDependent()) return None;
    bool b = false;
    if (e->EvaluateAsBooleanCondition(b, c)) return b;
    // strcmp(x, y) ==/!= 0 with both strings known
    if (auto *bo = dyn_cast<BinaryOperator>(e->IgnoreParenImpCasts())) if (bo->isEqualityOp()) {
      const Expr *call = bo->getLHS()->IgnoreParenImpCasts(), *zero = bo->getRHS();
      Expr::EvalResult z;
      if (!isa<CallExpr>(call)) { call = bo->getRHS()->IgnoreParenImpCasts(); zero = bo->getLHS(); }
      auto *ce = dyn_cast<CallExpr>(call);
      if (ce && ce->getDirectCallee() && ce->getNumArgs() == 2 && zero->EvaluateAsInt(z, c) && z.Val.getInt() == 0) {
        StringRef n = ident(ce->getDirectCallee());
        if (n == "strcmp" || n == "wcscmp") {
          auto a = const_string(ce->getArg(0)), b2 = const_string(ce->getArg(1));
          if (a && b2) { bool eq = *a == *b2; return bo->getOpcode() == BO_EQ ? eq : !eq; }
        }
      }
    }
    return None;
  }
  bool VisitIfStmt(IfStmt *s) {
    if (!main_file(s->getBeginLoc())) return true;
    condition(s->getCond());
    if (!s->getBeginLoc().isMacroID() && !s->isConstexpr()) if (auto v = constant_condition(s->getCond()))
      emit(s->getBeginLoc(), *v ? "condition_always_true" : "condition_always_false", llvm::json::Object{{"evaluated", "at compile time"}});
    if (s->getBeginLoc().isMacroID()) return true;
    if (empty_block(s->getThen())) {
      if (tests_failure(s->getCond())) {
        auto *blk = cast<CompoundStmt>(s->getThen());
        for (auto l : {s->getBeginLoc(), blk->getLBracLoc(), blk->getRBracLoc()})
          emit(l, "error_ignored", llvm::json::Object{{"construct", "empty_branch_of_failure_test"}});
      }
      else emit(s->getBeginLoc(), "empty_block", llvm::json::Object{{"construct", "if"}});
    }
    if (s->getElse() && empty_block(s->getElse())) emit(s->getElseLoc(), "empty_block", llvm::json::Object{{"construct", "else"}});
    return true;
  }
  bool VisitWhileStmt(WhileStmt *s) {
    if (!main_file(s->getBeginLoc())) return true;
    condition(s->getCond());
    if (!s->getBeginLoc().isMacroID() && empty_block(s->getBody())) emit(s->getBeginLoc(), "empty_block", llvm::json::Object{{"construct", "while"}});
    return true;
  }
  bool VisitDoStmt(DoStmt *s) { if (main_file(s->getBeginLoc())) condition(s->getCond()); return true; }
  bool VisitForStmt(ForStmt *s) {
    if (!main_file(s->getBeginLoc())) return true;
    condition(s->getCond());
    if (!s->getBeginLoc().isMacroID() && empty_block(s->getBody())) emit(s->getBeginLoc(), "empty_block", llvm::json::Object{{"construct", "for"}});
    return true;
  }
  bool VisitCompoundStmt(CompoundStmt *cs) {
    if (!main_file(cs->getBeginLoc())) return true;
    for (auto *s0 : cs->body()) {
      const Stmt *s = s0;          // the statement a label (case, default, goto label) introduces
      while (true) {
        if (auto *sc = dyn_cast<SwitchCase>(s)) { s = sc->getSubStmt(); continue; }
        if (auto *ls = dyn_cast<LabelStmt>(s)) { s = ls->getSubStmt(); continue; }
        break;
      }
      if (auto *e = dyn_cast<Expr>(s)) {
        auto *b = dyn_cast<BinaryOperator>(e->IgnoreParens());
        if (b && b->isComparisonOp() && !b->getBeginLoc().isMacroID()) emit(b->getOperatorLoc(), "comparison_as_statement");
        else if (!e->getBeginLoc().isMacroID() && !isa<CStyleCastExpr>(e->IgnoreParens()) && !e->HasSideEffects(c) &&
                 !e->getType()->isVoidType() && !e->isValueDependent() && !e->isTypeDependent())
          emit(e->getBeginLoc(), "no_effect_statement");
        // x = x
        if (b && b->getOpcode() == BO_Assign && !b->getBeginLoc().isMacroID()) {
          auto *l = dyn_cast<DeclRefExpr>(b->getLHS()->IgnoreParenImpCasts()), *r = dyn_cast<DeclRefExpr>(b->getRHS()->IgnoreParenImpCasts());
          if (l && r && l->getDecl() == r->getDecl() && !l->getType().isVolatileQualified())
            emit(b->getOperatorLoc(), "self_assignment");
        }
      }
      // A stand-alone ';' or '{}' among the statements of a block.
      if (auto *ns = dyn_cast<NullStmt>(s)) if (!ns->hasLeadingEmptyMacro() && !ns->getSemiLoc().isMacroID() && s == s0) {
        // Not the ';' after a macro invocation whose expansion already ends the statement: DBG(x);
        const Stmt *prev = nullptr;
        for (auto *x : cs->body()) { if (x == s0) break; prev = x; }
        if (!prev || !prev->getEndLoc().isMacroID()) emit(ns->getSemiLoc(), "empty_statement");
      }
      if (empty_block(s) && !s->getBeginLoc().isMacroID()) emit(s->getBeginLoc(), "empty_block", llvm::json::Object{{"construct", "block"}});
      if (auto *i = dyn_cast<IfStmt>(s)) {
        if (i->getElse()) indentation(i, i->getElse(), cs); else indentation(i, i->getThen(), cs);
      }
      if (auto *w = dyn_cast<WhileStmt>(s)) indentation(w, w->getBody(), cs);
      if (auto *f = dyn_cast<ForStmt>(s)) indentation(f, f->getBody(), cs);
    }
    return true;
  }
  bool VisitSwitchStmt(SwitchStmt *s) {
    if (!main_file(s->getBeginLoc()) || s->getBeginLoc().isMacroID()) return true;
    QualType t = s->getCond()->IgnoreParenImpCasts()->getType();
    bool has_default = false;
    for (auto *sc = s->getSwitchCaseList(); sc; sc = sc->getNextSwitchCase()) if (isa<DefaultStmt>(sc)) has_default = true;
    // A switch whose every label is followed only by break does nothing.
    {
      bool all_empty = true, any = false;
      for (auto *sc = s->getSwitchCaseList(); sc; sc = sc->getNextSwitchCase()) {
        any = true;
        const Stmt *x = sc; while (auto *y = dyn_cast<SwitchCase>(x)) x = y->getSubStmt();
        if (!isa<BreakStmt>(x)) all_empty = false;
      }
      if (any && all_empty) {
        emit(s->getBeginLoc(), "empty_block", llvm::json::Object{{"construct", "switch_with_only_empty_cases"}});
        for (auto *sc = s->getSwitchCaseList(); sc; sc = sc->getNextSwitchCase())
          emit(sc->getKeywordLoc(), "empty_block", llvm::json::Object{{"construct", "switch_with_only_empty_cases"}});
      }
    }
    if (!has_default && t->isIntegerType() && !t->isEnumeralType()) {
      emit(s->getBeginLoc(), "switch_without_default");
      if (auto *b = dyn_cast<CompoundStmt>(s->getBody())) emit(b->getRBracLoc(), "switch_without_default", llvm::json::Object{{"at", "end_of_switch"}});
    }
    // Fall-through between labels of the switch's own compound body.
    auto *body = dyn_cast<CompoundStmt>(s->getBody());
    if (!body) return true;
    const SwitchCase *open = nullptr; const Stmt *last = nullptr;
    auto label_chain_last = [](const Stmt *x) {          // case 1: case 2: stmt  -> stmt
      while (auto *sc = dyn_cast<SwitchCase>(x)) x = sc->getSubStmt();
      return x;
    };
    for (auto *st : body->body()) {
      if (auto *sc = dyn_cast<SwitchCase>(st)) {
        const Stmt *inner = label_chain_last(sc);
        (void)0;
        if (open && last && completes(last)) {
          emit(sc->getKeywordLoc(), "case_fall_through", llvm::json::Object{{"from_line", int64_t(line(open->getKeywordLoc()))}});
          emit(open->getKeywordLoc(), "case_fall_through", llvm::json::Object{{"into_line", int64_t(line(sc->getKeywordLoc()))}});
        }
        open = sc; last = inner;
        if (isa<NullStmt>(inner)) last = nullptr;
        continue;
      }
      if (open) last = st;
    }
    return true;
  }
  // Does integer expression e multiply by sizeof(T) with sizeof(T) == bytes?
  bool scaled_by(const Expr *e, int64_t bytes, unsigned d = 0) {
    if (d > 4 || !e) return false;
    e = e->IgnoreParenImpCasts();
    if (auto *so = dyn_cast<UnaryExprOrTypeTraitExpr>(e)) if (so->getKind() == UETT_SizeOf) {
      QualType t = so->getTypeOfArgument();
      return !t->isIncompleteType() && !t->isDependentType() && c.getTypeSizeInChars(t).getQuantity() == bytes;
    }
    if (auto *m = dyn_cast<BinaryOperator>(e)) if (m->getOpcode() == BO_Mul) return scaled_by(m->getLHS(), bytes, d + 1) || scaled_by(m->getRHS(), bytes, d + 1);
    return false;
  }
  bool VisitBinaryOperator(BinaryOperator *b) {
    if (main_file(b->getBeginLoc()) && !b->getBeginLoc().isMacroID()) {
      // CWE 468: pointer + n * sizeof(*pointer): the offset is scaled twice.
      if ((b->getOpcode() == BO_Add || b->getOpcode() == BO_Sub) && b->getLHS()->getType()->isPointerType()) {
        QualType pt = b->getLHS()->getType()->getPointeeType();
        if (!pt->isIncompleteType() && !pt->isVoidType() && !pt->isDependentType()) {
          int64_t sz = c.getTypeSizeInChars(pt).getQuantity();
          if (sz > 1 && scaled_by(b->getRHS(), sz)) emit(b->getOperatorLoc(), "pointer_offset_scaled_twice", llvm::json::Object{{"element_bytes", sz}});
        }
      }
      // CWE 480: a function designator compared with NULL (always unequal).
      if (b->isEqualityOp()) for (auto *side : {b->getLHS(), b->getRHS()}) {
        auto *other = side == b->getLHS() ? b->getRHS() : b->getLHS();
        auto *d = dyn_cast<DeclRefExpr>(side->IgnoreParenImpCasts());
        if (d && isa<FunctionDecl>(d->getDecl()) && other->isNullPointerConstant(c, Expr::NPC_ValueDependentIsNull))
          emit(b->getOperatorLoc(), "function_address_compared", llvm::json::Object{{"function", d->getDecl()->getNameAsString()}});
      }
    }
    if (b->getOpcode() != BO_Assign || !main_file(b->getBeginLoc())) return true;
    auto *lhs = dyn_cast<DeclRefExpr>(b->getLHS()->IgnoreParenImpCasts());
    if (!lhs || !lhs->getType()->isPointerType()) return true;
    const Expr *rhs = b->getRHS()->IgnoreParenCasts();
    const Expr *size = nullptr;
    if (auto *ce = dyn_cast<CallExpr>(rhs)) if (auto *f = ce->getDirectCallee()) {
      StringRef n = ident(f);
      if ((n == "malloc" || n == "alloca" || n == "__builtin_alloca") && ce->getNumArgs() == 1) size = ce->getArg(0);
      if (n == "calloc" && ce->getNumArgs() == 2) size = ce->getArg(1);
      if (n == "realloc" && ce->getNumArgs() == 2) size = ce->getArg(1);
    }
    if (!size) return true;
    auto *so = dyn_cast<UnaryExprOrTypeTraitExpr>(size->IgnoreParenImpCasts());
    if (!so || so->getKind() != UETT_SizeOf || so->isArgumentType()) return true;
    auto *arg = dyn_cast<DeclRefExpr>(so->getArgumentExpr()->IgnoreParens());
    if (!arg || arg->getDecl() != lhs->getDecl()) return true;
    QualType pointee = lhs->getType()->getPointeeType();
    if (pointee->isVoidType() || pointee->isIncompleteType()) return true;
    if (c.getTypeSizeInChars(pointee) == c.getTypeSizeInChars(lhs->getType())) return true;   // e.g. a pointer to pointers
    emit(so->getBeginLoc(), "sizeof_pointer_allocation", llvm::json::Object{
        {"pointer_bytes", int64_t(c.getTypeSizeInChars(lhs->getType()).getQuantity())},
        {"pointee_bytes", int64_t(c.getTypeSizeInChars(pointee).getQuantity())}});
    return true;
  }
};

// Comments the preprocessor sees (not those in skipped #if regions).
struct Comments : CommentHandler {
  std::vector<SourceRange> ranges;
  bool HandleComment(Preprocessor &, SourceRange r) override { ranges.push_back(r); return false; }
};
class Consumer : public ASTConsumer {
  Comments &cm;
public:
  explicit Consumer(Comments &cm) : cm(cm) {}
  void HandleTranslationUnit(ASTContext &c) override {
    Facts(c).TraverseDecl(c.getTranslationUnitDecl());
    // Suspicious words in comments written inside a function body of the main file.
    auto &sm = c.getSourceManager();
    std::vector<SourceRange> bodies;
    struct Bodies : RecursiveASTVisitor<Bodies> {
      SourceManager &sm; std::vector<SourceRange> &out;
      Bodies(SourceManager &sm, std::vector<SourceRange> &o) : sm(sm), out(o) {}
      bool VisitFunctionDecl(FunctionDecl *f) {
        if (f->doesThisDeclarationHaveABody() && sm.isWrittenInMainFile(sm.getExpansionLoc(f->getBody()->getBeginLoc())))
          out.push_back(f->getBody()->getSourceRange());
        return true;
      }
    } bv(sm, bodies);
    bv.TraverseDecl(c.getTranslationUnitDecl());
    static const char *words[] = {"BUG", "FIXME", "HACK", "LATER", "TODO", "XXX"};
    for (auto &r : cm.ranges) {
      if (!sm.isWrittenInMainFile(r.getBegin())) continue;
      bool inside = false;
      for (auto &b : bodies) if (!sm.isBeforeInTranslationUnit(r.getBegin(), b.getBegin()) && sm.isBeforeInTranslationUnit(r.getBegin(), b.getEnd())) inside = true;
      if (!inside) continue;
      bool bad = false;
      StringRef text = Lexer::getSourceText(CharSourceRange::getCharRange(r), sm, c.getLangOpts(), &bad);
      if (bad) continue;
      unsigned line0 = sm.getSpellingLineNumber(r.getBegin());
      size_t pos = 0; unsigned k = 0;
      for (StringRef part : [&] { SmallVector<StringRef, 8> v; text.split(v, '\n'); return v; }()) {
        for (auto *w : words) {
          size_t at = part.find(w);
          while (at != StringRef::npos) {
            size_t e = at + strlen(w);
            bool lb = at == 0 || !(isalnum((unsigned char)part[at - 1]) || part[at - 1] == '_');
            bool rb = e >= part.size() || !(isalnum((unsigned char)part[e]) || part[e] == '_');
            if (lb && rb) break;
            at = part.find(w, e);
          }
          if (at != StringRef::npos) {
            PresumedLoc p = sm.getPresumedLoc(r.getBegin());
            out.push_back(llvm::json::Object{{"kind", "suspicious_comment"}, {"word", w},
                                             {"where", llvm::json::Array{p.getFilename(), int64_t(line0 + k), 0}}});
            break;
          }
        }
        ++k; (void)pos;
      }
    }
  }
};
class Action : public ASTFrontendAction {
  Comments cm;
public:
  bool BeginSourceFileAction(CompilerInstance &ci) override { ci.getPreprocessor().addCommentHandler(&cm); return true; }
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &, StringRef) override { return std::make_unique<Consumer>(cm); }
};

int main(int argc, char **argv) {
  if (argc < 3 || StringRef(argv[2]) != "--") { llvm::errs() << "usage: typed-syntax FILE -- flags\n"; return 2; }
  std::vector<std::string> flags(argv + 3, argv + argc);
  FixedCompilationDatabase db(".", flags);
  ClangTool tool(db, {argv[1]});
  tool.setDiagnosticConsumer(new IgnoringDiagConsumer());
  int rc = tool.run(newFrontendActionFactory<Action>().get());
  llvm::outs() << llvm::json::Value(std::move(out)) << "\n";
  return rc;
}
