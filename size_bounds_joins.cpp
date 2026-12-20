// Conservative, sink-local allocation arithmetic evidence; never certifies an entire flow.
// Clone of size_bounds.cpp built as build/size-bounds-joins: identical except
// that it uses write_bounds_joins.h (whole-object capacity for raw byte
// transfers, statically dead arms skipped). The original is unchanged.
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Frontend/FrontendActions.h"
#include "clang/Tooling/CompilationDatabase.h"
#include "clang/Tooling/Tooling.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include "write_bounds_joins.h"
#include "token_lines.h"
using namespace clang;
using namespace tooling;
using U = unsigned __int128;

struct Bound {
  bool valid=false, variable=false, arithmetic=false;
  U upper=0;
};

class Bounds : public RecursiveASTVisitor<Bounds> {
  ASTContext &c;
  U limit(QualType t) const {
    const unsigned w=c.getIntWidth(t);
    return (U(1)<<(w-t->isSignedIntegerType()))-1;
  }
  Bound expr(const Expr *e) const {
    if (!e || e->isTypeDependent() || e->isValueDependent()) return {};
    e=e->IgnoreParens();
    QualType t=e->getType();
    if (!t->isIntegerType() || c.getIntWidth(t)>64) return {};
    if (const auto *i=dyn_cast<IntegerLiteral>(e))
      return {true,false,false,i->getValue().getZExtValue()};
    if (const auto *s=dyn_cast<UnaryExprOrTypeTraitExpr>(e)) {
      if (s->getKind()!=UETT_SizeOf || s->getTypeOfArgument()->isVariablyModifiedType() ||
          s->getTypeOfArgument()->isIncompleteType()) return {};
      return {true,false,false,U(c.getTypeSizeInChars(s->getTypeOfArgument()).getQuantity())};
    }
    if (const auto *cast=dyn_cast<CastExpr>(e)) {
      Bound r=expr(cast->getSubExpr());
      if (!r.valid || r.upper>limit(t)) return {};
      switch (cast->getCastKind()) {
        case CK_LValueToRValue: case CK_NoOp: case CK_IntegralCast: return r;
        default: return {};
      }
    }
    if (isa<DeclRefExpr>(e) || isa<MemberExpr>(e)) {
      if (!t->isUnsignedIntegerType()) return {};
      return {true,true,false,limit(t)};
    }
    if (const auto *b=dyn_cast<BinaryOperator>(e)) {
      if (b->getOpcode()!=BO_Mul && b->getOpcode()!=BO_Add) return {};
      Bound l=expr(b->getLHS()), r=expr(b->getRHS());
      if (!l.valid || !r.valid) return {};
      U hi=b->getOpcode()==BO_Mul ? l.upper*r.upper : l.upper+r.upper;
      if (hi<=limit(t)) return {true,l.variable||r.variable,true,hi};
    }
    return {};
  }
  void site(SourceLocation loc, StringRef api, Bound b) {
    auto &sm=c.getSourceManager();
    loc=sm.getExpansionLoc(loc);
    if (!loc.isValid() || sm.isInSystemHeader(loc)) return;
    llvm::json::Object o;
    o["file"]=sm.getFilename(loc);
    o["line"]=int64_t(sm.getSpellingLineNumber(loc));
    o["column"]=int64_t(sm.getSpellingColumnNumber(loc));
    o["api"]=api;
    bool evidence=b.valid && b.variable && b.arithmetic && b.upper<=limit(c.getSizeType());
    o["bounded_local_arithmetic"]=evidence;
    if (evidence) o["max_bytes"]=std::to_string(uint64_t(b.upper));
    llvm::outs()<<llvm::json::Value(std::move(o))<<"\n";
  }
public:
  explicit Bounds(ASTContext &ctx):c(ctx){}
  bool VisitCallExpr(CallExpr *call) {
    const auto *f=call->getDirectCallee();
    if (!f || !f->getIdentifier() || !f->getBuiltinID()) return true;
    auto name=f->getName();
    if (name=="malloc" && call->getNumArgs()==1) site(call->getBeginLoc(),name,expr(call->getArg(0)));
    if (name=="realloc" && call->getNumArgs()==2) site(call->getBeginLoc(),name,expr(call->getArg(1)));
    return true;
  }
  bool VisitCXXNewExpr(CXXNewExpr *e) {
    if (!e->isArray() || !e->getArraySize() || !*e->getArraySize()) return true;
    Bound r=expr(*e->getArraySize());
    auto t=e->getAllocatedType();
    if (t->isDependentType() || t->isIncompleteType() || t->isVariablyModifiedType() ||
        !c.getBaseElementType(t)->isScalarType() || e->getNumPlacementArgs() ||
        !e->getOperatorNew() || !e->getOperatorNew()->isReplaceableGlobalAllocationFunction()) r.valid=false;
    if (r.valid) {
      auto bytes=c.getTypeSizeInChars(t).getQuantity();
      r.upper*=U(bytes);
      r.arithmetic|=bytes>1;
    }
    site(e->getBeginLoc(),"new[]",r);
    return true;
  }
};
class Consumer : public ASTConsumer {
  void HandleTranslationUnit(ASTContext &c) override { Bounds(c).TraverseDecl(c.getTranslationUnitDecl()); }
};
class Action : public ASTFrontendAction {
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &,StringRef) override {
    return std::make_unique<Consumer>();
  }
};
static bool compareWrites=false, compareReturns=false,compareIntervals=false;
class WriteConsumer : public ASTConsumer {
  void HandleTranslationUnit(ASTContext &c) override {
    if(compareIntervals) {
      for(bool on:{false,true}) {
        leesa::CallStringInputs callers(c,true,on);
        callers.TraverseDecl(c.getTranslationUnitDecl());
        leesa::WriteBounds(c,true,false,&callers,true,on?"interval":"baseline",on).TraverseDecl(c.getTranslationUnitDecl());
      }
      return;
    }
    if(compareReturns) {
      for(bool enabled:{false,true}) {
        leesa::CallStringInputs callers(c,enabled);
        callers.TraverseDecl(c.getTranslationUnitDecl());
        leesa::WriteBounds(c,true,false,&callers,enabled,enabled?"returned":"baseline").TraverseDecl(c.getTranslationUnitDecl());
      }
      return;
    }
    if(compareWrites) leesa::WriteBounds(c,false,true).TraverseDecl(c.getTranslationUnitDecl());
    leesa::CallStringInputs callers(c);
    callers.TraverseDecl(c.getTranslationUnitDecl());
    leesa::WriteBounds(c,true,compareWrites,&callers).TraverseDecl(c.getTranslationUnitDecl());
  }
};
class WriteAction : public ASTFrontendAction {
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &,StringRef) override {
    return std::make_unique<WriteConsumer>();
  }
};
int main(int argc,char **argv) {
  if (argc<2) return 2;
  compareWrites=StringRef(argv[1])=="--compare-write-bounds";
  compareReturns=StringRef(argv[1])=="--compare-return-bounds";
  compareIntervals=StringRef(argv[1])=="--compare-length-intervals";
  bool writes=compareWrites || compareReturns || compareIntervals || StringRef(argv[1])=="--write-bounds";
  bool tokens=StringRef(argv[1])=="--token-lines";
  int input=(writes || tokens)?2:1;
  if(argc<=input) return 2;
  std::vector<std::string> flags(argv+input+1,argv+argc);
  FixedCompilationDatabase db(".",flags);
  llvm::IntrusiveRefCntPtr<llvm::vfs::FileSystem> fs=llvm::vfs::getRealFileSystem();
  for (size_t i=0;i<flags.size();++i) if (flags[i]=="-ivfsoverlay") {
    if (++i==flags.size()) return 2;
    auto buffer=llvm::MemoryBuffer::getFile(flags[i]);
    if (!buffer) return 2;
    auto next=llvm::vfs::getVFSFromYAML(std::move(*buffer),nullptr,flags[i],nullptr,fs);
    if (!next) return 2;
    fs=std::move(next);
  }
  ClangTool tool(db,{argv[input]},std::make_shared<PCHContainerOperations>(),fs);
  if(tokens) return tool.run(newFrontendActionFactory<leesa::TokenLineAction>().get());
  return writes?tool.run(newFrontendActionFactory<WriteAction>().get()):tool.run(newFrontendActionFactory<Action>().get());
}
