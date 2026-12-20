// Physical expansion coordinates, not presumed #line coordinates or source text.
#pragma once
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendAction.h"
#include "clang/Lex/Preprocessor.h"
#include "llvm/Support/JSON.h"
#include <map>
#include <set>

namespace leesa {
struct Lines { std::set<unsigned> any, nonDelimiter; };
using TokenLines=std::map<std::string,Lines>;
class EnteredFiles : public clang::PPCallbacks {
  clang::SourceManager &sm;
  TokenLines &files;
public:
  EnteredFiles(clang::SourceManager &s,TokenLines &f):sm(s),files(f){}
  void FileChanged(clang::SourceLocation loc, FileChangeReason why,
                   clang::SrcMgr::CharacteristicKind,clang::FileID) override {
    if(why!=EnterFile || loc.isInvalid() || sm.isInSystemHeader(loc)) return;
    auto name=sm.getFilename(sm.getExpansionLoc(loc));
    if(!name.empty()) files[name.str()];
  }
};

class TokenLineAction : public clang::PreprocessorFrontendAction {
  TokenLines files;
  void ExecuteAction() override {
    auto &pp=getCompilerInstance().getPreprocessor();
    auto &sm=pp.getSourceManager();
    pp.addPPCallbacks(std::make_unique<EnteredFiles>(sm,files));
    pp.EnterMainSourceFile();
    clang::Token tok;
    for(pp.Lex(tok); !tok.is(clang::tok::eof); pp.Lex(tok)) {
      auto loc=sm.getExpansionLoc(tok.getLocation());
      if(loc.isInvalid() || sm.isInSystemHeader(loc)) continue;
      auto name=sm.getFilename(loc);
      if(name.empty()) continue;
      auto &entry=files[name.str()];
      unsigned line=sm.getSpellingLineNumber(loc);
      entry.any.insert(line);
      if(!tok.isOneOf(clang::tok::l_paren,clang::tok::r_paren,clang::tok::l_brace,clang::tok::r_brace,
                      clang::tok::l_square,clang::tok::r_square,clang::tok::semi,clang::tok::colon,clang::tok::comma))
        entry.nonDelimiter.insert(line);
    }
    llvm::json::Object out;
    for(auto &f:files) {
      llvm::json::Array lines,other;
      for(auto n:f.second.any) lines.push_back(int64_t(n));
      for(auto n:f.second.nonDelimiter) other.push_back(int64_t(n));
      out[f.first]=llvm::json::Object{{"expanded",std::move(lines)},{"non_delimiter",std::move(other)}};
    }
    llvm::outs()<<llvm::json::Value(std::move(out))<<"\n";
  }
};
}
