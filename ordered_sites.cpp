// Normal-return, direct-call control-flow summaries. Does not decide value flow.
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
#include <array>
#include <deque>
#include <map>
#include <set>
using namespace llvm;

namespace {
enum { Unseen=1, Seen=2, SawSource=4, SawSink=8, SawOrdered=16 };
struct Op { bool src=false, sink=false, stops=false; int callee=-1; };
struct Block { std::vector<Op> ops; std::vector<unsigned> next; bool ret=false; };
using Body=std::vector<Block>;
using Summary=std::array<unsigned,2>; // phase on entry -> return phases + events before any exit

struct Matcher {
  std::string file; unsigned line=0; std::set<std::string> names; bool externalOnly=true;
  bool read(const json::Object *obj) {
    if (!obj) return false;
    if (auto path=obj->getString("file")) {
      auto n=obj->getInteger("line");
      if (!n || *n<=0 || uint64_t(*n)>UINT32_MAX || !sys::path::is_absolute(*path)) return false;
      file=path->str();line=*n;
    }
    auto ns=obj->getArray("externs");
    if(auto calls=obj->getArray("calls")) {if(ns) return false; ns=calls;externalOnly=false;}
    if (ns) {
      if (ns->empty()) return false;
      for(auto &v:*ns) { auto s=v.getAsString(); if(!s) return false;names.insert(s->str()); }
    }
    return line || !names.empty();
  }
  bool matches(const Instruction &i,const Function *target) const {
    if (!names.empty() && (!target || (externalOnly && !target->isDeclaration()) || !names.count(target->getName().str()))) return false;
    if (!line) return true;
    auto d=i.getDebugLoc();
    if (!d || d.getLine()!=line) return false;
    SmallString<256> p;
    if (!sys::path::is_absolute(d->getFilename())) p=d->getDirectory();
    sys::path::append(p,d->getFilename());sys::path::remove_dots(p,true);
    return p==file;
  }
};

unsigned evaluate(const Body &body,unsigned entry,const std::vector<Summary> &table) {
  std::vector<unsigned> arrived(body.size());
  std::deque<std::pair<unsigned,unsigned>> pending;
  auto push=[&](unsigned block,unsigned phase) {
    phase &= ~arrived[block];
    if(phase) { arrived[block]|=phase; pending.emplace_back(block,phase); }
  };
  push(0,entry);
  unsigned out=0;
  while(!pending.empty()) {
    auto item=pending.front();pending.pop_front();auto &b=body[item.first];unsigned phase=item.second;
    for(auto &op:b.ops) {
      if(op.sink) {out|=SawSink;if(phase&Seen) out|=SawOrdered;}
      if(op.src) {out|=SawSource;phase=Seen;}
      if(op.callee>=0) {
        unsigned child=0;
        for(unsigned x=0;x<2;++x) if(phase&(1u<<x)) child|=table[op.callee][x];
        out|=child&~3u;phase=child&3u;
      }
      if(op.stops) phase=0;
      if(!phase) break;
    }
    if(!phase) continue;
    if(b.ret) out|=phase;
    for(unsigned dst:b.next) push(dst,phase);
  }
  return out;
}

bool driverName(StringRef f,StringRef role) {
  return f==role || f.endswith(("_"+role).str()) ||
    (f.startswith("_Z") && f.endswith(std::to_string(role.size())+role.str()+"Ev"));
}

bool query(Module &m,const json::Object &q,json::Object &result) {
  Matcher source,sink;
  if (!source.read(q.getObject("source")) || !sink.read(q.getObject("sink"))) return false;
  auto root=q.getString("root");
  auto role=q.getString("driver_role");
  bool all=q.getBoolean("all_defined_entries").getValueOr(false);
  if (unsigned(bool(root))+unsigned(bool(role))+unsigned(all)!=1) return false;
  Function *entry=nullptr;
  if(root) entry=m.getFunction(*root);
  else if(role) {
    auto main=m.getFunction("main");
    if(!main || (*role!="good" && *role!="bad")) return false;
    std::set<Function*> choices;
    for(auto &b:*main) for(auto &i:b) if(auto *c=dyn_cast<CallBase>(&i))
      if(auto *f=dyn_cast<Function>(c->getCalledOperand()->stripPointerCasts()))
        if(!f->isDeclaration() && driverName(f->getName(),*role)) choices.insert(f);
    if(choices.size()==1) entry=*choices.begin();
  }
  if(!all && (!entry || entry->isDeclaration())) { result["status"]="entry_unresolved";return true; }
  std::map<const Function*,unsigned> ids;
  for(auto &f:m) if(!f.isDeclaration()) {unsigned id=ids.size();ids.emplace(&f,id);}
  std::vector<Body> bodies(ids.size());std::vector<std::set<unsigned>> callers(ids.size());
  unsigned opaque=0, omitted=0;
  for(auto pair:ids) {
    const Function &f=*pair.first;unsigned id=pair.second;
    std::map<const BasicBlock*,unsigned> blocks;
    for(auto &b:f) {unsigned n=blocks.size();blocks.emplace(&b,n);}
    auto &body=bodies[id];body.resize(blocks.size());
    for(auto &b:f) {
      auto &dst=body[blocks.at(&b)];
      for(auto &i:b) {
        Op op;
        auto *c=dyn_cast<CallBase>(&i);
        auto *target=c?dyn_cast<Function>(c->getCalledOperand()->stripPointerCasts()):nullptr;
        op.src=source.matches(i,target);op.sink=sink.matches(i,target);
        if(c) {
          if(target && !target->isDeclaration()) {op.callee=ids.at(target);callers[op.callee].insert(id);}
          else if(!target) ++opaque;
          op.stops=c->doesNotReturn() || isa<CallBrInst>(c);
        }
        if(op.src || op.sink || op.stops || op.callee>=0) dst.ops.push_back(op);
      }
      auto *t=b.getTerminator();dst.ret=isa<ReturnInst>(t);
      auto edge=[&](const BasicBlock *next){dst.next.push_back(blocks.at(next));};
      if(auto *v=dyn_cast<InvokeInst>(t)) {edge(v->getNormalDest());++omitted;}
      else if(auto *br=dyn_cast<BranchInst>(t)) {
        auto *value=br->isConditional()?dyn_cast<ConstantInt>(br->getCondition()):nullptr;
        if(value) edge(br->getSuccessor(value->isZero()?1:0)); else for(auto *s:successors(&b)) edge(s);
      } else if(auto *sw=dyn_cast<SwitchInst>(t)) {
        if(auto *v=dyn_cast<ConstantInt>(sw->getCondition())) edge(sw->findCaseValue(v)->getCaseSuccessor());
        else for(auto *s:successors(&b)) edge(s);
      } else if(!dst.ret && !isa<UnreachableInst>(t)) ++omitted;
    }
  }
  std::vector<Summary> table(ids.size(),Summary{0,0});
  std::vector<bool> queued(ids.size(),true);
  std::deque<unsigned> todo;for(unsigned i=0;i<ids.size();++i) todo.push_back(i);
  while(!todo.empty()) {
    unsigned id=todo.front();todo.pop_front();queued[id]=false;
    Summary s={evaluate(bodies[id],Unseen,table),evaluate(bodies[id],Seen,table)};
    if(s==table[id]) continue;
    table[id]=s;
    for(unsigned f:callers[id]) if(!queued[f]) {todo.push_back(f);queued[f]=true;}
  }
  unsigned facts=0,both=0,ordered=0,count=0;
  std::set<std::string> eligible;
  bool list=q.getBoolean("list_ordered_entries").getValueOr(false);
  for(auto pair:ids) if(all || pair.first==entry) {
    unsigned one=table[pair.second][0];
    ++count;facts|=one;
    both+=((one&(SawSource|SawSink))==(SawSource|SawSink));ordered+=bool(one&SawOrdered);
    if(list && (one&SawOrdered)) eligible.insert(pair.first->getName().str());
  }
  if(list) {json::Array names;for(auto &name:eligible) names.push_back(name);result["ordered_entries"]=std::move(names);}
  result["entries"]=int64_t(count);result["entries_with_both"]=int64_t(both);
  result["entries_with_order"]=int64_t(ordered);
  result["status"]="evaluated";result["source_reachable"]=bool(facts&SawSource);
  result["sink_reachable"]=bool(facts&SawSink);result["ordered"]=bool(facts&SawOrdered);
  result["normal_return_possible"]=bool(facts&3);result["indirect_calls_in_module"]=int64_t(opaque);
  result["omitted_terminators_or_unwinds_in_module"]=int64_t(omitted);
  return true;
}
}

int main(int argc,char **argv) {
  if(argc!=2) return 2;
  LLVMContext ctx;SMDiagnostic err;auto m=parseIRFile(argv[1],err,ctx);
  if(!m) {err.print(argv[0],errs());return 2;}
  auto input=MemoryBuffer::getSTDIN();if(!input) return 2;
  auto requests=json::parse((*input)->getBuffer());if(!requests) {consumeError(requests.takeError());return 2;}
  auto *qs=requests->getAsArray();if(!qs) return 2;
  json::Array answers;
  for(auto &v:*qs) {json::Object answer;if(!v.getAsObject() || !query(*m,*v.getAsObject(),answer)) return 2;
    answers.push_back(std::move(answer));}
  outs()<<json::Value(std::move(answers))<<"\n";
}
