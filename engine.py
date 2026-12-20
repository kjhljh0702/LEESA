"""Bounded execution prefixes over linked LLVM SSA. No target execution."""
from collections import Counter, defaultdict, namedtuple
from time import monotonic
import math
import struct
from worklist import CoverageQueue, TargetDistances, CorridorDistances, RootFairQueue, PhasedRootQueue
import intervals

Val = namedtuple("Val", "defs sources addresses symbol")
EMPTY = Val(frozenset(), frozenset(), frozenset(), None)


def join(values):
    vals = list(values)
    return Val(*(frozenset().union(*(v[i] for v in vals)) for i in range(3)),
               vals[0].symbol if vals and all(v.symbol == vals[0].symbol for v in vals) else None)


def operand(name, env):
    if name in env:
        return env[name]
    if name.startswith("@"):
        return EMPTY._replace(addresses=frozenset([(name, 0)]), symbol=name)
    if name in ("true", "false") or name.lstrip("-").isdigit():
        return EMPTY._replace(symbol=int(name) if name not in ("true","false") else int(name=="true"))
    return EMPTY


def overlaps(a, b):
    return (a[0] == "*" or b[0] == "*" or a[0] == b[0]) and (
        a[1] is None or b[1] is None or a[1] == b[1])


def switch_literal(name,frame):
    if name in ("true","false"): return int(name=="true")
    if name.lstrip("-").isdigit(): return int(name)
    return frame.get("switch_actuals",{}).get(name)


def switch_choices(ins, count, symbol):
    """Return original LLVM edge indices (zero is default), never renumber cases."""
    width=ins.get("operand_bits",0)
    if not 0<width<=128 or count>4097 or len(ins["operands"])!=count: return None
    possible=ins.get("switch_possible")
    if possible and any(type(i) is not int or not 0<=i<count for i in possible): return None
    allowed=set(possible) if possible else None
    if type(symbol) is int:
        mask=(1<<width)-1
        labels=ins["operands"][1:]
        def bits(s):
            return (int(s) if s not in ("true","false") else int(s=="true")) & mask
        try: edge=next((j for j,s in enumerate(labels,1) if bits(s)==(symbol & mask)),0)
        except ValueError: return allowed
        # Disagreement between facts must not eliminate every successor.
        if allowed is None or edge in allowed: return {edge}
    return allowed


def frame(fn, token, program, env):
    return dict(fn=fn, token=token, block=program[fn]["blocks"][0]["id"], i=0,
                env=env, pred=None, incoming={}, controls={}, visits=Counter())


def fork(s):
    # Values and PHI predecessor snapshots are immutable after publication.
    # Copy mutable frame maps, but not their (often large) provenance sets.
    stack=[dict(f, env=f["env"].copy(), controls=f["controls"].copy(),
                visits=f["visits"].copy()) for f in s["stack"]]
    child=dict(s, stack=stack, mem=s["mem"].copy(), constraints=s["constraints"].copy())
    if "releases" in s: child["releases"]=s["releases"].copy()
    return child


def heap_position(value):
    sym=value.symbol
    return sym if isinstance(sym,tuple) and sym[0]=="heap_ptr" else None


def concrete_cell(value):
    if len(value.addresses)!=1: return False
    base,offset=next(iter(value.addresses))
    return base!="*" and isinstance(offset,int)


def input_span(target,values):
    """Maximum potentially input-dependent bytes, not a successful read count."""
    indices={"fread":(1,2),"read":(2,),"pread":(2,),"recv":(2,),"recvfrom":(2,),"fgets":(1,)}.get(target)
    if indices is None or any(i>=len(values) or not isinstance(values[i].symbol,int)
                              or values[i].symbol<0 for i in indices): return None
    length=math.prod(values[i].symbol for i in indices)
    # One character is reserved for the terminating NUL.
    return max(0,length-1) if target=="fgets" else length


# Only the format operand, never the destination, byte count or formatted data.
# Entries are (zero-based index, fixed arity, variadic).
FORMAT_ABI={}
for _index,_names in enumerate(("printf wprintf", "fprintf fwprintf sprintf dprintf syslog",
                                 "snprintf swprintf")):
    for _name in _names.split():
        FORMAT_ABI[_name]=(_index,_index+1,True)
        FORMAT_ABI["v"+_name]=(_index,_index+2,False)


def format_operands(program):
    indices={fn:i for fn,(i,arity,variadic) in FORMAT_ABI.items() if fn in program
            and not program[fn]["blocks"] and len(program[fn]["args"])==arity
            and program[fn]["variadic"]==variadic}
    indices.update((fn,p["crt_format_index"]) for fn,p in program.items() if "crt_format_index" in p)
    return indices


def with_format_sinks(sinks,operands):
    existing={(r["function"],r["kind"],r["index"]) for r in sinks}
    return list(sinks)+[dict(function=f,kind="pointee",index=i) for f,i in operands.items()
                        if (f,"pointee",i) not in existing]


def sqrt_trunc_fact(literal):
    """A truncation fact, not a floating value. Require agreement under directed rounding."""
    try:
        if literal.startswith("0x") and len(literal)==18:
            value=struct.unpack(">d",bytes.fromhex(literal[2:]))[0]
        else:
            value=float(literal)
    except (ValueError,OverflowError):
        return None
    if not math.isfinite(value) or value<0: return None
    num,den=value.as_integer_ratio()
    floor=math.isqrt(num//den)
    if floor>=2**52: return None
    if floor*floor*den!=num:
        # If rounding up could reach the next integer, keep the result unknown.
        bits=struct.unpack(">Q",struct.pack(">d",float(floor+1)))[0]
        a,b=struct.unpack(">d",struct.pack(">Q",bits-1))[0].as_integer_ratio()
        if a*a*den < num*b*b: return None
    return ("nonnegative_fp_trunc",floor)


def integer_constant(ins,values):
    """Fold scalar known bit patterns only. Do not propagate a poison result."""
    width=ins.get("operand_bits",0)
    dest=ins.get("result_bits",0)
    if not (0<width<=128 and 0<dest<=128) or not values or not all(isinstance(v.symbol,int) for v in values):
        return None,None
    mask=(1<<width)-1
    def signed(x): return x-(1<<width) if x & (1<<(width-1)) else x
    op=ins["op"]
    x=values[0].symbol & mask
    if op in ("trunc","zext","sext"):
        return (signed(x) if op=="sext" else x) & ((1<<dest)-1),None
    if len(values)!=2: return None,None
    y=values[1].symbol & mask
    if op=="icmp":
        pred=ins["predicate"]
        if pred.startswith("s"): x,y=signed(x),signed(y)
        cmp={"eq":x==y,"ne":x!=y,"lt":x<y,"le":x<=y,"gt":x>y,"ge":x>=y}
        return int(cmp[pred.lstrip("su")]),None
    if op not in ("add","sub","mul"): return None,None
    def calc(a,b): return a+b if op=="add" else a-b if op=="sub" else a*b
    raw=calc(x,y)
    for flag,z,lo,hi in (("nsw",calc(signed(x),signed(y)),-(1<<(width-1)),(1<<(width-1))-1),
                         ("nuw",raw,0,mask)):
        if ins.get(flag) and not lo<=z<=hi:
            return None,"integer_underflow" if z<lo else "integer_overflow"
    return raw & mask,None


class Analysis:
    merge = staticmethod(join)
    scheduler = CoverageQueue

    def __init__(self, program, config, limits):
        self.format_indices=format_operands(program) if config.get("format_checks") else {}
        self.dirent_sources={r["function"] for r in config["sources"] if r["kind"]=="dirent_name"}
        if self.format_indices:
            config=dict(config,sinks=with_format_sinks(config["sinks"],self.format_indices))
        self.p, self.c, self.l = program, config, limits
        self.blocks = {(f,b["id"]):b for f,v in program.items() for b in v["blocks"]}
        self.nodes, self.deps, self.hits, self.src, self.sinks = [], defaultdict(set), [], {}, {}
        self.notes, self.cuts = Counter(), Counter()
        self.pruned = 0
        self.guard_checks, self.inconsistent_sinks = {}, set()
        self.bindings = []
        self.lifetime_events = []
        self.callee_lifetime_events = []
        self.arithmetic_events = []
        self.format_events = []
        self.write_payload_reads = {}
        self.deadline = min(monotonic()+limits.timeout,getattr(limits,"wall_deadline",float("inf")))
        self.search=getattr(limits,"search","guided")
        self.distances=TargetDistances(program,config) if self.search in ("guided","rootfair","phasefair") else None
        if self.search=="corridor": self.distances=CorridorDistances(program,config)

    def rules(self, side, fn, kind):
        return [r for r in self.c[side] if r["function"] == fn and r["kind"] == kind]

    def source(self, n, value, label):
        key = (n,label)
        self.src[key] = self.nodes[n]["site"]
        return value._replace(sources=value.sources | {key})

    def dep(self, n, val, typ="DATA_DEPENDENCY"):
        self.deps[n].update((d,typ) for d in val.defs if d != n)
        for d in val.defs:
            old=self.nodes[d]; fn,block,i=old["site"]
            if self.blocks[fn,block]["instructions"][i]["op"]=="ret" and d!=n:
                self.deps[n].add((d,"RETURN_VALUE"))

    def addresses(self, v):
        if v.addresses:
            return v.addresses
        self.notes["unknown_pointer"] += 1
        return {("*",None)}

    def read(self, mem, ptr):
        addresses = self.addresses(ptr)
        return join(v for k,v in mem.items() if any(overlaps(k,a) for a in addresses))

    def write(self, mem, ptr, val, weak=False):
        keys = self.addresses(ptr)
        for k in keys:
            mem[k] = (self.merge([mem.get(k,EMPTY), val]) if weak or len(keys)>1 or
                      k[0]=="*" or k[1] is None else val)

    def normal_return(self, s, f):
        if "invoke_cont" not in f: return True
        n, pred, dest = f.pop("invoke_cont")
        edge = (pred,dest)
        f["visits"][edge] += 1
        if f["visits"][edge] > self.l.max_loop_unroll+1:
            self.cuts["edge_visit_limit"] += 1
            return False
        f["controls"][pred] = n
        f.update(block=dest, i=0, pred=pred, incoming=f["env"].copy())
        s["branch"] = dict(at=n,successor=0,destination=dest,condition=None,outcome=None)
        s["transition"] = "INVOKE_NORMAL"
        return True

    def run(self):
        work=(PhasedRootQueue(self.scheduler,self.distances) if self.search=="phasefair" else
              RootFairQueue(self.scheduler,self.distances) if self.search=="rootfair" else
              self.scheduler(self.distances) if self.search!="dfs" else [])
        for entry in self.c["entries"]:
            args=self.p[entry]["args"]
            env={a: EMPTY._replace(symbol=("arg",entry,i)) for i,a in enumerate(args)}
            state=dict(stack=[frame(entry,0,self.p,env)], mem={}, constraints={},
                       prev=None, transition="ENTRY", depth=0,seen_source=False)
            if self.c.get("lifetime_checks"): state["releases"]={}
            work.append(state)
        while work:
            if monotonic()>self.deadline or len(self.nodes)>=self.l.max_states:
                self.cuts["timeout" if monotonic()>self.deadline else "max_states"]+=len(work)
                return
            s=work.pop()
            if s["depth"]>=self.l.max_depth:
                self.cuts["max_depth"]+=1
                continue
            stack=s["stack"]; f=stack[-1]; fn=f["fn"]; b=self.blocks[fn,f["block"]]
            i=f["i"]; ins=b["instructions"][i]; op=ins["op"]; n=len(self.nodes)
            site=(fn,b["id"],i)
            self.nodes.append(dict(id=n,site=site,context=f["token"],parent=s["prev"],transition=s["transition"]))
            if "branch" in s: self.nodes[n]["incoming_branch"]=s.pop("branch")
            if f["token"]:
                self.deps[n].add((f["token"]-1,"CALL_CONTEXT"))
            for ctrl in b["controllers"]:
                if ctrl in f["controls"]: self.deps[n].add((f["controls"][ctrl],"CONTROL_DEPENDENCY"))
            s.update(prev=n,transition="NEXT",depth=s["depth"]+1)
            env=f["env"]; mem=s["mem"]; args=self.p[fn]["args"]
            if i==0 and b["id"]==self.p[fn]["blocks"][0]["id"]:
                for rule in self.rules("sources",fn,"parameter"):
                    a=args[rule["index"]]
                    env[a]=self.source(n,env[a],("parameter",rule["index"]))._replace(defs=frozenset([n]))
                    s["seen_source"]=True
            raw=ins["operands"]
            v=[operand(x,env) for x in raw]
            if f["token"]:
                for formal in set(raw).intersection(args):
                    self.dep(n,env[formal],"PARAMETER_BINDING")
            out=self.merge(v)._replace(addresses=frozenset(),symbol=None)
            if op=="phi":
                k=ins["from"].index(f["pred"])
                v=[operand(raw[k],f["incoming"])]; out=v[0]
            if op not in ("call","invoke","callbr"):
                for a in v: self.dep(n,a)
            f["i"]+=1
            if op=="alloca":
                out=EMPTY._replace(addresses=frozenset([("alloc:"+str(n),0)]))
            elif op=="getelementptr":
                off=ins.get("offset")
                if off is None and self.c.get("string_models") and v[1:] and all(x.symbol==0 for x in v[1:]):
                    off=0
                out=out._replace(addresses=frozenset((a,None if k is None or off is None else k+off)
                                     for a,k in self.addresses(v[0])))
                hp=heap_position(v[0])
                if hp:
                    pos=hp[2]+off if isinstance(hp[2],int) and off is not None else ("offset_at",n)
                    out=out._replace(symbol=(hp[0],hp[1],pos))
            elif op in ("bitcast","addrspacecast","freeze"):
                out=v[0]
                if op=="bitcast" and isinstance(out.symbol,tuple) and out.symbol[0]=="nonnegative_fp_trunc":
                    out=out._replace(symbol=None)
            elif op in ("fptosi","fptoui") and self.c.get("integer_constants"):
                fact=v[0].symbol
                width=ins.get("result_bits",0)
                if isinstance(fact,tuple) and fact[0]=="nonnegative_fp_trunc" and 0<width<=128:
                    if fact[1] < (1<<(width-int(op=="fptosi"))): out=out._replace(symbol=fact[1])
            elif op=="load":
                if "releases" in s: self.heap_use(s,v[0],n,formal=ins.get("access_formal"),use="load")
                data=self.read(mem,v[0]); self.dep(n,data,"MEMORY_DEPENDENCY")
                out=data
                if self.c.get("constant_global_reads") and "local_integer_initializer" in ins:
                    out=out._replace(symbol=int(ins["local_integer_initializer"]))
                    self.notes["constant_global_reads"]+=1
            elif op=="store":
                if "releases" in s: self.heap_use(s,v[1],n,formal=ins.get("access_formal"),use="store")
                self.write(mem,v[1],v[0]._replace(defs=frozenset([n])))
            elif op=="icmp" and ins["predicate"] in ("eq","ne"):
                left,right=(a.symbol for a in v)
                if "releases" in s and any(raw[1-j]=="null" and heap_position(x) and x.symbol[2]==0 for j,x in enumerate(v)):
                    out=out._replace(symbol=int(ins["predicate"]=="ne"))
                elif left is not None and right is not None:
                    if (isinstance(left,int) and isinstance(right,int)) or left==right:
                        out=out._replace(symbol=int((left==right)==(ins["predicate"]=="eq")))
                    else:
                        out=out._replace(symbol=("cmp",tuple(sorted([repr(left),repr(right)])),ins["predicate"]))
            elif op=="icmp" and (self.c.get("guard_intervals") or self.c.get("audit_intervals")):
                condition=intervals.predicate(ins,v,f)
                if condition is not None: self.guard_checks[n]=condition
            elif op in ("call","invoke","callbr"):
                direct=ins.get("callee")
                targets=([direct] if direct else sorted({a[1:] for a,k in operand(
                    ins["callee_operand"],env).addresses if a.startswith("@") and k==0 and a[1:] in self.p}))
                if not direct: self.notes["indirect_call"]+=1
                if op=="callbr":
                    self.cuts["unsupported_"+op]+=1
                    continue
                if op=="invoke":
                    self.cuts["unexplored_exception_edge"]+=1
                    f["invoke_cont"]=(n,b["id"],b["successors"][0])
                for j,target in enumerate(targets or [None]):
                    branch=fork(s) if j+1<len(targets) else s
                    caller=branch["stack"][-1]
                    if self.call(branch,target,v,n,ins) and (
                        branch["stack"][-1] is not caller or self.normal_return(branch,caller)):
                        work.append(branch)
                continue
            elif op=="ret":
                stack.pop()
                if not stack: continue
                dest=f["return_to"]
                if dest:
                    rv=v[0] if v else EMPTY
                    if f.get("summary",EMPTY).sources or f.get("summary",EMPTY).addresses:
                        self.dep(n,f["summary"])
                        rv=rv._replace(sources=rv.sources | f["summary"].sources,
                                       addresses=rv.addresses | f["summary"].addresses)
                    stack[-1]["env"][dest]=rv._replace(defs=frozenset([n]))
                s["transition"]="RETURN"
                if self.normal_return(s,stack[-1]): work.append(s)
                continue
            elif op in ("br","switch","indirectbr"):
                dests=list(enumerate(b["successors"]))
                sym=v[0].symbol if v else None
                choices=(switch_choices(ins,len(dests),switch_literal(raw[0],f))
                         if op=="switch" and self.c.get("switch_checks") else None)
                if choices is not None and len(choices)<len(dests):
                    delta=len(dests)-len(choices)
                    self.notes["switch_edges_pruned"]+=delta
                    self.notes["switch_filtered"]+=1
                    self.pruned+=delta
                    dests=[item for item in dests if item[0] in choices]
                elif op!="br": self.notes["unchecked_"+op]+=1
                for j,dest in dests:
                    constraints=s["constraints"].copy()
                    inconsistent=s.get("inconsistent",False)
                    if op=="br" and len(dests)==2:
                        desired=int(j==0)
                        if self.guard_checks and len(v[0].defs)==1:
                            cond=self.guard_checks.get(next(iter(v[0].defs)))
                            if cond is not None and not intervals.accept(constraints,cond,desired):
                                if self.c.get("guard_intervals"):
                                    self.pruned+=1
                                    self.notes["integer_bound_pruned"]+=1
                                    continue
                                inconsistent=True
                        if isinstance(sym,int) and bool(sym)!=desired:
                            self.pruned+=1; continue
                        if sym is not None and not isinstance(sym,int):
                            key=sym
                            if sym[0]=="cmp":
                                key=sym[:2]; desired ^= int(sym[2]=="ne")
                            if key in constraints and constraints[key]!=desired:
                                self.pruned+=1; continue
                            constraints[key]=desired
                    t=fork(s) if len(dests)>1 else s
                    g=t["stack"][-1]; edge=(b["id"],dest)
                    g["visits"][edge]+=1
                    cap=self.l.max_loop_unroll
                    # Repeating a single known successor costs steps but does not fork paths.
                    if op=="br" and (len(dests)==1 or isinstance(sym,int)):
                        cap=max(cap,getattr(self.l,"max_deterministic_unroll",cap))
                    if g["visits"][edge]>cap+1:
                        self.cuts["edge_visit_limit"]+=1; continue
                    g["controls"][b["id"]]=n
                    g.update(block=dest,i=0,pred=b["id"],incoming=g["env"].copy())
                    t.update(constraints=constraints,transition="BRANCH:"+str(j))
                    if inconsistent: t["inconsistent"]=True
                    t["branch"]=dict(at=n,successor=j,destination=dest,
                                     condition=raw[0] if (len(dests)>1 or op=="switch") and raw else None,
                                     outcome=(j==0) if op=="br" and len(dests)==2 else None)
                    work.append(t)
                continue
            elif op=="unreachable": continue
            elif op not in ("add","sub","mul","and","or","xor","ashr","shl","lshr","sdiv","udiv",
                            "srem","urem","sext","zext","trunc","icmp","phi","select"):
                self.notes["approximate_"+op]+=1
                if f["i"]>=len(b["instructions"]):
                    self.cuts["unsupported_terminator"]+=1; continue
            if op=="select":
                self.notes["select_union"]+=1
                out=self.merge(v[1:])._replace(symbol=None)
            if self.c.get("integer_constants") and op in ("add","sub","mul","icmp","trunc","zext","sext"):
                folded,violation=integer_constant(ins,v)
                if violation:
                    self.arithmetic_events.append((violation,n))
                    # A poison result is not a known integer. Its mere production
                    # does not discard independent instructions later in this block.
                if folded is not None: out=out._replace(symbol=folded)
            if "result" in ins:
                env[ins["result"]]=out._replace(defs=frozenset([n]),symbol=out.symbol if out.symbol is not None else ("ssa",n))
            work.append(s)

    def heap_use(self,s,value,node,release=False,formal=None,use=None):
        hp=heap_position(value)
        if not hp or (release and hp[2]!=0): return
        previous=s["releases"].get(hp[1])
        if previous is not None:
            if use!="string_contract":
                self.lifetime_events.append(("double_release" if release else "use_after_release",hp[1],previous,node))
            if formal is not None:
                binding=s["stack"][-1].get("released_actuals",{}).get(formal)
                if binding and binding[:2]==(hp[1],previous):
                    self.callee_lifetime_events.append((hp[1],previous,binding[2],node,formal,use))
        elif release: s["releases"][hp[1]]=node

    def call(self,s,target,values,n,ins):
        f=s["stack"][-1]; mem=s["mem"]; result=ins.get("result")
        if (self.c.get("write_payload_checks") and "write_string_slots" in ins and
            not (target=="snprintf" and values[1].symbol in (0,1))):
            reads=[]
            for slot in ins["write_string_slots"]:
                ptr=values[slot]
                known=concrete_cell(ptr)
                cell=mem.get(next(iter(ptr.addresses)),EMPTY) if known else EMPTY
                # Input-derived bytes in an exact cell, not the pointer value,
                # format operand, wildcard memory, or proof of a long string.
                reads.append((slot,known,cell.sources))
            self.write_payload_reads[n]=reads
        if self.c.get("callee_lifetime_checks") and "released_actuals" in f and "string_contract_arg" in ins:
            self.heap_use(s,values[ins["string_contract_arg"]],n,formal=ins.get("access_formal"),use="string_contract")
        fi=self.format_indices.get(target)
        incompatible_crt=fi is not None and "crt_format_index" in self.p[target] and not ins.get("crt_format_call")
        if incompatible_crt: fi=None
        readonly=fi is not None and self.c.get("immutable_formats") and fi in ins.get("immutable_char_heads",())
        if fi is not None and not readonly and fi<len(values) and ins["pointer_args"][fi]:
            ptr=values[fi]
            if len(ptr.addresses)==1:
                base,offset=next(iter(ptr.addresses))
                # No witness from a global wildcard, adjacent object, or from
                # ordinary formatting data. A weak store is still only a may-flow.
                if base!="*" and isinstance(offset,int):
                    exact=mem.get((base,offset),EMPTY)
                    for key in sorted(exact.sources):
                        self.format_events.append((key,n,fi,"cell"))
                    for key in sorted(mem.get((base,None),EMPTY).sources-exact.sources):
                        self.format_events.append((key,n,fi,"offset_unknown"))
        for r in self.c["sinks"]:
            if r["function"]!=target: continue
            i=r["index"]
            if incompatible_crt and i==self.format_indices[target] and r["kind"]=="pointee": continue
            if i>=len(values):
                self.notes["absent_actual_sink_argument"]+=1
                continue
            val=values[i]
            if r["kind"]=="pointee":
                if readonly and i==fi:
                    self.sinks[n]=target
                    continue
                val=self.read(mem,val)
            self.dep(n,val)
            self.sinks[n]=target
            if s.get("inconsistent") and val.sources: self.inconsistent_sinks.add(n)
            for key in sorted(val.sources): self.hits.append((key,n,i))
        modeled=False
        out=EMPTY
        math_fact=None
        libc=self.c.get("libc_models",False) and target in self.p and not self.p[target]["blocks"]
        strings=libc and self.c.get("string_models",False)
        if self.dirent_sources and libc and target in ("readdir","readdir64","rewinddir","seekdir","closedir"):
            # Returned records may be reused. Retire borrowed storage even
            # when stream identity is unclear, without clearing copied bytes.
            for k in list(mem):
                if k[0].startswith("dirent:"): del mem[k]
        for r in self.c["sources"]:
            if r["function"]!=target or r["kind"]=="parameter": continue
            if r["kind"]=="dirent_name":
                if not libc or not ins.get("dirent_call"): continue
                off=self.p[target]["dirent_name_offset"]
                base="dirent:"+str(n)
                out=EMPTY._replace(addresses=frozenset([(base,0)]))
                head=out._replace(addresses=frozenset([(base,off)]))
                val=self.source(n,EMPTY,("dirent_name",off))._replace(defs=frozenset([n]))
                self.write(mem,head,val)
                modeled=True
                s["seen_source"]=True
                continue
            if r["kind"]=="return_pointee" and not ins.get("pointer"):
                self.notes["nonpointer_source_return"]+=1; continue
            if r["kind"]=="variadic_pointees":
                # Input conversion success and scanf formats are not resolved.
                # The return count is not the converted input value.
                modeled=True
                for i in range(r["index"],len(values)):
                    if not ins["pointer_args"][i]: continue
                    val=self.source(n,EMPTY,("pointee",i))._replace(defs=frozenset([n]))
                    self.write(mem,values[i],val,weak=True)
                    s["seen_source"]=True
                continue
            if r["kind"]=="pointee" and r["index"]>=len(values):
                self.notes["absent_actual_source_argument"]+=1
                continue
            modeled=True
            if strings and target=="fgetws" and r["kind"]=="pointee" and len(values)>=2 and values[1].symbol in (0,1):
                if values[1].symbol==1 and ins.get("pointer"): out=values[0]
                continue
            if libc and r["kind"]=="pointee":
                sizes={"fread":(1,2),"read":(2,),"pread":(2,),"recv":(2,),"recvfrom":(2,),"fgets":(1,)}
                if any(i<len(values) and values[i].symbol==0 for i in sizes.get(target,())):
                    continue
            cap=self.c.get("input_prefix_bytes",0)
            read_index=0 if target in ("fread","fgets") else 1
            span=(input_span(target,values) if cap and libc and r["kind"]=="pointee"
                  and r["index"]==read_index else None)
            if span==0:
                if target=="fgets" and ins.get("pointer"): out=values[0]
                continue
            s["seen_source"]=True
            val=self.source(n,EMPTY,(r["kind"],r.get("index",-1)))._replace(defs=frozenset([n]))
            if r["kind"]=="return_value": out=out._replace(sources=out.sources | val.sources,defs=val.defs)
            elif r["kind"]=="return_pointee":
                out=out._replace(addresses=frozenset([("returned_buffer:"+str(n),0)]))
                self.write(mem,out,val)
            else:
                ptr=values[r["index"]]
                self.write(mem,ptr,val,weak=span is not None)
                if span is not None and span>1 and len(ptr.addresses)==1:
                    base,offset=next(iter(ptr.addresses))
                    if base!="*" and isinstance(offset,int):
                        # A short read is possible. Never overwrite prior provenance
                        # or taint beyond the supplied bound or the analysis budget.
                        for j in range(1,min(span,cap)):
                            address=ptr._replace(addresses=frozenset([(base,offset+j)]))
                            self.write(mem,address,val,weak=True)
                        if span>cap: self.notes["input_prefix_truncated"]+=1
                if libc and (target in ("fgets","gets") or (strings and target=="fgetws")) and r["index"]==0 and ins.get("pointer"):
                    out=values[0]  # may return the supplied buffer; success is not proved
        if target in self.p and self.p[target]["blocks"]:
            if len(values)<len(self.p[target]["args"]):
                self.cuts["incompatible_call_arity"]+=1; return False
            if len(s["stack"])>=getattr(self.l,"max_call_depth",64):
                self.cuts["call_depth_limit"]+=1; return False
            if sum(fr["fn"]==target for fr in s["stack"])>=self.l.max_recursion_depth:
                self.cuts["recursion_limit"]+=1; return False
            args=self.p[target]["args"]
            sub=frame(target,n+1,self.p,dict(zip(args,values))); sub["return_to"]=result
            if self.c.get("switch_checks") and ins.get("local_body_call"):
                # Only literal actuals or forwarded literal formals: a modeled
                # memory read is not an independent proof of a selector value.
                sub["switch_actuals"]={arg:x for arg,actual in zip(args,ins["operands"])
                                       for x in (switch_literal(actual,f),) if x is not None}
            if self.c.get("callee_lifetime_checks") and ins.get("local_body_call") and s.get("releases"):
                # Immutable once installed in this frame. Only the immediate
                # callee can attribute a use to this particular call/actual.
                matches={}
                for i,v in enumerate(values):
                    hp=heap_position(v)
                    if hp and hp[2]==0 and hp[1] in s["releases"]:
                        matches[i]=(hp[1],s["releases"][hp[1]],n)
                if matches: sub["released_actuals"]=matches
            for idx,(a,val) in enumerate(zip(args,values)):
                self.bindings.append(dict(call=n,target=target,index=idx,formal=a,
                                          actual=ins["operands"][idx],producers=sorted(val.defs)))
            sub["summary"]=out
            s["stack"].append(sub); s["transition"]="CALL"; return True
        if self.c.get("integer_constants") and target in self.p and len(values)==1:
            width=ins.get("result_bits",0)
            if target in ("abs","labs","llabs") and width==ins.get("operand_bits") and 1<width<=128:
                modeled=True
                value=values[0]
                self.dep(n,value)
                out=value._replace(addresses=frozenset(),symbol=None)
                if isinstance(value.symbol,int):
                    x=value.symbol % (1<<width)
                    if x > (1<<(width-1)): x-=1<<width
                    if x != (1<<(width-1)): math_fact=abs(x)
            elif target=="sqrt" and ins.get("double_to_double"):
                modeled=True
                self.dep(n,values[0])
                out=values[0]._replace(addresses=frozenset(),symbol=None)
                math_fact=sqrt_trunc_fact(ins["operands"][0])
        if libc and len(values)>=3 and (target in ("memcpy","memmove","memset") or
                target.startswith(("llvm.memcpy.","llvm.memmove.","llvm.memset."))):
            self.transfer_buffer(mem,target,values,n)
            modeled=True
            if ins.get("pointer"): out=values[0]
        if strings and target in ("strlen","wcslen") and len(values)==1 and ins["pointer_args"]==[True]:
            modeled=True
            head=EMPTY._replace(symbol=ins["literal_head"]) if "literal_head" in ins else self.read(mem,values[0])
            self.dep(n,head)
            out=EMPTY._replace(sources=head.sources)
            # A single zero byte does not prove a zero wide character.
            if head.symbol==0 and ("literal_head" in ins or
                    (target=="strlen" and concrete_cell(values[0]) and not head.sources)): math_fact=0
            if target=="wcslen" and ins.get("local_wide_zero"):
                math_fact=0
                out=EMPTY
        if strings and target in ("strcpy","wcscpy","strcat","wcscat","strncat","wcsncat") and ins.get("pointer"):
            copy=target.endswith("cpy")
            bounded=target.endswith("ncat")
            if len(values)==(3 if bounded else 2) and ins["pointer_args"][:2]==[True,True]:
                modeled=True
                dst,src=values[:2]
                out=dst
                if not (bounded and values[2].symbol==0):
                    head=(EMPTY._replace(symbol=ins["literal_head"]) if "literal_head" in ins else self.read(mem,src))
                    self.dep(n,head,"MEMORY_DEPENDENCY")
                    dest_head=self.read(mem,dst)
                    if copy or (concrete_cell(dst) and (ins.get("local_wide_zero") or
                                (target.startswith("str") and dest_head.symbol==0 and not dest_head.sources))):
                        self.write(mem,dst,head._replace(defs=frozenset([n])),weak=bounded and not isinstance(values[2].symbol,int))
                    elif head.sources:
                        # An unknown terminator position can only be attributed
                        # to this destination object, never a different buffer.
                        for base,_ in dst.addresses:
                            if base!="*":
                                d=dst._replace(addresses=frozenset([(base,None)]))
                                self.write(mem,d,head._replace(defs=frozenset([n])),weak=True)
        if "releases" in s and target in self.p and not self.p[target]["blocks"]:
            # Success-path abstraction: a fresh allocation per invocation. Only
            # unambiguous heap identities survive loads, calls and returns.
            if target in ("malloc","calloc","_Znwm","_Znam","_Znwj","_Znaj") and ins.get("pointer"):
                addr=("heap:"+str(n),0)
                out=out._replace(addresses=frozenset([addr]),symbol=("heap_ptr",n,0))
                modeled=True
            elif target in ("free","_ZdlPv","_ZdaPv","_ZdlPvm","_ZdaPvm") and values and ins["pointer_args"][0]:
                self.heap_use(s,values[0],n,release=True)
                modeled=True
            elif target=="realloc" and values:
                # Either outcome is possible; do not treat the returned value
                # as the same known object, or infer a release from this call.
                modeled=True
            elif target in ("exit","_Exit","abort"): return False
        if not modeled and n not in self.sinks:
            self.notes["unknown_call:"+(target or "<indirect>")]+=1
            if self.c.get("unknown_calls","arguments_and_memory")=="arguments_and_memory":
                ptrs=[v for v,pointer in zip(values,ins["pointer_args"]) if pointer]
                reads=[self.read(mem,v) for v in ptrs]
                out=self.merge(values+reads)
                for v in values+reads: self.dep(n,v)
                for v in ptrs: self.write(mem,v,out._replace(defs=frozenset([n])),weak=True)
            else:
                self.cuts["unknown_call_stopped"]+=1; return False
        if result: f["env"][result]=out._replace(defs=frozenset([n]),symbol=math_fact if math_fact is not None else
                                                out.symbol if modeled and heap_position(out) else ("ssa",n))
        return True

    def transfer_buffer(self,mem,name,values,n):
        # Track cell starts, not bytes of compound values. Snapshot before memmove.
        dst,src,count=values[:3]
        length=count.symbol if isinstance(count.symbol,int) and count.symbol>=0 else None
        if length==0: return
        fill=name=="memset" or name.startswith("llvm.memset.")
        dests=self.addresses(dst)
        sources=set() if fill else self.addresses(src)
        definite=len(dests)==1 and all(base!="*" and off is not None for base,off in dests)
        offsets={0}
        for base,off in dests|sources:
            if base=="*" or off is None: continue
            offsets.update(pos-off for obj,pos in mem if obj==base and pos is not None and
                           pos>=off and (length is None or pos-off<length))
        def shift(v,k):
            return v._replace(addresses=frozenset((b,None if off is None else off+k)
                                                  for b,off in self.addresses(v)))
        transfers=[(k,src if fill else self.read(mem,shift(src,k))) for k in offsets]
        for k,val in transfers:
            self.dep(n,val,"MEMORY_DEPENDENCY")
            self.write(mem,shift(dst,k),val._replace(defs=frozenset([n])),weak=length is None or not definite)
        if length is None: self.notes["buffer_length_unknown"]+=1
