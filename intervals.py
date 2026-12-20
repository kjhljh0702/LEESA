"""Per-SSA bounds for scalar LLVM comparisons against one typed integer literal."""
SWAP={"lt":"gt","le":"ge","gt":"lt","ge":"le"}
NOT={"lt":"ge","le":"gt","gt":"le","ge":"lt"}


def predicate(ins, values, frame):
    pred=ins["predicate"]
    width=ins.get("icmp_bits",0)
    if not (1<=width<=128 and pred in ("slt","sle","sgt","sge","ult","ule","ugt","uge")): return None
    a,b=ins["operands"]
    op=pred[1:]
    if a.startswith("%") and b.lstrip("-").isdigit():
        value,name,k=values[0],a,int(b)
    elif b.startswith("%") and a.lstrip("-").isdigit():
        value,name,k=values[1],b,int(a)
        op=SWAP[op]
    else: return None
    # Distinguish different evaluations of the same instruction in a loop,
    # and do not merge two reloads merely because they use the same pointer.
    identity=(frame["fn"],frame["token"],name,tuple(sorted(value.defs)))
    modulus=1<<width
    k%=modulus
    signed=pred[0]=="s"
    lo=-(modulus//2) if signed else 0
    hi=modulus//2-1 if signed else modulus-1
    if signed and k>hi: k-=modulus
    return ("integer_bound",(identity,width,signed),op,k,lo,hi)


def accept(constraints, pred, then):
    _,identity,op,k,lo,hi=pred
    key=("interval",identity)
    lo,hi=constraints.get(key,(lo,hi))
    if not then: op=NOT[op]
    if op=="lt": hi=min(hi,k-1)
    elif op=="le": hi=min(hi,k)
    elif op=="gt": lo=max(lo,k+1)
    else: lo=max(lo,k)
    if lo>hi: return False
    constraints[key]=(lo,hi)
    return True
