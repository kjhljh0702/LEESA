"""Coverage-first scheduling of execution prefixes; ordering never creates edges."""
from collections import Counter, defaultdict, deque
from heapq import heappop, heappush


class CoverageQueue:
    """Schedule the least explored instruction next. Keep every pending prefix.

    One heap entry per occupied site, not per prefix: priorities only change
    on pop, so pending work always sees the current visit count. Break ties
    by arrival order of the site; prefer the latest prefix within a site.
    """
    def __init__(self, distances=None):
        self.visits = Counter()
        self.waiting = defaultdict(deque)
        self.heap = []
        self.ticket = self.size = 0
        self.distances = distances

    def __len__(self):
        return self.size

    def _schedule(self, key):
        score=self.visits[key]
        if self.distances is not None:
            score=2*score+key[-1]
        heappush(self.heap, (score, self.ticket, key))
        self.ticket += 1

    def append(self, state):
        f = state["stack"][-1]
        key = (f["fn"], f["block"], f["i"])
        if self.distances is not None:
            seen=state["seen_source"]
            key+=(seen,self.distances.priority(state["stack"], seen))
        if not self.waiting[key]:
            self._schedule(key)
        self.waiting[key].append(state)
        self.size += 1

    def pop(self):
        _, _, key = heappop(self.heap)
        state = self.waiting[key].pop() if self.distances is None else self.waiting[key].popleft()
        self.size -= 1
        self.visits[key] += 1
        if self.waiting[key]:
            self._schedule(key)
        return state


def reverse_distances(predecessors, targets):
    todo=deque(targets)
    dist={t:0 for t in todo}
    while todo:
        site=todo.popleft()
        for pred in predecessors[site]:
            if pred not in dist:
                dist[pred]=dist[site]+1
                todo.append(pred)
    return dist


class TargetDistances:
    """Cheap ordering hint only. No GT locations, artificial execution or pruning."""
    def __init__(self,program,config):
        preds=defaultdict(list)
        calls=[]; returns=[]
        targets=[set(),set()]
        first={fn:(fn,v["blocks"][0]["id"],0) for fn,v in program.items() if v["blocks"]}
        names=[{r["function"] for r in config[k]} for k in ("sources","sinks")]
        for r in config["sources"]:
            if r["kind"]=="parameter" and r["function"] in first:
                targets[0].add(first[r["function"]])
        for fn,v in program.items():
            for b in v["blocks"]:
                for i,ins in enumerate(b["instructions"]):
                    site=(fn,b["id"],i)
                    if i+1<len(b["instructions"]):
                        preds[(fn,b["id"],i+1)].append(site)
                    else:
                        for dest in b["successors"]: preds[(fn,dest,0)].append(site)
                    if ins["op"]=="ret": returns.append(site)
                    callee=ins.get("callee")
                    if callee in first: calls.append((site,first[callee]))
                    for j,ns in enumerate(names):
                        if callee in ns: targets[j].add(site)
        self.exit=reverse_distances(preds,returns)
        for site,callee in calls: preds[callee].append(site)
        self.dist=[reverse_distances(preds,t) for t in targets]

    def priority(self,stack,seen):
        # A callee can reach a target locally or return to its real continuation.
        # Calls that appear to fall through are a distance estimate, not CFG edges.
        d=1024
        for f in stack:
            site=(f["fn"],f["block"],f["i"])
            d=min(self.dist[seen].get(site,1024),self.exit.get(site,1024)+1+d)
        return d


class CorridorDistances(TargetDistances):
    """Deprioritize, never exclude, roots missing a known direct-call corridor."""
    def __init__(self,program,config):
        super().__init__(program,config)
        src={r["function"] for r in config["sources"]}
        sink={r["function"] for r in config["sinks"]}
        callers=defaultdict(set)
        direct_sinks=set()
        for fn,v in program.items():
            for block in v["blocks"]:
                for ins in block["instructions"]:
                    callee=ins.get("callee")
                    if callee:
                        callers[callee].add(fn)
                        if callee in sink: direct_sinks.add(fn)
        both=reverse_distances(callers,src).keys() & reverse_distances(callers,sink).keys()
        self.bias={f:(0 if f in both and f in direct_sinks else 16 if f in both else 64)
                   for f in config["entries"]}

    def priority(self,stack,seen):
        return super().priority(stack,seen)+self.bias[stack[0]["fn"]]


class RootFairQueue:
    """Round-robin across active roots; preserve the normal site queue within each."""
    def __init__(self,factory,distances):
        self.factory,self.distances=factory,distances
        self.roots,self.active={},deque()
        self.size=0

    def __len__(self): return self.size

    def append(self,state):
        root=state["stack"][0]["fn"]
        if root not in self.roots: self.roots[root]=self.factory(self.distances)
        q=self.roots[root]
        if not q: self.active.append(root)
        q.append(state)
        self.size+=1

    def pop(self):
        root=self.active.popleft()
        q=self.roots[root]
        state=q.pop()
        if q: self.active.append(root)
        self.size-=1
        return state


class PhasedRootQueue:
    """Give post-input prefixes three of four turns when both phases are pending."""
    def __init__(self,factory,distances):
        self.lanes=[RootFairQueue(factory,distances),RootFairQueue(factory,distances)]
        self.turn=0

    def __len__(self):
        return len(self.lanes[0])+len(self.lanes[1])

    def append(self,state):
        self.lanes[bool(state["seen_source"])].append(state)

    def pop(self):
        if self.lanes[0] and self.lanes[1]:
            phase=self.turn!=3
            self.turn=(self.turn+1)%4
        else:
            phase=bool(self.lanes[1])
        return self.lanes[phase].pop()
