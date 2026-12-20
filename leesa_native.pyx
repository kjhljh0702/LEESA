# cython: language_level=3
# distutils: language=c++
from collections import deque
from libcpp.queue cimport priority_queue
from libcpp.utility cimport pair

# Compile the transfer rules themselves, not a second implementation of them.
include "engine.py"

ctypedef long long Rank
ctypedef pair[Rank,Rank] HeapItem

cdef class NativeQueue:
    cdef priority_queue[HeapItem] heap
    cdef dict visits, waiting, keys
    cdef long long ticket, size
    cdef object distances

    def __init__(self, distances):
        self.visits, self.waiting, self.keys = {}, {}, {}
        self.distances = distances

    def __len__(self):
        return self.size

    cdef void schedule(self, tuple key) except *:
        cdef long long score = self.visits.get(key, 0)
        if self.distances is not None:
            score = 2*score + key[-1]
        self.keys[self.ticket] = key
        # std::priority_queue is a max heap. Preserve reference FIFO tie breaks.
        self.heap.push(HeapItem(-score,-self.ticket))
        self.ticket += 1

    def append(self, dict state):
        f=state["stack"][-1]
        key=(f["fn"], f["block"], f["i"])
        if self.distances is not None:
            seen=state["seen_source"]
            key+=(seen,self.distances.priority(state["stack"],seen))
        q=self.waiting.get(key)
        if q is None:
            q=self.waiting[key]=deque()
        if not q: self.schedule(key)
        q.append(state)
        self.size+=1

    def pop(self):
        if self.heap.empty(): raise IndexError("empty queue")
        key=self.keys.pop(-self.heap.top().second)
        self.heap.pop()
        q=self.waiting[key]
        state=q.pop() if self.distances is None else q.popleft()
        self.visits[key]=self.visits.get(key,0)+1
        if q: self.schedule(key)
        else: del self.waiting[key]
        self.size-=1
        return state


cdef object merge_values(object values):
    it=iter(values)
    first=next(it,None)
    if first is None: return EMPTY
    v=next(it,None)
    if v is None: return first
    defs,src,addr,sym=first
    while v is not None:
        if v[0]: defs=defs|v[0]
        if v[1]: src=src|v[1]
        if v[2]: addr=addr|v[2]
        if sym is not None and sym!=v[3]: sym=None
        v=next(it,None)
    return Val(defs,src,addr,sym)


def native_merge(values):
    return merge_values(values)


class NativeAnalysis(Analysis):
    scheduler=NativeQueue
    merge=staticmethod(native_merge)

    def read(self, dict mem, ptr):
        keys=self.addresses(ptr)
        if ("*",None) in keys: return merge_values(mem.values())
        vals=[]
        for base,off in keys:
            if base=="*" or off is None:
                # Unknown base or offset can match more than the four exact keys.
                for (b,k),v in mem.items():
                    if (b==base or b=="*" or base=="*") and (k==off or k is None or off is None):
                        vals.append(v)
            else:
                for key in ((base,off),(base,None),("*",off),("*",None)):
                    v=mem.get(key)
                    if v is not None: vals.append(v)
        return merge_values(vals)
