import json
from collections import defaultdict
from pathlib import Path


def save(root,name,obj):
    p=root/name
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(obj,sort_keys=True,ensure_ascii=True)+"\n")


def graph(a, ids, edges):
    return dict(schema=1,nodes=[a.nodes[i] for i in sorted(ids)],
                edges=[dict(src=u,dst=v,type=t) for u,v,t in sorted(edges)])


def dot(root,name,g):
    with (root/name).open("w") as out:
        print("digraph G {",file=out)
        for n in g["nodes"]:
            print('n%d [label=%s];'%(n["id"],json.dumps(str(n["site"]))),file=out)
        for e in g["edges"]:
            print('n%d -> n%d [label=%s];'%(e["src"],e["dst"],json.dumps(e["type"])),file=out)
        print("}",file=out)


def compact(a,ids,edges,starts,ends):
    # Fold only identical labelled suffix languages, never just equal PCs.
    children=defaultdict(list)
    for u,v,t in edges: children[u].append((t,v))
    classes={}; intern={}; nodes=[]; arcs=[]
    for n in sorted(ids,reverse=True):
        event=a.nodes[n]
        rest=tuple(sorted({(t,classes[v]) for t,v in children[n]}))
        key=(event["site"],event["context"],n in ends,rest)
        if key not in intern:
            k=intern[key]=len(nodes)
            nodes.append(dict(id=k,site=event["site"],context=event["context"],accepting=n in ends))
            arcs.extend(dict(src=k,dst=v,type=t) for t,v in rest)
        classes[n]=intern[key]
    return dict(schema=1,nodes=nodes,edges=arcs,starts=sorted({classes[n] for n in starts}),
                occurrence_to_class=classes)


def export(a,root):
    save(root,"functions.json",a.p)
    calls=[]
    for number,(fn,data) in enumerate(sorted(a.p.items())):
        if data["blocks"]:
            # Number files independently of mangled symbol length.
            save(root,"cfg/F%d.json"%number,dict(function=fn,blocks=data["blocks"]))
        for b in data["blocks"]:
            for i,ins in enumerate(b["instructions"]):
                if "callee_operand" in ins:
                    calls.append(dict(site=(fn,b["id"],i),target=ins.get("callee"),operand=ins["callee_operand"]))
    save(root,"callgraph.json",dict(sites=calls,executed_bindings=a.bindings))
    save(root,"sources.json",[dict(node=n,role=role,site=site) for (n,role),site in a.src.items()])
    save(root,"sinks.json",[dict(node=n,function=fn) for n,fn in a.sinks.items()])
    groups=defaultdict(list)
    for (source,role),sink,arg in a.hits:
        groups[a.nodes[source]["site"],role,a.nodes[sink]["site"],arg].append((source,sink))
    alarms=[]
    for idx,(key,hits) in enumerate(sorted(groups.items())):
        aid="A%05d"%idx
        ids=set(); edges=set(); paths=[]
        for start,end in hits:
            here=end; path=[]
            while True:
                ids.add(here)
                if len(paths)<a.l.max_paths: path.append(here)
                if here==start: break
                node=a.nodes[here]; par=node["parent"]
                edges.add((par,here,node["transition"])); here=par
            if len(paths)<a.l.max_paths: paths.append(path[::-1])
        g=graph(a,ids,edges)
        ps="path_space/"+aid+".json"; sl="slices/"+aid+".json"; en="enumerated_paths/"+aid+".json"
        save(root,ps,g)
        cg="graphs/"+aid+".json"
        projection=compact(a,ids,edges,{n for n,_ in hits},{n for _,n in hits})
        save(root,cg,projection)
        visited=set(); deps=set(); todo=[end for _,end in hits]
        while todo:
            n=todo.pop()
            if n in visited: continue
            visited.add(n)
            for par,t in a.deps[n]:
                deps.add((par,n,t)); todo.append(par)
        sliced=graph(a,visited,deps)
        save(root,sl,sliced)
        if a.l.dot:
            dot(root,ps[:-4]+"dot",g); dot(root,sl[:-4]+"dot",sliced); dot(root,cg[:-4]+"dot",projection)
        save(root,en,dict(paths=paths,observed_instances=len(hits),truncated=len(paths)<len(hits)))
        alarms.append(dict(id=aid,source=key[0],source_kind=key[1],sink=key[2],argument=key[3],
                           path_space=ps,compact_path_space=cg,backward_slice=sl,enumerated_paths=en,
                           feasibility="unknown",analysis_status="bounded_partial" if a.cuts else "abstract_exploration_finished"))
    save(root,"alarms.json",alarms)
    if a.c.get("write_payload_checks"):
        save(root,"write_payload.json",[
            dict(sink=a.nodes[n]["site"],sink_node=n,argument=i,concrete_cell=known,
                 sources=[dict(site=a.src[key],node=key[0],role=key[1]) for key in sorted(keys)])
            for n,reads in a.write_payload_reads.items() for i,known,keys in reads])
    if a.c.get("format_checks"):
        save(root,"format.json",[dict(cwe=134,source=a.src[key],source_node=key[0],
                                      sink=a.nodes[n]["site"],sink_node=n,operand=i,evidence=e)
                                 for key,n,i,e in a.format_events])
    if a.c.get("callee_lifetime_checks"):
        save(root,"callee_lifetime.json",[dict(kind=use,formal=i,allocation=a.nodes[obj]["site"],
             release=a.nodes[first]["site"],caller=a.nodes[caller]["site"],access=a.nodes[body]["site"],
             allocation_node=obj,release_node=first,call_node=caller,access_node=body)
             for obj,first,caller,body,i,use in a.callee_lifetime_events])
    if a.c.get("lifetime_checks"):
        save(root,"lifetime.json",[dict(kind=k,allocation=a.nodes[obj]["site"],release=a.nodes[first]["site"],
                                       access=a.nodes[last]["site"],nodes=[obj,first,last])
                                   for k,obj,first,last in a.lifetime_events])
    if a.c.get("integer_constants"):
        save(root,"arithmetic.json",[dict(kind=k,site=a.nodes[n]["site"],node=n) for k,n in a.arithmetic_events])
    stats=dict(function_definitions=sum(bool(v["blocks"]) for v in a.p.values()),states=len(a.nodes),
               cfg_blocks=len(a.blocks),cfg_edges=sum(len(b["successors"]) for b in a.blocks.values()),
               static_callsites=len(calls),dynamic_sources=len(a.src),dynamic_sinks=len(a.sinks),
               candidate_flows=len(alarms),observed_flow_instances=len(a.hits),
               enumerated_paths=sum(min(a.l.max_paths,len(h)) for h in groups.values()),
               truncated_enumerations=sum(len(h)>a.l.max_paths for h in groups.values()),
               pruned_contradictions=a.pruned,cuts=a.cuts,approximations=a.notes)
    if a.c.get("write_payload_checks"):
        stats["payload_read_instances"]=sum(map(len,a.write_payload_reads.values()))
        stats["payload_sourced_instances"]=sum(bool(keys) for reads in a.write_payload_reads.values() for _,_,keys in reads)
    save(root,"statistics.json",stats)
    return stats
