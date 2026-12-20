"""Inspect LLVM basic blocks and structural paths without running the taint engine."""
import argparse
from collections import deque
import json
from pathlib import Path
import os
import subprocess

from frontend import load


def location(ins):
    if not ins.get("file") or not ins.get("line"):
        return None
    return (os.path.normpath(os.path.join(ins.get("directory", ""), ins["file"])), ins["line"])


def describe(block):
    ins = block["instructions"]
    lines = sorted({loc for i in ins for loc in [location(i)] if loc})
    return dict(id=block["id"], predecessors=block["predecessors"], successors=block["successors"],
                terminator=ins[-1]["op"], instructions=len(ins),
                locations=[dict(file=f, line=n) for f, n in lines])


def select(blocks, block_id, line):
    if block_id is not None:
        if not any(b["id"] == block_id for b in blocks):
            raise ValueError("unknown block: " + block_id)
        return block_id
    file, sep, n = line.rpartition(":")
    if not sep or not file or not n.isdigit() or int(n) < 1:
        raise ValueError("expected exact debug FILE:LINE")
    wanted = (os.path.normpath(file), int(n))
    ids = [b["id"] for b in blocks if any(location(i) == wanted for i in b["instructions"])]
    if len(ids) != 1:
        raise ValueError("%s maps to %d blocks %s; inspect blocks and select a block ID" % (line,len(ids),ids))
    return ids[0]


def walk(edges, start):
    parent = {start: None}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in edges[u]:
            if v not in parent:
                parent[v] = u
                queue.append(v)
    return parent


def query(blocks, start, end, max_paths, max_steps):
    if max_paths < 0 or max_steps < 1:
        raise ValueError("max-paths must be nonnegative and max-steps positive")
    # Successor slots can alias (e.g. switch cases); count distinct block sequences.
    edges = {b["id"]: list(dict.fromkeys(b["successors"])) for b in blocks}
    if start not in edges or end not in edges:
        raise ValueError("endpoints must be blocks in the selected function")
    reverse = {u: [] for u in edges}
    for u, targets in edges.items():
        for v in targets:
            reverse[v].append(u)
    parent = walk(edges, start)
    reachable = end in parent
    entry_reachable = start in walk(edges, blocks[0]["id"])
    corridor = parent.keys() & walk(reverse, end).keys() if reachable else set()
    subgraph = {u: [v for v in edges[u] if v in corridor] for u in edges if u in corridor}
    shortest = []
    if reachable:
        u = end
        while u is not None:
            shortest.append(u)
            u = parent[u]
        shortest.reverse()

    # One extra path proves actual truncation (a result exactly at the cap may be complete).
    paths, steps, stop = [], 0, None
    if reachable and not max_paths:
        stop = "max_paths"
    elif reachable:
        path, active, stack = [start], {start}, [iter(subgraph[start])]
        while stack:
            if path[-1] == end:
                if len(paths) == max_paths:
                    stop = "max_paths"
                    break
                paths.append(path.copy())
            else:
                v = next(stack[-1], None)
                if v is not None:
                    if steps == max_steps:
                        stop = "max_steps"
                        break
                    steps += 1
                    if v not in active:
                        path.append(v)
                        active.add(v)
                        stack.append(iter(subgraph[v]))
                    continue
            active.remove(path.pop())
            stack.pop()
    return dict(scope="intraprocedural_structural_cfg", start=start, end=end,
                start_reachable_from_entry=entry_reachable, reachable=reachable, shortest_path=shortest,
                corridor_successors=subgraph, simple_paths=paths, enumeration_complete=stop is None,
                stop_reason=stop, enumeration_steps=steps, max_paths=max_paths, max_steps=max_steps)


def block_visits(nodes, path):
    visits = []
    for event in path:
        n = nodes[event]
        fn, block, i = n["site"]
        # Only coalesce adjacent instructions; preserve re-entry, loops and returns.
        prev = visits[-1] if visits else None
        if (prev and n["transition"] == "NEXT" and prev["function"] == fn and
                prev["block"] == block and prev["context"] == n["context"] and prev["last_index"] + 1 == i):
            prev.update(last_index=i, last_event=event)
        else:
            visits.append(dict(function=fn, block=block, context=n["context"], transition=n["transition"],
                               first_index=i, last_index=i, first_event=event, last_event=event))
    return visits


def flow_blocks(directory, aid):
    if "/" in aid or not aid.startswith("A") or not aid[1:].isdigit():
        raise ValueError("expected an alarm ID such as A00000")
    alarm = next((a for a in json.loads((directory/"alarms.json").read_text()) if a["id"] == aid), None)
    if alarm is None:
        raise ValueError("unknown alarm: " + aid)
    filename = aid + ".json"
    paths = json.loads((directory/"enumerated_paths"/filename).read_text())
    graph = json.loads((directory/"path_space"/filename).read_text())
    nodes = {n["id"]: n for n in graph["nodes"]}
    return dict(scope="observed_interprocedural_flow_prefixes", alarm=aid,
                analysis_status=alarm["analysis_status"], feasibility=alarm["feasibility"],
                observed_instances=paths["observed_instances"], truncated=paths["truncated"],
                paths=[block_visits(nodes, p) for p in paths["paths"]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    flow = sub.add_parser("flow-blocks", help="project an existing modeled flow onto basic-block visits")
    flow.add_argument("run_directory", type=Path)
    flow.add_argument("--alarm", required=True)
    for mode in ("functions", "blocks", "paths"):
        cmd = sub.add_parser(mode)
        cmd.add_argument("files", type=Path, nargs="+", help="C/C++/LLVM inputs, or an exported functions.json")
        cmd.add_argument("--flag", action="append", default=[])
        if mode != "functions":
            cmd.add_argument("--function", required=True, help="LLVM linkage name")
        if mode == "paths":
            for side in ("from", "to"):
                ep = cmd.add_mutually_exclusive_group(required=True)
                ep.add_argument("--"+side+"-block")
                ep.add_argument("--"+side+"-line", metavar="FILE:LINE")
            cmd.add_argument("--max-paths", type=int, default=32)
            cmd.add_argument("--max-steps", type=int, default=20000)
    args = parser.parse_args()
    try:
        if args.mode == "flow-blocks":
            print(json.dumps(flow_blocks(args.run_directory, args.alarm), indent=2))
            return
        if any(p.suffix == ".json" for p in args.files):
            if len(args.files) != 1 or args.flag:
                raise ValueError("use one functions.json without compile flags")
            program = json.loads(args.files[0].read_text())
        else:
            program = load(args.files, args.flag)
        if args.mode == "functions":
            result = {fn: len(f["blocks"]) for fn, f in sorted(program.items()) if f["blocks"]}
        else:
            blocks = program.get(args.function, {}).get("blocks")
            if not blocks:
                raise ValueError("no definition for " + args.function)
            if args.mode == "blocks":
                result = dict(function=args.function, entry=blocks[0]["id"], blocks=[describe(b) for b in blocks])
            else:
                start = select(blocks, args.from_block, args.from_line)
                end = select(blocks, args.to_block, args.to_line)
                result = dict(function=args.function, **query(blocks, start, end, args.max_paths, args.max_steps))
        print(json.dumps(result, indent=2))
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(2, "LEESA CFG: %s\n" % exc)


if __name__ == "__main__":
    main()
