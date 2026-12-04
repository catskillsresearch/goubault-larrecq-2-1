#!/usr/bin/env python3
"""Board-sync check for holes-graph.json / holes-edges.txt / HOLES.md.

Copied from aec; adapted for the ananova-style edges file
(`A -hard-> B` / `A -uses-> B`) that `scripts/build_holes.py` writes.

Prefer `python3 scripts/build_holes.py` and `python3 scripts/check_board_view.py`
for day-to-day refresh. This script checks catalog consistency:

  * a done node has a hard predecessor that is not done or retired,
  * an edge names an unknown node,
  * a hard edge of holes-graph.json is missing from holes-edges.txt,
  * a node with a HOLES.md table row disagrees with it on status.
"""
import json, re, sys, os
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
g = json.load(open(os.path.join(root, "holes-graph.json")))
N = {n["id"]: n for n in g["nodes"]}
bad = []
for e in g["edges"]:
    for k in ("from", "to"):
        if e[k] not in N:
            bad.append(f"unknown node in edge: {e['from']} --> {e['to']}")
for e in g["edges"]:
    if e.get("kind") != "soft" and e["from"] in N and e["to"] in N:
        if N[e["to"]].get("status") == "done" and N[e["from"]].get("status") not in ("done", "retired", "provisional"):
            bad.append(f"done node {e['to']} has non-done hard predecessor {e['from']} ({N[e['from']].get('status')})")
txt = open(os.path.join(root, "holes-edges.txt")).read()
lines = set(l.strip() for l in txt.split("\n") if l.strip() and not l.strip().startswith("#"))
for e in g["edges"]:
    kind = e.get("kind") or "hard"
    if kind == "soft":
        continue
    # build_holes.write_edges maps non-uses kinds to `-hard->` (incl. subgoal)
    file_kind = "uses" if kind == "uses" else "hard"
    candidates = {
        f"{e['from']} -{file_kind}-> {e['to']}",
        f"{e['from']} -{kind}-> {e['to']}",
        f"{e['from']} --> {e['to']}",
    }
    if not (candidates & lines):
        bad.append(f"edge missing from holes-edges.txt: {e['from']} -{file_kind}-> {e['to']}")
md = open(os.path.join(root, "HOLES.md")).read()
# New format: | status | `id` |
# Legacy format: | `id` | ... (**done**
for l in md.split("\n"):
    m = re.match(r"\| (open|blocked|provisional|done|retired) \| `([^`]+)` \|", l)
    if m and m.group(2) in N:
        if N[m.group(2)].get("status") != m.group(1):
            bad.append(f"HOLES.md row for {m.group(2)} disagrees with status {N[m.group(2)].get('status')}")
        continue
    m = re.match(r"\| `([^`]+)` \|", l)
    if m and m.group(1) in N:
        st = N[m.group(1)].get("status")
        says_done = "(**done**" in l
        if says_done != (st == "done") and ("**blocked**" in l or "**open**" in l or says_done):
            bad.append(f"HOLES.md row for {m.group(1)} disagrees with status {st}")
for b in bad:
    print("BOARD CHECK FAIL:", b)
print(f"board check: {len(bad)} problem(s); done={sum(1 for n in N.values() if n.get('status')=='done')}")
sys.exit(1 if bad else 0)
