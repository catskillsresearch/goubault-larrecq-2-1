#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
# Released under Apache-2.0 license as described in file LICENSE.
"""Build the proof-hole board for the GoubaultLarrecq21 (Goubault-Larrecq Problem 2.1) formalization.

One node per `.lean` module under `GoubaultLarrecq21/` (the root barrel `GoubaultLarrecq21.lean` is
omitted). A hard edge `B -> A` means module `A` directly imports module `B`.

Subgoals. Every helper `theorem`/`lemma` (one whose docstring does not open with a bold paper
label such as `**Theorem 5.1**`) and every `def`/`structure` whose docstring opens with
`**Subgoal**` becomes its own node `Module::Name`, with a `subgoal` edge into the module that
declares it (the parent goal depends on it). Label a subgoal by opening its docstring with
`**Subgoal** (<paper item>)`; untagged helpers are still put on the board (labelled from their
module) and listed as warnings, so nothing a goal depends on is ever missing from the board.

Status rules for goals (modules):
  * done    = listed in VERIFIED, file has no `sorry`, and every direct import is done;
  * open    = not done, and every direct import is done (work on it next);
  * blocked = some direct import is not done.
Any `sorry` forces open/blocked regardless of VERIFIED.

Provisional (goals and subgoals): a node that would be `blocked` but whose own text has no
`sorry` (sorryCount 0, no holes) is shown as `provisional`: it is waiting only on unfinished
dependencies. It becomes `done` automatically once the axiom check is clean, and falls back to
blocked/open as soon as a `sorry` appears in its own text. Strict `done` is unchanged; other
nodes' open/blocked status still treats provisional dependencies as not done.

Status rules for subgoals, from the axiom check (`scripts/axioms_check.py`, run after
`lake build`; it records `#print axioms` for every subgoal in `holes-axioms.json`):
  * done    = `sorryAx` is not among the subgoal's axioms (its proof uses no `sorry`, directly
              or through any lemma it cites);
  * open    = `sorryAx` is among its axioms, its own body contains `sorry`, and every node
              it depends on (cited subgoals and modules, transitively via module status) is
              done: it can be worked on now;
  * blocked = `sorryAx` is among its axioms only through lemmas it cites, or it depends on a
              subgoal or module that is not done yet.
`uses` edges: subgoal `A -> B` when the source of `B` (statement or proof) names `A`; a stub
cites the stubs its proof will use with `have := @A` before its `sorry`.
A subgoal missing from `holes-axioms.json` falls back to the goal rules above.

Outputs: HOLES.md, holes-graph.json, holes-edges.txt, and the JSON embedded into holes.html.

    python3 scripts/build_holes.py
"""
from __future__ import annotations

import json
import re
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = "GoubaultLarrecq21"
LEAN_ROOT = ROOT / LIB
OUT_JSON = ROOT / "holes-graph.json"
OUT_HTML = ROOT / "holes.html"
OUT_MD = ROOT / "HOLES.md"
OUT_EDGES = ROOT / "holes-edges.txt"
AXIOMS_JSON = ROOT / "holes-axioms.json"
HTML_EMBED_MARKER = "/*HOLES_GRAPH_JSON*/"

IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+" + LIB + r"\.([A-Za-z0-9_.]+)", re.M)
SORRY_RE = re.compile(r"(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|structure|instance|class)\s+([^\s:({\[]+)", re.M)

# Short module ids (relative to GoubaultLarrecq21/) that have been built, shaken and checked.
# See AGENTS.md: add an id only after a successful `lake build` of that module.
VERIFIED: set[str] = {
    # Add a module id only after a successful `lake build` of that module with no sorry.
    "Dcpo",
    "DirectedHelpers",
    "ScottContinuous",
    "WayBelow",
    "ContinuousDcpo",
    "IsFinitelySeparated",
    "IsFSDomain",
    "ScottOpen",
    "ContValuation",
    "pushforward",
    "SubprobSet",
    "ProbValuation",
    "dirac",
    "openDiff",
    "Dissection",
    "IsSimpleValuation",
    "SubprobValuation",
    "diffVal",
    "profile",
    "profileRange",
    "preimageUpperScottOpen",
    "openA",
    "openB",
    "cellC",
    "profileRep",
    "anchor",
    "Component2",
    "ProfileData",
    "cellVal",
    "TentParams",
    "clamp",
    "wPlusReal",
    "wTentReal",
    "WPlusReal",
    "FPlusReal",
    "psiReal",
    "wPlus",
    "wTent",
    "FPlus",
    "psiBuf",
    "eta",
    "activeProfiles",
    "finsetExistsMinimalSubset",
    "ennrealEqAddTsubOfAddEq",
    "upperEraseMinimalProps",
    "upperPreimageScottOpen",
    "telescopingInter",
    "component3Telescoping",
    "component3PushforwardSum",
    "kappa",
    "rawTerm",
    "rawCoeff",
    "anchorCoeff",
    "coeffMax",
    "anchorBound",
    "indReal",
    "approxOp",
    "approxOpReal",
    "cellPushReal",
    "cellSelfTaperLe",
    "atomAddUpdates",
    "upwardMoveUpdates",
    "splittingLemmaSimple",
    "component6ElementaryTransport",
    "gridMesh",
    "gridVal",
    "sqFamily",
    "Component1",
    "Component3",
    "Component5",
    "Component6",
    "Component7",
    "Misc",
    "Main",
}

# Paper labels for modules that carry a numbered result or definition.
PAPER_LABEL: dict[str, str] = {
    "Dcpo": "dcpo (unpointed)",
    "ScottOpen": "Scott topology",
    "ScottContinuous": "Scott continuity",
    "WayBelow": "way-below ≪",
    "ContinuousDcpo": "continuous dcpo",
    "IsFinitelySeparated": "finitely separated map",
    "IsFSDomain": "FS-domain",
    "ContValuation": "continuous valuation V",
    "SubprobSet": "subprobability set",
    "SubprobValuation": "V_≤1",
    "ProbValuation": "V_1",
    "IsSimpleValuation": "simple valuations",
    "dirac": "Dirac δ_x",
    "openDiff": "crescent mass δ_μ (Jones §5.1)",
    "Dissection": "dissection (Jones §5.1)",
    "pushforward": "pushforward g_*μ",
    "ProfileData": "profile–anchor data (Component 2)",
    "TentParams": "log-tent parameters (Component 4)",
    "approxOp": "approximating operator Q (Component 5)",
    "sqFamily": "square family {h²}",
    "Component1": "Component 1: square saturation",
    "Component2": "Component 2: profiles",
    "Component3": "Component 3: cell valuations",
    "Component5": "Component 5: capacity & separation",
    "Component6": "Component 6: Scott continuity of Q",
    "Component7": "Component 7: batch reaching",
    "Main": "Main theorems (V, V_≤1, V_1)",
}

SECTIONS = {
    "Core": "Domain theory core",
    "Valuation": "Continuous valuations",
    "Profile": "Profile–anchor decomposition",
    "Tent": "Logarithmic tent & buffers",
    "Operator": "Approximating operator Q",
    "Component": "Proof components 1–7",
    "Main": "Main theorems",
    "Misc": "Auxiliary",
}

# Map flat module id → section key (modules live directly under GoubaultLarrecq21/).
MODULE_SECTION: dict[str, str] = {
    "Dcpo": "Core", "DirectedHelpers": "Core", "ScottContinuous": "Core",
    "WayBelow": "Core", "ContinuousDcpo": "Core", "IsFinitelySeparated": "Core",
    "IsFSDomain": "Core", "ScottOpen": "Core",
    "ContValuation": "Valuation", "SubprobSet": "Valuation",
    "SubprobValuation": "Valuation", "ProbValuation": "Valuation",
    "IsSimpleValuation": "Valuation", "dirac": "Valuation", "pushforward": "Valuation",
    "openDiff": "Valuation", "diffVal": "Valuation", "cellVal": "Valuation",
    "Dissection": "Valuation",
    "profile": "Profile", "profileRange": "Profile", "preimageUpperScottOpen": "Profile",
    "openA": "Profile", "openB": "Profile", "cellC": "Profile", "profileRep": "Profile",
    "anchor": "Profile", "ProfileData": "Profile",
    "TentParams": "Tent", "clamp": "Tent", "wPlusReal": "Tent", "wTentReal": "Tent",
    "WPlusReal": "Tent", "FPlusReal": "Tent", "psiReal": "Tent",
    "wPlus": "Tent", "wTent": "Tent", "FPlus": "Tent", "psiBuf": "Tent",
    "eta": "Operator", "kappa": "Operator", "rawTerm": "Operator", "rawCoeff": "Operator",
    "anchorCoeff": "Operator", "coeffMax": "Operator", "approxOp": "Operator",
    "anchorBound": "Operator", "activeProfiles": "Operator", "gridMesh": "Operator",
    "gridVal": "Operator", "approxOpReal": "Operator", "cellPushReal": "Operator",
    "indReal": "Operator", "sqFamily": "Operator",
    "Component1": "Component", "Component2": "Component", "Component3": "Component",
    "Component5": "Component", "Component6": "Component", "Component7": "Component",
    "Main": "Main", "Misc": "Misc",
}

# Main results of the paper (shown highlighted; compared in comparator.json).
PAPER_GOALS = ["Main", "IsFSDomain", "ContValuation", "approxOp"]


def strip_lean_comments(text: str) -> str:
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def sorry_decls(code: str) -> list[str]:
    """Names of declarations whose body contains `sorry` (by position)."""
    decls = [(m.start(), m.group(2)) for m in DECL_RE.finditer(code)]
    names = []
    for m in SORRY_RE.finditer(code):
        owner = None
        for pos, name in decls:
            if pos <= m.start():
                owner = name
        if owner and owner not in names:
            names.append(owner)
    return names


PAPER_BOLD_RE = re.compile(r"^\*\*(Theorem|Lemma|Proposition|Corollary|Remark|Assumption|Definition|Eq)")
SUBGOAL_RE = re.compile(r"^\*\*Subgoal\*\*\s*(?:\(([^)]*)\))?")
DOC_DECL_RE = re.compile(
    r"(?:/--(?P<doc>(?:(?!-/).)*?)-/\s*)?(?:set_option[^\n]*\bin\s*\n\s*)?(?:open scoped[^\n]*\bin\s*\n\s*)?"
    r"(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|structure)\s+(?P<name>[^\s:({\[]+)", re.S)
NS_RE = re.compile(r"^(namespace|end)\s+([A-Za-z0-9_.']+)\s*$", re.M)


def declarations(raw: str):
    """(kind, full name, docstring, body) for each top-level declaration of a module."""
    ns_events = [(m.start(), m.group(1), m.group(2)) for m in NS_RE.finditer(raw)]
    found = list(DOC_DECL_RE.finditer(raw))
    out = []
    for k, m in enumerate(found):
        start = m.start("kind")
        end = found[k + 1].start() if k + 1 < len(found) else len(raw)
        stack = []
        for pos, ev, name in ns_events:
            if pos > start:
                break
            if ev == "namespace":
                stack.append(name)
            elif stack and stack[-1] == name:
                stack.pop()
        prefix = ".".join(x for x in stack if x != LIB)
        full = f"{prefix}.{m.group('name')}" if prefix else m.group("name")
        doc = " ".join((m.group("doc") or "").split())
        body = strip_lean_comments(raw[start:end])
        # `end X` / `namespace X` / `section X` lines are scoping, not references (a trailing
        # `end eq_18` once created a spurious subgoal -> goal edge and a cycle).
        body = re.sub(r"(?m)^[ \t]*(?:end|namespace|section)\b.*$", "", body)
        out.append((m.group("kind"), full, doc, body))
    return out


def subgoals_of(mod: str, raw: str):
    subs = []
    for kind, name, doc, body in declarations(raw):
        tag = SUBGOAL_RE.match(doc)
        if kind in ("theorem", "lemma"):
            if PAPER_BOLD_RE.match(doc) and not tag:
                continue
        elif not tag:
            continue
        parent = (tag.group(1) if tag and tag.group(1) else None)
        subs.append({"name": name, "kind": kind, "parentLabel": parent, "tagged": bool(tag),
                     "sorryCount": len(SORRY_RE.findall(body)), "doc": doc, "body": body})
    return subs


# Lean identifiers may include Unicode letters (e.g. residualα_union_Ici).
IDENT_RE = re.compile(
    r"(?<![\w.'])@?((?:[^\W\d]|_)(?:\w|')*(?:\.(?:[^\W\d]|_)(?:\w|')*)*)",
    re.UNICODE,
)


def import_closure(direct):
    """Transitive closure of the module import relation (module -> set of imported modules)."""
    closure = {}

    def go(m, stack=()):
        if m in closure:
            return closure[m]
        acc = set()
        for dep in direct.get(m, ()):
            if dep in stack:
                continue
            acc.add(dep)
            acc |= go(dep, stack + (m,))
        closure[m] = acc
        return acc

    for m in direct:
        go(m)
    return closure


def reference_edges(nodes, decls_by_mod, direct):
    """`uses` edges `A -> B`: the source text (statement or proof) of declaration `B` names the
    subgoal `A`. `B` is a subgoal node, or the module goal node for an untagged paper
    declaration. Names resolve as Lean would see them: the full name, or a suffix of it, among
    subgoals of the same module or of a (transitively) imported module; ties go to the candidate
    sharing the longest namespace prefix with `B`."""
    closure = import_closure(direct)
    index = defaultdict(list)
    for sid, n in nodes.items():
        if n.get("kind") == "subgoal":
            full = sid.split("::", 1)[1]
            index[full.split(".")[-1]].append((full, n["parentGoal"], sid))
    out = set()
    for mod, decls in decls_by_mod.items():
        visible = closure.get(mod, set()) | {mod}
        for full_b, target, body in decls:
            ns_b = full_b.split(".")[:-1]
            for m in IDENT_RE.finditer(body):
                tok = m.group(1)
                cands = [(f, pm, sid) for f, pm, sid in index.get(tok.split(".")[-1], ())
                         if pm in visible and sid != target and (f == tok or f.endswith("." + tok))]
                if not cands:
                    continue

                def score(c):
                    ns = c[0].split(".")[:-1]
                    k = 0
                    while k < min(len(ns), len(ns_b)) and ns[k] == ns_b[k]:
                        k += 1
                    return (c[1] == mod, k)

                best = max(score(c) for c in cands)
                for c in cands:
                    if score(c) == best:
                        out.add((c[2], target))
    return out


def discover():
    nodes, edges = {}, []
    decls_by_mod = {}
    for path in sorted(LEAN_ROOT.rglob("*.lean")):
        mod = ".".join(path.relative_to(LEAN_ROOT).with_suffix("").parts)
        raw = path.read_text(encoding="utf-8")
        code = strip_lean_comments(raw)
        kinds = defaultdict(int)
        for m in DECL_RE.finditer(code):
            kinds[m.group(1)] += 1
        sec = MODULE_SECTION.get(mod, mod.split(".")[0])
        nodes[mod] = {
            "id": mod,
            "label": mod.split(".")[-1],
            "section": sec,
            "sectionTitle": SECTIONS.get(sec, sec),
            "paper": PAPER_LABEL.get(mod),
            "file": f"{LIB}/{path.relative_to(LEAN_ROOT).as_posix()}",
            "sorryCount": len(SORRY_RE.findall(code)),
            "holes": sorry_decls(code),
            "declKinds": dict(kinds),
            "paperGoal": mod in PAPER_GOALS,
            "verified": mod in VERIFIED,
        }
        for dep in IMPORT_RE.findall(raw):
            edges.append((dep, mod))
        nodes[mod]["subgoals"] = subgoals_of(mod, raw)
        sub_names = {sg["name"] for sg in nodes[mod]["subgoals"]}
        decls_by_mod[mod] = [(name, mod, body) for kind, name, doc, body in declarations(raw)
                             if name not in sub_names]
    edges = [(a, b) for a, b in edges if a in nodes and b in nodes]
    direct = defaultdict(set)
    for a, b in edges:
        direct[b].add(a)
    sub_edges = []
    for mod in list(nodes):
        n = nodes[mod]
        n["kind"] = "goal"
        for sg in n.pop("subgoals"):
            sid = f"{mod}::{sg['name']}"
            parent = sg["parentLabel"] or n["paper"] or mod
            nodes[sid] = {
                "id": sid, "label": sg["name"].split(".")[-1], "kind": "subgoal",
                "section": n["section"], "sectionTitle": n["sectionTitle"],
                "paper": f"subgoal of {parent}", "parentGoal": mod, "tagged": sg["tagged"],
                "file": n["file"], "sorryCount": sg["sorryCount"],
                "holes": [sg["name"]] if sg["sorryCount"] else [], "declKinds": {sg["kind"]: 1},
                "paperGoal": False, "verified": True, "doc": sg["doc"],
            }
            sub_edges.append((sid, mod))
            decls_by_mod[mod].append((sg["name"], sid, sg["body"]))
            # Do not copy module hard-import edges onto every subgoal tip: that made leaf
            # open tips look blocked on unrelated import work (e.g. ContinuousDcpo). Tip
            # readiness is gated by `uses` citations and the parent goal by imports.
    uses = reference_edges(nodes, decls_by_mod, direct)
    return nodes, sorted(set(edges)), sorted(set(sub_edges) | uses), uses


def transitive_reduction(nodes, edges):
    succ = defaultdict(set)
    for a, b in edges:
        succ[a].add(b)

    def reach(src, skip):
        seen, stack = set(), [x for x in succ[src] if x != skip]
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            stack.extend(succ[x])
        return seen

    return [(a, b) for a, b in edges if b not in reach(a, b)]


STATUSES = ("open", "blocked", "provisional", "done")


def build():
    nodes, edges, sub_edges, uses = discover()
    edges = sorted(set(edges) | set(sub_edges))
    deps = defaultdict(set)
    for a, b in edges:
        deps[b].add(a)
    sub_uses = defaultdict(set)
    for a, b in uses:
        sub_uses[b].add(a)
    status: dict[str, str] = {}
    axioms: dict[str, list[str]] = {}
    if AXIOMS_JSON.exists():
        axioms = json.loads(AXIOMS_JSON.read_text(encoding="utf-8")).get("axioms", {})
    for m, n in nodes.items():
        if n["kind"] == "subgoal" and m in axioms:
            n["axioms"] = axioms[m]
            if "sorryAx" not in axioms[m]:
                status[m] = "done"
            else:
                status[m] = "open" if n["sorryCount"] else "blocked"
    # A subgoal with its own `sorry` is only available (open) once every subgoal it cites is done.
    for m, n in nodes.items():
        if status.get(m) == "open" and any(status.get(a) != "done" for a in sub_uses[m]):
            status[m] = "blocked"

    def done(m, stack=()):
        if m in status:
            return status[m] == "done"
        ok = (nodes[m]["verified"] and nodes[m]["sorryCount"] == 0
              and all(done(d, stack + (m,)) for d in deps[m] if d not in stack))
        status[m] = "done" if ok else "?"
        return ok

    for m in nodes:
        done(m)
    for m in nodes:
        if status[m] == "?":
            status[m] = "open" if all(status[d] == "done" for d in deps[m]) else "blocked"
    # A subgoal tip is only open once every *cited* subgoal (`uses`) is done. Module import
    # edges gate the parent goal, not helper tips (see discover()).
    for m, n in nodes.items():
        if n["kind"] == "subgoal" and status[m] == "open" and any(
                status.get(d) != "done" for d in sub_uses[m]):
            status[m] = "blocked"
    for m, n in nodes.items():
        n["status"] = status[m]
        n["deps"] = sorted(deps[m])
        n["blockers"] = ([] if status[m] == "done" else
                         sorted(d for d in deps[m] if status[d] != "done"))
        if n["kind"] == "subgoal":
            n["detail"] = (("sorry: " if n["sorryCount"] else "proved: ") + n["id"].split("::")[1]
                           + f" — {n['paper']} (in {n['parentGoal']})"
                           + ("" if n["tagged"] else " [UNTAGGED: add **Subgoal** (…) to its docstring]")
                           + ("" if "axioms" not in n else
                              " · axioms: " + (", ".join(n["axioms"]) or "none")))
        elif n["sorryCount"]:
            n["detail"] = f"{n['sorryCount']} sorry: " + ", ".join(n["holes"])
        elif not n["verified"]:
            n["detail"] = "No sorry; not yet in VERIFIED (build + review, then add)."
        else:
            n["detail"] = "Verified (builds, no sorry)."
    # Provisional: blocked only through dependencies, no `sorry` in the node's own text.
    for m, n in nodes.items():
        if n["status"] == "blocked" and n["sorryCount"] == 0 and not n["holes"]:
            n["status"] = "provisional"
            n["detail"] = "PROVISIONAL (no sorry of its own; waiting on dependencies) · " + n["detail"]
    red = transitive_reduction(nodes, edges)
    total = sum(n["sorryCount"] for n in nodes.values() if n["kind"] == "goal")
    counts = {s: sum(1 for n in nodes.values() if n["status"] == s) for s in STATUSES}
    goal_counts = {s: sum(1 for n in nodes.values() if n["kind"] == "goal" and n["status"] == s)
                   for s in STATUSES}
    sub_counts = {s: sum(1 for n in nodes.values() if n["kind"] == "subgoal" and n["status"] == s)
                  for s in STATUSES}
    return {
        "updated": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "paper": "A. Ananova and R. Cont, A pathwise Ito formula for weakly differentiable "
                 "functions, arXiv:2608.07365v2",
        "sorryCount": total,
        "counts": counts,
        "goalCounts": goal_counts,
        "subgoalCounts": sub_counts,
        "untagged": sorted(n["id"] for n in nodes.values() if n["kind"] == "subgoal" and not n["tagged"]),
        "legend": {
            "open": "All imported modules done — prove / verify next",
            "blocked": "Waiting on unfinished imported modules (subgoals: cites a subgoal that "
                       "is not done yet)",
            "provisional": "Provisionally done: no sorry in its own text, waiting only on "
                           "unfinished dependencies (becomes done when the axiom check is clean)",
            "done": "Verified (goals: listed in VERIFIED, no sorry, deps done; subgoals: "
                    "sorryAx not among its #print axioms)",
        },
        "notes": [
            "Goals: one node per GoubaultLarrecq21 .lean module (root barrel omitted). Subgoals: one "
            "node per helper lemma/def (Module::Name), with a dashed outline and an edge into "
            "the goal that depends on it.",
            "Hard edge B→A: A directly imports B. Uses edge B→A: the statement or proof of A "
            "names subgoal B. Drawn edges are transitively reduced; goal status uses all direct "
            "imports.",
            "Subgoal status comes from the axiom check (scripts/axioms_check.py → "
            "holes-axioms.json): done exactly when sorryAx is not among its #print axioms.",
            "Paper goals: " + ", ".join(PAPER_GOALS) + ".",
            "Regenerate with: python3 scripts/axioms_check.py && python3 scripts/build_holes.py",
        ],
        "paperGoals": PAPER_GOALS,
        "nodes": [nodes[m] for m in sorted(nodes)],
        "edges": [{"from": a, "to": b, "kind": "subgoal" if "::" in a and b in nodes and "::" not in b
                   and nodes[a].get("parentGoal") == b else ("uses" if (a, b) in uses else "hard")}
                  for a, b in edges],
        "drawEdges": [{"from": a, "to": b} for a, b in red],
    }


def write_md(data):
    nodes = data["nodes"]
    c = data["counts"]
    L = [
        "# Proof holes (Goubault-Larrecq Problem 2.1 / GoubaultLarrecq21)",
        "",
        "File-level inventory of Lean modules. A module is **done** only if it is listed in "
        "`VERIFIED` in `scripts/build_holes.py`, all hard import-deps are done, **and** the file "
        "contains no `sorry`. A subgoal is **done** exactly when `sorryAx` is not among its "
        "`#print axioms` (recorded by `scripts/axioms_check.py` in `holes-axioms.json`); it is "
        "**open** if its own body has `sorry`, and **blocked** if it uses `sorry` only through "
        "lemmas it cites.",
        "",
        f"**Updated:** {data['updated']}  ",
        f"**`sorry` occurrences:** {data['sorryCount']} · {c['open']} open · {c['blocked']} blocked · "
        f"{c['done']} done + {c['provisional']} provisional (goals + subgoals) · goals {data['goalCounts']} · subgoals {data['subgoalCounts']} · "
        f"{sum(1 for n in nodes if n['sorryCount'] and n['kind'] == 'goal')} file(s) with `sorry`.",
        "",
        "**Live board:** [`holes.html`](holes.html) (graph embedded; open the file directly).",
        "",
        "```bash",
        "python3 scripts/axioms_check.py  # after lake build: #print axioms per subgoal -> holes-axioms.json",
        "python3 scripts/build_holes.py   # refreshes HOLES.md, holes-graph.json, holes-edges.txt, holes.html",
        "scripts/serve_holes.sh           # http://127.0.0.1:8772/holes.html",
        "```",
        "",
        "## Paper goals",
        "",
        "| Status | Module | Paper | `sorry` | Holes |",
        "|---|---|---|---|---|",
    ]
    by = {n["id"]: n for n in nodes}
    for g in data["paperGoals"]:
        n = by[g]
        L.append(f"| {n['status']} | `{g}` | {n['paper'] or ''} | {n['sorryCount']} | "
                 f"{', '.join('`'+h+'`' for h in n['holes'])} |")
    L += ["", "## Open now", ""]
    opens = [n for n in nodes if n["status"] == "open" and n["kind"] == "goal"]
    if opens:
        L += ["| Module | Paper | `sorry` | Holes |", "|---|---|---|---|"]
        for n in opens:
            L.append(f"| `{n['id']}` | {n['paper'] or ''} | {n['sorryCount']} | "
                     f"{', '.join('`'+h+'`' for h in n['holes']) or '(review → VERIFIED)'} |")
    else:
        L.append("_None._")
    L += ["", "## Subgoals (helper lemmas/defs)", "",
          "Each helper a goal depends on is its own board node `Module::Name`. Label it by opening "
          "its docstring with `**Subgoal** (<paper item>)`.", "",
          "| Status | Subgoal | Label | `sorry` |", "|---|---|---|---|"]
    for n in nodes:
        if n["kind"] == "subgoal":
            L.append(f"| {n['status']} | `{n['id']}` | {n['paper']}{'' if n['tagged'] else ' (untagged)'} | "
                     f"{n['sorryCount']} |")
    L += ["", "## All modules by section", ""]
    for sec, title in SECTIONS.items():
        mods = [n for n in nodes if n["section"] == sec and n["kind"] == "goal"]
        if not mods:
            continue
        L += [f"### {title}", "", "| Status | Module | Paper | `sorry` | Blocked by |", "|---|---|---|---|---|"]
        for n in mods:
            L.append(f"| {n['status']} | `{n['id']}` | {n['paper'] or ''} | {n['sorryCount']} | "
                     f"{', '.join('`'+b+'`' for b in n['blockers'])} |")
        L.append("")
    OUT_MD.write_text("\n".join(L) + "\n", encoding="utf-8")


def write_edges(data):
    L = ["# Direct import GoubaultLarrecq21 deps (for blocking / build order)"]
    L += [f"{e['from']} -{'uses' if e['kind'] == 'uses' else 'hard'}-> {e['to']}" for e in data["edges"]]
    OUT_EDGES.write_text("\n".join(L) + "\n", encoding="utf-8")


def embed_html(data):
    if not OUT_HTML.exists():
        return
    html = OUT_HTML.read_text(encoding="utf-8")
    pat = re.compile(r"const EMBEDDED_HOLES_GRAPH = .*?; " + re.escape(HTML_EMBED_MARKER), re.S)
    blob = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    new = f"const EMBEDDED_HOLES_GRAPH = {blob}; {HTML_EMBED_MARKER}"
    html, k = pat.subn(lambda _m: new, html)
    if k != 1:
        raise SystemExit("holes.html: embed marker not found")
    OUT_HTML.write_text(html, encoding="utf-8")


def main():
    data = build()
    try:
        import sys
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import difficulty
        difficulty.annotate(data)
    except Exception as ex:  # the board must still build
        print("warning: difficulty scoring failed:", ex)
    OUT_JSON.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    write_md(data)
    write_edges(data)
    embed_html(data)
    c = data["counts"]
    g = data["goalCounts"]; sc = data["subgoalCounts"]
    print(f"{sum(1 for n in data['nodes'] if n['kind'] == 'goal')} modules, "
          f"{sum(1 for n in data['nodes'] if n['kind'] == 'subgoal')} subgoals, {data['sorryCount']} sorry; "
          f"goals {g['open']} open / {g['blocked']} blocked / {g['done']} done + "
          f"{g['provisional']} provisional; "
          f"subgoals {sc['open']} open / {sc['blocked']} blocked / {sc['done']} done + "
          f"{sc['provisional']} provisional")
    for u in data["untagged"]:
        print("warning: untagged subgoal", u)


if __name__ == "__main__":
    main()
