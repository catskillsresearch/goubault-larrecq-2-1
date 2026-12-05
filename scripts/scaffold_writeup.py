#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Scaffold the GoubaultLarrecq21 writeup tree: one Markdown leaf per Lean module.

Narrative order (passs1.md, lightly shaped for reading):

  Preliminaries → Component1 → … → Component7 → MainTheorems

Layout::

  GoubaultLarrecq21.md              root: title + chapter list
  Writeup/Abstract.md, Introduction.md
  Writeup/{Section}.md              barrel + per-section module SVG
  Writeup/GoubaultLarrecq21.svg     cross-section import graph (Introduction)
  Writeup/{Section}/{Leaf}.md       one leaf per Lean module

Usage (repo root)::

    python3 scripts/scaffold_writeup.py
    python3 scripts/scaffold_writeup.py --force-prose   # regenerate stub English

By default, existing ``*_ailean.txt`` / ``*_aisummary.txt`` are preserved so
hand-written mathematical English is not clobbered by PDF rebuilds.
"""

from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "GoubaultLarrecq21"
WRITEUP = ROOT / "Writeup"
GITHUB = "https://github.com/catskillsresearch/goubault-larrecq-2-1/blob/main/"
OVERVIEW_NAME = "GoubaultLarrecq21"

sys.path.insert(0, str(Path(__file__).resolve().parent))
from writeup_paper_boxes import (  # noqa: E402
    ALIGNMENT,
    MODULE_SECTION,
    MODULE_TITLES,
    PAPER_BOXES,
    SECTION_BLURBS,
    SECTION_IDS,
    SECTION_TITLES,
)

LEAN_IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|meta\s+)*import\s+GoubaultLarrecq21(?:\.(\S+))?",
    re.M,
)
DECL_RE = re.compile(
    r"(?P<doc>(?:/--[\s\S]*?--/\s*)?)"
    r"(?P<mods>(?:(?:private|protected|noncomputable|public|scoped|local)\s+)*)"
    r"(?P<kind>theorem|lemma|def|structure|class|abbrev|inductive|instance|opaque)\s+"
    r"(?P<name>[A-Za-z0-9_'.]+)",
    re.M,
)

GREEN_DIV = (
    '<div class="sourcequote" style="border:1px solid #2f7d57; background:#eef7f1; '
    'border-radius:4px; padding:0.1em 0.9em; margin:0.7em 0;">'
)


def all_modules() -> list[str]:
    return sorted(p.stem for p in LEAN_DIR.glob("*.lean"))


def section_of(mod: str) -> str:
    if mod not in MODULE_SECTION:
        raise SystemExit(f"{mod} has no writeup section in MODULE_SECTION")
    return MODULE_SECTION[mod]


def leaf_name(mod: str) -> str:
    return "LibraryRoot" if mod == "ROOT" else mod


def lean_path(mod: str) -> Path:
    if mod == "ROOT":
        return ROOT / "GoubaultLarrecq21.lean"
    return LEAN_DIR / f"{mod}.lean"


def lean_rel(mod: str) -> str:
    if mod == "ROOT":
        return "GoubaultLarrecq21.lean"
    return f"GoubaultLarrecq21/{mod}.lean"


def lean_text(mod: str) -> str:
    return lean_path(mod).read_text(encoding="utf-8")


def imports_of(mod: str) -> list[str]:
    out: list[str] = []
    for m in LEAN_IMPORT_RE.findall(lean_text(mod)):
        if not m:
            out.append("ROOT")
        else:
            # Flatten nested names if any (flat library).
            out.append(m.split(".")[-1])
    return out


def topo_order(mods: list[str]) -> list[str]:
    mset = set(mods)
    done: list[str] = []
    seen: set[str] = set()

    def visit(m: str) -> None:
        if m in seen:
            return
        seen.add(m)
        for d in sorted(imports_of(m)):
            if d in mset:
                visit(d)
        done.append(m)

    for m in sorted(mods):
        visit(m)
    return done


def module_doc_parts(text: str) -> tuple[str, str]:
    """Return `(heading, body)` from the first non-copyright module doc.

    Lean `/-! # Title … -/` headings must not be collapsed into a single
    markdown `#` line (that turns the whole paragraph into a PDF subsection).
    """
    for m in re.finditer(r"/-[-!]?\s*(.*?)-/", text, re.S):
        raw = m.group(1).strip()
        if raw.lower().startswith("copyright"):
            continue
        if raw.lstrip().startswith("**Subgoal**"):
            continue
        lines = raw.splitlines()
        heading = ""
        body_lines: list[str] = []
        for i, ln in enumerate(lines):
            s = ln.strip()
            if not heading and s.startswith("#"):
                heading = re.sub(r"^#+\s*", "", s).strip()
                body_lines = lines[i + 1 :]
                break
            if s:
                body_lines = lines[i:]
                break
        body = re.sub(r"\s+", " ", "\n".join(body_lines)).strip()
        return heading, body
    return "", ""


def module_doc(text: str) -> str:
    heading, body = module_doc_parts(text)
    if heading and body:
        return f"{heading}. {body}"
    return heading or body


def decls_of(text: str) -> list[dict]:
    out = []
    for m in DECL_RE.finditer(text):
        doc = re.sub(
            r"\s+", " ", (m.group("doc") or "").replace("/--", "").replace("-/", "")
        ).strip()
        out.append({"kind": m.group("kind"), "name": m.group("name"), "doc": doc})
    return out


def pretty_title(mod: str) -> str:
    if mod in MODULE_TITLES:
        return MODULE_TITLES[mod]
    return re.sub(r"(?<!^)(?=[A-Z])", " ", mod).strip()


def undouble_tex(s: str) -> str:
    return s.replace("\\\\", "\\")


def format_math(boxes: list[dict]) -> str:
    """Exact source quotations in green boxes (not paraphrases)."""
    parts = []
    for b in boxes:
        source = b.get("source", "Source").strip()
        ref = b.get("ref", "").strip()
        page = b.get("page")
        if page and ref:
            loc = f"p. {page}, {ref}"
        elif page:
            loc = f"p. {page}"
        elif ref:
            loc = ref
        else:
            loc = "excerpt"
        parts.append(
            f"{GREEN_DIV}\n\n**{source}, {loc} (exact quotation)**\n\n"
            f"{undouble_tex(b['text']).strip()}\n\n</div>\n"
        )
    return "\n".join(parts)


STUB_MARKER = "Stated and proved in Lean; see the source listing below."


def english_of(mod: str, text: str) -> str:
    """Placeholder English only. Prefer hand-written ``*_ailean.txt`` accounts.

    Scaffold stubs must never claim a mathematical statement was 'stated and
    proved' without giving the statement. Real prose is produced by translating
    the Lean module into definitions, theorem statements, and proof sketches.
    """
    parts = [
        "The following is a mathematical-English account of every definition, "
        "structure, class, theorem and lemma in this Lean module, written from "
        "the Lean source and its docstrings.\n"
    ]
    heading, body = module_doc_parts(text)
    if heading:
        parts.append(f"**{heading}.**\n")
    if body:
        parts.append(body + "\n")
    note = ALIGNMENT.get(mod)
    if note:
        parts.append("**Novelty / provenance.** " + note.strip() + "\n")
    decls = decls_of(text)
    if not decls:
        parts.append(
            "This file introduces no additional mathematical declarations "
            "(it is an import barrel or a thin wrapper).\n"
        )
    kind_map = {
        "def": "Definition",
        "abbrev": "Abbreviation",
        "structure": "Structure",
        "class": "Class",
        "inductive": "Inductive type",
        "theorem": "Theorem",
        "lemma": "Lemma",
        "instance": "Instance",
        "opaque": "Opaque definition",
    }
    for d in decls:
        kind = kind_map.get(d["kind"], d["kind"].capitalize())
        if d["doc"]:
            parts.append(f"**{kind}** (`{d['name']}`). {d['doc']}\n")
        else:
            parts.append(
                f"**{kind}** (`{d['name']}`). "
                f"[English account pending: translate from `GoubaultLarrecq21/{mod}.lean`.]\n"
            )
    return "\n".join(parts)


def is_stub_prose(path: Path) -> bool:
    if not path.is_file():
        return True
    text = path.read_text(encoding="utf-8")
    return STUB_MARKER in text or "[English account pending:" in text


def summary_of(mod: str, text: str) -> str:
    heading, body = module_doc_parts(text)
    # Prefer the first sentence of the prose body; fall back to the Lean
    # module heading / MODULE_TITLES — never emit a markdown `#` line here.
    src = body or heading or pretty_title(mod)
    s = re.split(r"(?<=\.)\s", src, maxsplit=1)[0].strip()
    # Avoid truncating at "Problem 2.1."-style section numbers mid-title.
    if len(s) < 24 and body and body != s:
        s = re.split(r"(?<=\.)\s", body, maxsplit=1)[0].strip()
    if not s.endswith("."):
        s += "."
    return s + "\n"


def write_leaf(sec: str, mod: str, *, force_prose: bool = False) -> str:
    leaf = leaf_name(mod)
    out = WRITEUP / sec
    out.mkdir(parents=True, exist_ok=True)
    text = lean_text(mod)
    title = pretty_title(mod)
    boxes = PAPER_BOXES.get(mod, [])
    math = out / f"{leaf}_math.txt"
    if boxes:
        math.write_text(format_math(boxes), encoding="utf-8")
    elif math.exists():
        math.unlink()
    summary_path = out / f"{leaf}_aisummary.txt"
    ailean_path = out / f"{leaf}_ailean.txt"
    if force_prose or is_stub_prose(ailean_path):
        # Only (re)write stubs. Hand-translated mathematical English is preserved.
        if force_prose or is_stub_prose(summary_path):
            summary_path.write_text(summary_of(mod, text), encoding="utf-8")
        ailean_path.write_text(english_of(mod, text), encoding="utf-8")
    elif not summary_path.is_file():
        summary_path.write_text(summary_of(mod, text), encoding="utf-8")
    rel = lean_rel(mod)
    depth = "../" * 2
    lines = [f"# {title}", ""]
    if math.exists():
        lines += [f'@import "{leaf}_math.txt" {{code_block=false}}', ""]
    lines += [
        f'@import "{leaf}_aisummary.txt" {{code_block=false}}',
        "",
        f'@import "{leaf}_ailean.txt" {{code_block=false}}',
        "",
        f"**[{rel}]({GITHUB}{rel})**",
        "",
        f'@import "{depth}{rel}"',
        "",
    ]
    (out / f"{leaf}.md").write_text("\n".join(lines), encoding="utf-8")
    return title


def _dot_escape(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _dot_label(s: str, width: int = 28) -> str:
    # Strip simple TeX for Graphviz labels.
    plain = re.sub(r"\$([^$]*)\$", r"\1", s)
    plain = plain.replace("\\mathbf{", "").replace("\\le", "≤").replace("}", "")
    words = plain.split()
    lines: list[str] = []
    cur = ""
    for w in words:
        trial = f"{cur} {w}".strip()
        if len(trial) <= width:
            cur = trial
        else:
            if cur:
                lines.append(cur)
            cur = w
    if cur:
        lines.append(cur)
    return "\\n".join(_dot_escape(line) for line in lines) if lines else _dot_escape(plain)


def build_section_svg(sec: str, mods: list[str], titles: dict[str, str]) -> None:
    mods = [m for m in mods if m != "ROOT"]
    mset = set(mods)
    lines = [
        f"digraph {sec} {{",
        '  graph [rankdir=TD, bgcolor="white", pad="0.15", nodesep="0.22",',
        '         ranksep="0.40", pack=true, packmode="array_u2", size="8.2,9.5!"];',
        '  node [shape=box, style="rounded,filled", fillcolor="#ecfdf5",',
        '        color="#047857", fontname="Helvetica", fontsize=9,',
        '        fontcolor="#064e3b", margin="0.10,0.06", width=2.2];',
        '  edge [color="#64748b", arrowsize=0.6];',
        "",
    ]
    for m in mods:
        lines.append(
            f'  "{m}" [label="{_dot_label(titles[m])}", '
            f'URL="{sec}/{leaf_name(m)}.md", tooltip="{lean_rel(m)}"];'
        )
    lines.append("")
    for m in mods:
        for d in sorted(set(imports_of(m))):
            if d in mset and d != m:
                lines.append(f'  "{d}" -> "{m}";')
    lines.append("}")
    dot = WRITEUP / f"{sec}.dot"
    svg = WRITEUP / f"{sec}.svg"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    try:
        subprocess.run(["dot", "-Tsvg", "-o", str(svg), str(dot)], check=True)
    except (FileNotFoundError, subprocess.CalledProcessError) as e:
        print(f"  warn: could not build {svg.name}: {e}", file=sys.stderr)


def write_barrel(sec: str, mods: list[str], titles: dict[str, str]) -> None:
    title = SECTION_TITLES[sec]
    lines = [f"# {title}", ""]
    blurb = SECTION_BLURBS.get(sec, "")
    if blurb:
        lines += [undouble_tex(blurb).strip(), ""]
    cap = (
        f"Module dependencies within {title}: arrows point from a prerequisite "
        f"module to the module that imports it; edges implied by longer paths "
        f"may still appear."
    )
    lines += [
        f'@import "{sec}.svg" {{code_block=false, caption="{cap}"}}',
        "",
        "Subsections follow Lean import order within this chapter.",
        "",
    ]
    for m in mods:
        lines.append(f"- [{titles[m]}]({sec}/{leaf_name(m)}.md)")
    lines.append("")
    (WRITEUP / f"{sec}.md").write_text("\n".join(lines), encoding="utf-8")


def reaches_without(
    edges: set[tuple[str, str]], src: str, dst: str, forbidden: tuple[str, str]
) -> bool:
    succ: dict[str, set[str]] = defaultdict(set)
    for a, b in edges:
        if (a, b) != forbidden:
            succ[a].add(b)
    seen = {src}
    stack = [src]
    while stack:
        x = stack.pop()
        for y in succ[x]:
            if y == dst:
                return True
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return False


def transitive_reduction(edges: set[tuple[str, str]]) -> set[tuple[str, str]]:
    keep = set(edges)
    for a, b in list(edges):
        if reaches_without(edges, a, b, (a, b)):
            keep.discard((a, b))
    return keep


def build_overview_svg(by_sec: dict[str, list[str]]) -> None:
    """Cross-section dependency SVG for the Introduction."""
    mod_to_sec = {}
    for sec, mods in by_sec.items():
        for m in mods:
            if m == "ROOT":
                continue
            mod_to_sec[m] = sec
    # Narrative rank (Prelim → C1…C7 → Main). Drop reverse edges so the
    # overview stays a DAG matching reading order; reverse imports still
    # appear in per-section graphs.
    rank = {sec: i for i, sec in enumerate(SECTION_IDS)}
    raw: set[tuple[str, str]] = set()
    for sec, mods in by_sec.items():
        for m in mods:
            if m == "ROOT":
                continue
            for d in imports_of(m):
                if d in mod_to_sec and mod_to_sec[d] != sec:
                    src, dst = mod_to_sec[d], sec
                    if rank[src] <= rank[dst]:
                        raw.add((src, dst))
    edges = transitive_reduction(raw)
    # Keep the closing spine visible even if only implied transitively.
    for a, b in (("Act1", "Act5"), ("Act4", "Act5"), ("Act2", "Act4"), ("Act3", "Act4")):
        if (a, b) in raw:
            edges.add((a, b))

    lines = [
        f"digraph {OVERVIEW_NAME} {{",
        '  graph [rankdir=TD, bgcolor="white", pad="0.2", nodesep="0.35",',
        '         ranksep="0.45", size="8.2,9.5!"];',
        '  node [shape=box, style="rounded,filled", fillcolor="#dbeafe",',
        '        color="#1e40af", fontname="Helvetica", fontsize=11,',
        '        fontcolor="#0f172a", margin="0.14,0.10"];',
        '  edge [color="#64748b", arrowsize=0.7];',
        "",
    ]
    for sec in SECTION_IDS:
        # Shorter overview labels.
        short = {
            "Preliminaries": "Preliminaries",
            "Act1": "Act 1: Square saturation",
            "Act2": "Act 2: Profiles / cells",
            "Act3": "Act 3: Tent / buffers",
            "Act4": "Act 4: Operator Q",
            "Act5": "Act 5: Reaching / readout",
        }[sec]
        lines.append(
            f'  "{sec}" [label="{_dot_label(short, width=26)}", URL="{sec}.md"];'
        )
    lines.append("")
    for a, b in sorted(edges):
        lines.append(f'  "{a}" -> "{b}";')
    lines.append("}")
    dot = WRITEUP / f"{OVERVIEW_NAME}.dot"
    svg = WRITEUP / f"{OVERVIEW_NAME}.svg"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    subprocess.run(["dot", "-Tsvg", "-o", str(svg), str(dot)], check=True)
    print(f"overview: {len(raw)} cross-section edges, {len(edges)} after reduction")


def ensure_root_md() -> None:
    path = ROOT / "GoubaultLarrecq21.md"
    if path.exists():
        return
    lines = [
        "---",
        "bibliography: references.bib",
        "---",
        "",
        "# Formalization of Goubault-Larrecq Problem 2.1",
        "",
        "- [Abstract](Writeup/Abstract.md)",
        "- [Introduction](Writeup/Introduction.md)",
    ]
    for sec in SECTION_IDS:
        lines.append(f"- [{SECTION_TITLES[sec]}](Writeup/{sec}.md)")
    lines.append("")
    path.write_text("\n".join(lines), encoding="utf-8")


def ensure_intro_stub() -> None:
    """Create Introduction.md once; later edits are hand-owned."""
    path = WRITEUP / "Introduction.md"
    if path.exists():
        return
    WRITEUP.mkdir(parents=True, exist_ok=True)
    cap = (
        "Chapter dependencies from the Lean import graph: arrows point from a "
        "prerequisite chapter to the chapter that uses it; edges implied by "
        "longer paths are omitted. Reverse imports (an earlier chapter importing "
        "a later helper) are omitted here so the diagram follows narrative order; "
        "they appear in the per-chapter module graphs."
    )
    path.write_text(
        "\n".join(
            [
                "# Introduction",
                "",
                f'@import "{OVERVIEW_NAME}.svg" {{code_block=false, caption="{cap}"}}',
                "",
                "This formalization follows the modular proof plan in `passs1.md`, "
                "organized for reading as:",
                "",
                "1. Preliminaries (dcpos, continuous valuations, FS-domains);",
                "2. Component 1 — finite-batch square saturation;",
                "3. Component 2 — profile–anchor decomposition;",
                "4. Component 3 — cell valuations and telescoping;",
                "5. Component 4 — two-sided logarithmic tent and buffers;",
                "6. Component 5 — approximating operator $Q$, capacity, finite separation;",
                "7. Component 6 — elementary transport and Scott continuity of $Q$;",
                "8. Component 7 — finite-batch reaching;",
                "9. Main theorems for $\\mathbf{V}$, $\\mathbf{V}_{\\le 1}$ and $\\mathbf{V}_1$.",
                "",
                "Each chapter opens with a module-dependency SVG for that chapter, "
                "then one subsection per Lean file. Where a declaration is tied to "
                "Goubault-Larrecq's Problem 2.1 statement or to a reference proof "
                "(e.g. Xi–Shen–Zhao, Jones), a green box quotes that source "
                "**exactly**. Novel material (extended $\\mathbf{V}$, two-sided tent, "
                "unpointed cases) is marked as such in the English account.",
                "",
            ]
        ),
        encoding="utf-8",
    )


def ensure_abstract_stub() -> None:
    path = WRITEUP / "Abstract.md"
    if path.exists():
        return
    path.write_text(
        "\n".join(
            [
                "# Abstract",
                "",
                "We formalize, in Lean 4 on Mathlib, answers to Goubault-Larrecq's "
                "Problem 2.1 on whether the continuous-valuation functors "
                "$\\mathbf{V}$, $\\mathbf{V}_{\\le 1}$ and $\\mathbf{V}_1$ preserve "
                "FS-domains. The development follows a modular plan: square "
                "saturation, profile–anchor cells, a two-sided logarithmic tent "
                "with self-taper buffer (for extended valuations), an approximating "
                "operator $Q$ with elementary transport, and finite-batch reaching. "
                "Pointed $\\mathbf{V}_{\\le 1}$/$\\mathbf{V}_1$ recover Xi–Shen–Zhao "
                "as the $K_0=1$ / retraction specializations; extended $\\mathbf{V}$ "
                "and unpointed cases are treated explicitly. The library is "
                "sorry-free.",
                "",
            ]
        ),
        encoding="utf-8",
    )


def main(argv: list[str] | None = None) -> int:
    import argparse

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--force-prose",
        action="store_true",
        help="overwrite *_ailean.txt / *_aisummary.txt with scaffold stubs",
    )
    args = ap.parse_args(argv)

    WRITEUP.mkdir(parents=True, exist_ok=True)
    mods = all_modules() + ["ROOT"]
    missing = [m for m in mods if m not in MODULE_SECTION]
    if missing:
        raise SystemExit(f"modules missing from MODULE_SECTION: {missing}")
    by_sec: dict[str, list[str]] = {s: [] for s in SECTION_IDS}
    for mod in mods:
        if not lean_path(mod).is_file():
            print(f"missing {mod}", file=sys.stderr)
            continue
        by_sec[section_of(mod)].append(mod)
    total = 0
    for sec in SECTION_IDS:
        ordered = topo_order(by_sec[sec])
        titles = {
            m: write_leaf(sec, m, force_prose=args.force_prose) for m in ordered
        }
        write_barrel(sec, ordered, titles)
        build_section_svg(sec, ordered, titles)
        total += len(ordered)
        print(f"{sec}: {len(ordered)} modules")
    build_overview_svg(by_sec)
    ensure_root_md()
    ensure_intro_stub()
    ensure_abstract_stub()
    print(f"scaffolded {total} leaves")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
