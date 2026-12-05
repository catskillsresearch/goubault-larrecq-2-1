#!/usr/bin/env python3
"""Extract Lean from passs1.md into GoubaultLarrecq21/ with XXX_YYY → namespace XXX naming."""
from __future__ import annotations

import re
from collections import OrderedDict, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "GoubaultLarrecq21"
SRC = ROOT / "passs1.md"

HEADER = """\
/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""

IMPORTS = """\
import Mathlib.Order.CompleteLattice
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Basic
import Mathlib.Order.Filter.Basic

open scoped ENNReal BigOperators
"""


def camel_to_snake(name: str) -> str:
    out = []
    for i, c in enumerate(name):
        if c.isupper() and i > 0:
            out.append("_")
        out.append(c.lower())
    return "".join(out)


DECL_START = re.compile(
    r"^(?P<attrs>(?:@[^\n]+\n)*)"
    r"(?P<prefix>(?:noncomputable\s+|private\s+|protected\s+)*)"
    r"(?P<kind>structure|class|def|abbrev|theorem|lemma|instance|inductive)\s+"
    r"(?P<name>[^\s(:{\[]+)",
    re.M,
)


def strip_imports_and_outer_ns(src: str) -> str:
    lines = []
    for line in src.splitlines(True):
        if line.startswith("import ") or line.startswith("open scoped") or line.startswith("open "):
            continue
        if re.match(r"^namespace\s+ProbabilisticFS", line):
            continue
        if re.match(r"^end\s+ProbabilisticFS", line):
            continue
        lines.append(line)
    return "".join(lines)


def split_top_items(src: str):
    src = strip_imports_and_outer_ns(src)
    items = []
    lines = src.splitlines(True)
    i = 0
    while i < len(lines):
        line = lines[i]
        mns = re.match(r"^namespace\s+(\S+)\s*$", line)
        if mns:
            name = mns.group(1)
            buf = [line]
            depth = 1
            i += 1
            while i < len(lines) and depth > 0:
                buf.append(lines[i])
                if re.match(r"^namespace\s+", lines[i]):
                    depth += 1
                elif re.match(r"^end\s+", lines[i]):
                    depth -= 1
                i += 1
            items.append({"type": "namespace", "name": name, "text": "".join(buf)})
            continue

        # accumulate leading trivia / attrs
        if (
            line.startswith("/-")
            or line.startswith("--")
            or line.strip() == ""
            or line.startswith("/-!")
            or line.startswith("@")
        ):
            trivia = [line]
            j = i + 1
            while j < len(lines):
                lj = lines[j]
                if DECL_START.match(lj) or re.match(r"^namespace\s+", lj):
                    break
                if lj.startswith("noncomputable ") and DECL_START.match(lj):
                    break
                if (
                    lj.startswith("/-")
                    or lj.startswith("--")
                    or lj.strip() == ""
                    or lj.startswith("/-!")
                    or lj.startswith("@")
                ):
                    trivia.append(lj)
                    j += 1
                    continue
                break
            if j < len(lines) and (DECL_START.match(lines[j]) or lines[j].startswith("noncomputable")):
                body = list(trivia)
                k = j
                body.append(lines[k])
                k += 1
                while k < len(lines):
                    if re.match(r"^namespace\s+", lines[k]) or re.match(r"^end\s+", lines[k]):
                        break
                    if DECL_START.match(lines[k]):
                        break
                    body.append(lines[k])
                    k += 1
                text = "".join(body)
                md2 = DECL_START.search(text)
                items.append(
                    {
                        "type": "decl",
                        "kind": md2.group("kind") if md2 else "unknown",
                        "name": md2.group("name") if md2 else "unknown",
                        "text": text,
                    }
                )
                i = k
                continue
            items.append({"type": "trivia", "text": "".join(trivia)})
            i = j
            continue

        md = DECL_START.match(line)
        if md:
            body = [line]
            k = i + 1
            while k < len(lines):
                if re.match(r"^namespace\s+", lines[k]) or re.match(r"^end\s+", lines[k]):
                    break
                if DECL_START.match(lines[k]):
                    break
                body.append(lines[k])
                k += 1
            items.append(
                {
                    "type": "decl",
                    "kind": md.group("kind"),
                    "name": md.group("name"),
                    "text": "".join(body),
                }
            )
            i = k
            continue
        items.append({"type": "trivia", "text": line})
        i += 1
    return items


def quality(bi: int, it: dict) -> int:
    t = it["text"]
    s = len(t)
    if bi == 0:
        s -= 50000
    s -= t.count("sorry") * 50
    if re.search(r":=\s*sorry\s*$", t.rstrip()):
        s -= 5000
    return s


def rewrite_decl_name(text: str, old: str, new: str) -> str:
    return re.sub(
        rf"^((?:(?:noncomputable|private|protected)\s+|@[^\n]+\n)*)"
        rf"(structure|class|def|abbrev|theorem|lemma|instance|inductive)\s+{re.escape(old)}\b",
        rf"\1\2 {new}",
        text,
        count=1,
        flags=re.M,
    )


def strip_leading_blank(text: str) -> str:
    return text.lstrip("\n")


# Force associations (old_name -> (owner, yyy))
FORCE_ASSOC: dict[str, tuple[str, str]] = {
    "mem_profile_iff": ("profile", "mem_iff"),
    "not_mem_profile_iff": ("profile", "not_mem_iff"),
    "profile_subset_sep": ("profile", "subset_sep"),
    "profile_mono": ("profile", "mono"),
    "profile_exists_mem_of_dSup": ("profile", "exists_mem_of_dSup"),
    "profile_attains_dSup": ("profile", "attains_dSup"),
    "mem_profileRange_iff": ("profileRange", "mem_iff"),
    "a_lt_a1": ("TentParams", "a_lt_a1"),
    "a1_pos": ("TentParams", "a1_pos"),
    "K0_pos": ("TentParams", "K0_pos"),
    "a_lt_K0": ("TentParams", "a_lt_K0"),
    "K0_lt_K": ("TentParams", "K0_lt_K"),
    "K_pos": ("TentParams", "K_pos"),
    "choose_tent_params": ("TentParams", "choose"),
    "TentParams.a_lt_a1": ("TentParams", "a_lt_a1"),
    "TentParams.a1_pos": ("TentParams", "a1_pos"),
    "TentParams.K0_pos": ("TentParams", "K0_pos"),
    "TentParams.a_lt_K0": ("TentParams", "a_lt_K0"),
    "TentParams.K0_lt_K": ("TentParams", "K0_lt_K"),
    "TentParams.K_pos": ("TentParams", "K_pos"),
    "union_scott": ("ScottOpen", "union_carrier_scott"),
    "inter_scott": ("ScottOpen", "inter_carrier_scott"),
    "preimage_scott": ("ScottOpen", "preimage_carrier_scott"),
    "upper_preimage_scottOpen": ("ScottOpen", "upper_preimage"),
    "scottOpen_compl_finset_Iic": ("ScottOpen", "compl_finset_Iic"),
    "ContValuation.congr_carrier": ("ContValuation", "congr_carrier"),
    "smul_scott": ("ContValuation", "smul_scott"),
    "add_scott": ("ContValuation", "add_scott"),
    "finsetSum_exists": ("ContValuation", "finsetSum_exists"),
    "finsetSum_apply": ("ContValuation", "finsetSum_apply"),
    "B_subset_A": ("openB", "subset_A"),
    "A_sdiff_B_eq_C": ("openA", "sdiff_B_eq_C"),
    "A_antitone": ("openA", "antitone"),
    "A_subset_B_of_ssubset": ("openA", "subset_B_of_ssubset"),
    "preimage_insert_union_A": ("openA", "preimage_insert_union"),
    "preimage_inter_A_eq_B": ("openA", "preimage_inter_eq_B"),
    "one_sub_eta_pos": ("eta", "one_sub_pos"),
    "one_sub_eta_sq_pos": ("eta", "one_sub_sq_pos"),
    "dirac_is_valuation": ("dirac", "is_valuation"),
    "dirac_apply": ("dirac", "apply"),
    "fs_implies_continuous": ("IsFSDomain", "implies_continuous"),
    "fs_closed_under_retract": ("IsFSDomain", "closed_under_retract"),
    "fs_subdcpo_of_isLowerSet": ("IsFSDomain", "subdcpo_of_isLowerSet"),
    "isSimpleValuation_total_lt_top": ("IsSimpleValuation", "total_lt_top"),
    "simple_basis_interpolation": ("IsSimpleValuation", "basis_interpolation"),
    "simple_wayBelow_basis": ("IsSimpleValuation", "wayBelow_basis"),
    "subprob_isLowerSet": ("SubprobSet", "isLowerSet"),
    "subprob_closed_dSup": ("SubprobSet", "closed_dSup"),
    "component4_FPlus_bound": ("FPlus", "bound"),
    "component4_psi_bound": ("psiBuf", "bound"),
    "component4_self_taper_comp": ("psiBuf", "self_taper_comp"),
    "component4_cross_transport_comp": ("FPlus", "cross_transport_comp"),
    "component4_wTent_continuous": ("wTent", "continuous"),
    "component4_psi_continuous": ("psiBuf", "continuous"),
    "component4_FPlus_continuous": ("FPlus", "continuous"),
    "component4_psi_mono": ("psiBuf", "mono"),
    "component4_FPlus_mono": ("FPlus", "mono"),
    "component4_zero_le_a": ("TentParams", "zero_le_a_vanishes"),
    "wTent_eq_one_on_plateau": ("wTent", "eq_one_on_plateau"),
    "wTent_nonneg": ("wTent", "nonneg"),
    "wTent_le_one": ("wTent", "le_one"),
    "approxOp_mono_of_simple_wayBelow": ("approxOp", "mono_of_simple_wayBelow"),
    "approxOp_mono_atom_add": ("approxOp", "mono_atom_add"),
    "approxOpReal_mono_upward_ssubset": ("approxOpReal", "mono_upward_ssubset"),
    "profileRep_spec": ("profileRep", "spec"),
    "anchor_cell_dom": ("anchor", "cell_dom"),
    "anchor_upper_dom": ("anchor", "upper_dom"),
    "anchor_mem_scottOpen_imp_A_sub": ("anchor", "mem_scottOpen_imp_A_sub"),
    "anchor_not_mem_scottOpen_imp_C_disjoint": ("anchor", "not_mem_scottOpen_imp_C_disjoint"),
    "ofReal_clamp_le": ("clamp", "ofReal_le"),
    "continuous_clamp": ("clamp", "continuous"),
    "continuous_wPlusReal": ("wPlusReal", "continuous"),
    "continuous_wTentReal": ("wTentReal", "continuous"),
    "continuous_WPlusReal": ("WPlusReal", "continuous"),
    "continuous_psiReal": ("psiReal", "continuous"),
    "telescoping_inter": ("diffVal", "telescoping_inter"),
    "isFinitelySeparated_le_id": ("IsFinitelySeparated", "le_id"),
    "isFinitelySeparated_comp_self": ("IsFinitelySeparated", "comp_self"),
    "isFinitelySeparated_wayBelow": ("IsFinitelySeparated", "wayBelow"),
    "scottContinuous_comp": ("ScottContinuous", "comp"),
    "wayBelow_le": ("WayBelow", "le"),
    "wayBelow_interpolation": ("WayBelow", "interpolation"),
    "sq_family_nonempty": ("sqFamily", "nonempty"),
    "sq_family_fs": ("sqFamily", "fs"),
    "sq_family_dominated_pair": ("sqFamily", "dominated_pair"),
    "sq_family_directed": ("sqFamily", "directed"),
    "sq_family_isLUB": ("sqFamily", "isLUB"),
    "cellVal_univ": ("cellVal", "univ"),
    "cellVal_le_A": ("cellVal", "le_A"),
    "diffVal_strict": ("diffVal", "strict"),
    "diffVal_mono": ("diffVal", "mono"),
    "diffVal_modular": ("diffVal", "modular"),
    "diffVal_scott": ("diffVal", "scott"),
    "pushforward_scott": ("pushforward", "scott"),
    "eta_nonneg": ("eta", "nonneg"),
    "eta_pos_of_nonempty": ("eta", "pos_of_nonempty"),
}

# Nested defs that belong inside another file's namespace
NESTED_IN = {
    "empty": "ScottOpen",
    "univ": "ScottOpen",
    "union": "ScottOpen",
    "inter": "ScottOpen",
    "preimage": "ScottOpen",
    "ScottOpen.univ": "ScottOpen",
    "zero": "ContValuation",
    "smul": "ContValuation",
    "add": "ContValuation",
    "finsetSum": "ContValuation",
    "a1": "TentParams",
    "K": "TentParams",
    "TentParams.a1": "TentParams",
    "TentParams.K": "TentParams",
}

COMPONENT_THMS = {
    "component1_square_saturation": "Component1",
    "batch_reaching_list": "Component1",
    "directed_finset_cover_cofinal": "Component1",
    "component2_profile_anchor": "Component2",
    "cell_dom_aux": "Component2",
    "upper_dom_aux": "Component2",
    "upper_union_A_subset_of_anchors_mem": "Component2",
    "component3_anchor_dom": "Component3",
    "component3_telescoping": "Component3",
    "component3_pushforward_sum": "Component3",
    "finset_exists_minimal_subset": "Component3",
    "upper_erase_minimal_props": "Component3",
    "ennreal_eq_add_tsub_of_add_eq": "Component3",
    "component5_capacity_and_separation": "Component5",
    "component5_finite_separation": "Component5",
    "active_upperClosure_props": "Component5",
    "roundGrid_spec": "Component5",
    "component6_elementary_transport": "component6ElementaryTransport",
    "component6_scott_continuous": "Component6",
    "splitting_lemma_simple": ("splittingLemmaSimple", "splitting_lemma_simple"),
    "cell_self_taper_le": "Component6",
    "atom_add_updates": "Component6",
    "upward_move_updates_eq": "Component6",
    "upward_move_updates_ssubset": "Component6",
    "directed_subtype_atTop_neBot": "Component6",
    "eval_tendsto_of_dSup": "Component6",
    "component7_batch_reaching": "Component7",
    "single_fs_pushforward_reach": "Component7",
    "fin_batch_fs_pushforward_reach": "Component7",
    "finset_pos_min_and_max": "Component7",
    "V_isFS": "Main",
    "V_le_one_isFS": "Main",
    "V_one_isFS_of_pointed": "Main",
    "V_one_twoPoint_not_FS": "Main",
    "prob_retract_of_subprob": "Main",
}

AUX_THMS = {
    "directedOn_finset_ub",
    "mul_log_div_le_sub",
}

C8_ONLY = {
    "fs_closed_under_retract",
    "prob_retract_of_subprob",
    "V_one_isFS_of_pointed",
    "V_one_twoPoint_not_FS",
    "ProbValuation",
    "instDcpoProb",
    "instContinuousDcpoSubprob",
}


def match_owner(thm_name: str, owners: set[str]):
    if thm_name in FORCE_ASSOC:
        return FORCE_ASSOC[thm_name]
    if "." in thm_name:
        p, c = thm_name.split(".", 1)
        if p in owners:
            return p, c
    candidates = []
    for oname in owners:
        snake = camel_to_snake(oname)
        camel = oname[0].lower() + oname[1:] if oname and oname[0].isupper() else oname
        for v in {oname, snake, camel}:
            if thm_name.startswith(v + "_"):
                rest = thm_name[len(v) + 1 :]
                if rest:
                    candidates.append((len(v), oname, rest))
    if not candidates:
        return None
    candidates.sort(reverse=True)
    owner, yyy = candidates[0][1], candidates[0][2]
    # reject bogus matches
    if yyy.startswith("component"):
        return None
    return owner, yyy


def main() -> None:
    text = SRC.read_text()
    blocks = re.findall(r"```lean\n(.*?)```", text, re.S)
    assert len(blocks) == 8, len(blocks)

    block_items = [split_top_items(b) for b in blocks]

    by_name: dict[str, list] = defaultdict(list)
    ns_blocks: dict[str, list] = defaultdict(list)
    for bi, items in enumerate(block_items):
        for it in items:
            if it["type"] == "decl":
                by_name[it["name"]].append((bi, it))
            elif it["type"] == "namespace":
                ns_blocks[it["name"]].append((bi, it["text"]))

    chosen: OrderedDict[str, dict] = OrderedDict()
    for name, vers in by_name.items():
        if name in C8_ONLY:
            vers = sorted(vers, key=lambda x: (0 if x[0] == 0 else 1, -quality(x[0], x[1])))
        else:
            non0 = [v for v in vers if v[0] != 0]
            vers = non0 if non0 else vers
            vers = sorted(vers, key=lambda x: -quality(x[0], x[1]))
        chosen[name] = vers[0][1]

    chosen_ns = {
        name: sorted(vers, key=lambda x: -len(x[1]))[0][1] for name, vers in ns_blocks.items()
    }

    owners = {}
    for name, d in chosen.items():
        if d["kind"] not in ("structure", "class", "def", "abbrev", "inductive"):
            continue
        if name in NESTED_IN:
            continue
        if "." in name:
            continue
        owners[name] = d

    # file_stem -> list of emission pieces
    pieces: dict[str, list] = defaultdict(list)
    # each piece: ('owner_def', text) | ('ns_item', yyy_text) | ('raw', text)

    # Place owner definitions
    for oname, d in owners.items():
        pieces[oname].append(("owner_def", strip_leading_blank(d["text"])))

    # Expand existing namespace blocks into parent file as namespaced items
    # (avoid duplicating defs that are also top-level chosen)
    for nsname, nstext in chosen_ns.items():
        # strip outer namespace/end and emit inner content into namespace section
        inner = nstext
        inner = re.sub(rf"^namespace\s+{re.escape(nsname)}\s*\n", "", inner)
        inner = re.sub(rf"\nend\s+{re.escape(nsname)}\s*$", "\n", inner)
        # split inner decls and rewrite already-namespaced theorem names if dotted
        for sub in split_top_items(inner):
            if sub["type"] == "decl":
                nm = sub["name"]
                # TentParams.a1 inside namespace TentParams → a1
                if nm.startswith(nsname + "."):
                    yyy = nm.split(".", 1)[1]
                    t = rewrite_decl_name(sub["text"], nm, yyy)
                    pieces[nsname].append(("ns_item", strip_leading_blank(t)))
                else:
                    pieces[nsname].append(("ns_item", strip_leading_blank(sub["text"])))
            elif sub["type"] == "trivia":
                if sub["text"].strip():
                    pieces[nsname].append(("trivia", sub["text"]))

    # Nested defs not already in namespace block
    for name, parent in NESTED_IN.items():
        if name not in chosen:
            continue
        short = name.split(".")[-1]
        # skip if already present in pieces as ns_item with same def name
        already = any(
            p[0] == "ns_item" and re.search(rf"\b(?:def|abbrev)\s+{re.escape(short)}\b", p[1])
            for p in pieces[parent]
        )
        if already:
            continue
        t = chosen[name]["text"]
        if name.startswith(parent + "."):
            t = rewrite_decl_name(t, name, short)
        pieces[parent].append(("ns_item", strip_leading_blank(t)))

    # Associate theorems / lemmas / instances
    for name, d in chosen.items():
        if d["kind"] in ("structure", "class", "def", "abbrev", "inductive"):
            continue

        if d["kind"] == "instance":
            if "ContValuation" in name or (
                "ContValuation" in d["text"][:240] and "Subprob" not in name and "Prob" not in name
            ):
                pieces["ContValuation"].append(("raw", strip_leading_blank(d["text"])))
            elif "Subprob" in name:
                pieces["SubprobValuation"].append(("raw", strip_leading_blank(d["text"])))
            elif "Prob" in name:
                pieces["ProbValuation"].append(("raw", strip_leading_blank(d["text"])))
            else:
                pieces["Aux"].append(("raw", strip_leading_blank(d["text"])))
            continue

        if d["kind"] not in ("theorem", "lemma"):
            pieces["Aux"].append(("raw", strip_leading_blank(d["text"])))
            continue

        # skip if this theorem text already appears inside a namespace block we ingested
        # (TentParams theorems)
        skip = False
        for nsname, nstext in chosen_ns.items():
            if re.search(rf"\b(?:theorem|lemma)\s+{re.escape(name)}\b", nstext) or (
                "." in name
                and name.startswith(nsname + ".")
                and re.search(
                    rf"\b(?:theorem|lemma)\s+{re.escape(name.split('.', 1)[1])}\b", nstext
                )
            ):
                skip = True
                break
        if skip:
            continue

        m = match_owner(name, set(owners))
        if m and m[0] in owners:
            owner, yyy = m
            t = rewrite_decl_name(d["text"], name, yyy)
            pieces[owner].append(("ns_item", strip_leading_blank(t)))
            continue

        if name in COMPONENT_THMS:
            pieces[COMPONENT_THMS[name]].append(("raw", strip_leading_blank(d["text"])))
            continue

        if name in AUX_THMS:
            pieces["Aux"].append(("raw", strip_leading_blank(d["text"])))
            continue

        pieces["Aux"].append(("raw", strip_leading_blank(d["text"])))

    # Emit files
    if OUT.exists():
        for p in OUT.glob("*.lean"):
            p.unlink()
    OUT.mkdir(exist_ok=True)

    # Dependency-friendly import order for barrel
    priority = [
        "Dcpo",
        "ScottOpen",
        "ScottContinuous",
        "WayBelow",
        "ContinuousDcpo",
        "IsFinitelySeparated",
        "IsFSDomain",
        "ContValuation",
        "SubprobSet",
        "SubprobValuation",
        "ProbValuation",
        "IsSimpleValuation",
        "dirac",
        "pushforward",
        "diffVal",
        "profile",
        "profileRange",
        "preimageUpperScottOpen",
        "openA",
        "openB",
        "cellC",
        "profileRep",
        "anchor",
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
        "kappa",
        "rawTerm",
        "rawCoeff",
        "anchorCoeff",
        "coeffMax",
        "approxOp",
        "anchorBound",
        "activeProfiles",
        "gridMesh",
        "gridVal",
        "approxOpReal",
        "cellPushReal",
        "indReal",
        "sqFamily",
        "Aux",
        "Component1",
        "Component2",
        "Component3",
        "Component4",  # may be empty / unused
        "Component5",
        "Component6",
        "Component7",
        "Main",
    ]

    written = []
    for stem, plist in pieces.items():
        if not plist:
            continue
        # dedupe identical texts
        seen = set()
        uniq = []
        for p in plist:
            key = p[-1] if isinstance(p[-1], str) else str(p)
            if key in seen:
                continue
            seen.add(key)
            uniq.append(p)

        body_parts = []
        ns_parts = []
        for p in uniq:
            if p[0] == "owner_def":
                body_parts.append(p[1].rstrip() + "\n")
            elif p[0] == "raw":
                body_parts.append(p[1].rstrip() + "\n")
            elif p[0] == "ns_item":
                ns_parts.append(p[1].rstrip() + "\n")
            elif p[0] == "trivia":
                ns_parts.append(p[1].rstrip() + "\n")

        # For files that are only namespace collections without owner def (shouldn't happen)
        chunks = [HEADER, IMPORTS, "\nnamespace GoubaultLarrecq21\n\n"]
        for b in body_parts:
            chunks.append(b)
            chunks.append("\n")
        if ns_parts:
            chunks.append(f"namespace {stem}\n\n")
            for b in ns_parts:
                # indent? Lean namespaces don't need indent
                chunks.append(b)
                chunks.append("\n")
            chunks.append(f"end {stem}\n\n")
        chunks.append("end GoubaultLarrecq21\n")
        path = OUT / f"{stem}.lean"
        path.write_text("".join(chunks))
        written.append(stem)

    # ordered barrel
    def sort_key(s: str):
        try:
            return (0, priority.index(s))
        except ValueError:
            return (1, s)

    written_sorted = sorted(written, key=sort_key)
    barrel = [HEADER]
    for s in written_sorted:
        barrel.append(f"import GoubaultLarrecq21.{s}\n")
    (ROOT / "GoubaultLarrecq21.lean").write_text("".join(barrel))

    # update lakefile
    lakefile = ROOT / "lakefile.toml"
    lakefile.write_text(
        """name = "GoubaultLarrecq"
defaultTargets = ["GoubaultLarrecq21"]

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false

# Same Mathlib pin as ananova-cont-2026 (Lean v4.36.0-rc1).
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "d88814353fcbcc0461c55b2a4585d3f44d903df1"

[[lean_lib]]
name = "GoubaultLarrecq21"
globs = ["GoubaultLarrecq21", "GoubaultLarrecq21.+"]
"""
    )

    # remove old stub if present
    old = ROOT / "GoubaultLarrecq.lean"
    if old.exists():
        old.unlink()

    print(f"Wrote {len(written)} files to {OUT}")
    for s in written_sorted:
        print(f"  {s}.lean")
    print("Barrel: GoubaultLarrecq21.lean")


if __name__ == "__main__":
    main()
