# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Five-act writeup map for GoubaultLarrecq21 (plus Preliminaries).

Narrative spine (not the old C1–C8 checklist):
  1. FS closing lemma (square saturation)
  2. Geometry of a separator (profiles / cells)
  3. Weights (tent and buffers)
  4. The operator Q (capacity, transport, Scott continuity)
  5. Reaching and readout (batch reaching + Main theorems)

Cite Xi–Shen–Zhao / Chen–Kou–Lyu as prior where claims overlap; describe our
route when it differs; mark material absent from a cited preprint comparatively
(not as absolute novelty). Structured provenance: formalization.yaml (adapts).
"""

from __future__ import annotations

SECTION_IDS = [
    "Preliminaries",
    "Act1",
    "Act2",
    "Act3",
    "Act4",
    "Act5",
]

SECTION_TITLES = {
    "Preliminaries": "Preliminaries (dcpos, valuations, FS-domains)",
    "Act1": "Act 1: FS closing lemma (square saturation)",
    "Act2": "Act 2: Geometry of a separator (profiles and cells)",
    "Act3": "Act 3: Weights (two-sided tent and buffers)",
    "Act4": "Act 4: The operator $Q$",
    "Act5": "Act 5: Reaching and readout",
}

SECTION_BLURBS = {
    "Preliminaries": (
        "Domain-theoretic and valuation infrastructure: dcpos, Scott continuity, "
        "way-below, continuous dcpos, FS-domains, Scott opens, continuous / "
        "subprobability / probability valuations, Diracs, simple valuations "
        "(Jones), pushforwards and dissections. Not a plot point of the five-act "
        "blueprint; supports Acts 1–2."
    ),
    "Act1": (
        "Finite-batch square saturation: a nonempty family of finitely separated "
        "Scott-continuous maps that meets every finite way-below batch yields a "
        "directed FS approximate identity via squares. Adapts Xi–Shen–Zhao "
        "Lemma 2.3 (related to Chen–Kou–Lyu Lem. 4.4); we use the finite-batch "
        "form stated in Lean."
    ),
    "Act2": (
        "From a finitely separated map, build profiles $k$, opens "
        "$A_S,B_S,C_S$, anchors $h_S$, and finite-mass cell valuations $\\mu_S$ "
        "with telescoping. No least element is required. Closest informal prior "
        "for the pointed mass-$\\le 1$ setting is Xi–Shen–Zhao; the unpointed "
        "packaging is used throughout our development."
    ),
    "Act3": (
        "Pure real analysis for the extended functor $\\mathbf{V}$: parameters "
        "$(a,b,K_0,K)$, rising ramp $w_+$, two-sided tent $w$, buffers $F_+$ and "
        "$\\psi$. Setting $K_0=1$ kills $\\psi$ on $[0,1]$ and recovers the "
        "one-sided weight of Xi–Shen–Zhao. The descending limb and $\\psi$ are "
        "absent from that preprint (comparison only)."
    ),
    "Act4": (
        "Assemble the approximating operator $Q$; prove capacity and finite "
        "separation; prove Scott continuity via elementary transport and buffer "
        "compensation. Strategy overlaps Xi–Shen–Zhao for mass $\\le 1$; "
        "infinite-mass cutoffs and $\\psi$-compensation are part of the extended "
        "construction."
    ),
    "Act5": (
        "Finite-batch reaching, then readout: $\\mathbf{V}(D)$ and "
        "$\\mathbf{V}_{\\le 1}(D)$ are FS for (un)pointed FS-domains; pointed "
        "$\\mathbf{V}_1$ by Scott retraction (Xi–Shen–Zhao); unpointed "
        "$\\mathbf{V}_1$ fails on the two-point antichain. Chen–Kou–Lyu's "
        "$\\omega\\mathbf{FVA}$ result is a related but different Jung–Tix form "
        "(CCC subclass closed under the monads), not the same theorem."
    ),
}

MODULE_SECTION = {
    "ROOT": "Preliminaries",
    "Dcpo": "Preliminaries",
    "DirectedHelpers": "Preliminaries",
    "ScottContinuous": "Preliminaries",
    "WayBelow": "Preliminaries",
    "ContinuousDcpo": "Preliminaries",
    "IsFinitelySeparated": "Preliminaries",
    "IsFSDomain": "Preliminaries",
    "ScottOpen": "Preliminaries",
    "ContValuation": "Preliminaries",
    "openDiff": "Preliminaries",
    "Dissection": "Preliminaries",
    "SubprobSet": "Preliminaries",
    "SubprobValuation": "Preliminaries",
    "ProbValuation": "Preliminaries",
    "dirac": "Preliminaries",
    "IsSimpleValuation": "Preliminaries",
    "pushforward": "Preliminaries",
    "Misc": "Preliminaries",
    "sqFamily": "Act1",
    "Component1": "Act1",
    "profile": "Act2",
    "profileRange": "Act2",
    "preimageUpperScottOpen": "Act2",
    "openA": "Act2",
    "openB": "Act2",
    "cellC": "Act2",
    "profileRep": "Act2",
    "anchor": "Act2",
    "ProfileData": "Act2",
    "Component2": "Act2",
    "diffVal": "Act2",
    "cellVal": "Act2",
    "ennrealEqAddTsubOfAddEq": "Act2",
    "finsetExistsMinimalSubset": "Act2",
    "upperEraseMinimalProps": "Act2",
    "upperPreimageScottOpen": "Act2",
    "telescopingInter": "Act2",
    "component3Telescoping": "Act2",
    "component3PushforwardSum": "Act2",
    "Component3": "Act2",
    "TentParams": "Act3",
    "clamp": "Act3",
    "wPlusReal": "Act3",
    "wTentReal": "Act3",
    "WPlusReal": "Act3",
    "FPlusReal": "Act3",
    "psiReal": "Act3",
    "wPlus": "Act3",
    "wTent": "Act3",
    "FPlus": "Act3",
    "psiBuf": "Act3",
    "eta": "Act3",
    "kappa": "Act4",
    "rawTerm": "Act4",
    "rawCoeff": "Act4",
    "anchorCoeff": "Act4",
    "coeffMax": "Act4",
    "approxOp": "Act4",
    "anchorBound": "Act4",
    "activeProfiles": "Act4",
    "gridMesh": "Act4",
    "gridVal": "Act4",
    "Component5": "Act4",
    "indReal": "Act4",
    "cellPushReal": "Act4",
    "cellSelfTaperLe": "Act4",
    "atomAddUpdates": "Act4",
    "upwardMoveUpdates": "Act4",
    "approxOpReal": "Act4",
    "splittingLemmaSimple": "Act4",
    "component6ElementaryTransport": "Act4",
    "Component6": "Act4",
    "Component7": "Act5",
    "Main": "Act5",
}

MODULE_TITLES = {
    "ROOT": "Library barrel",
    "Dcpo": "Directed-complete partial orders",
    "DirectedHelpers": "Directed-set finitary lemmas",
    "ScottContinuous": "Scott continuity",
    "WayBelow": "Way-below relation",
    "ContinuousDcpo": "Continuous dcpos",
    "IsFinitelySeparated": "Finitely separated maps",
    "IsFSDomain": "FS-domains",
    "ScottOpen": "Scott-open sets",
    "ContValuation": "Continuous valuations",
    "openDiff": "Crescent open differences",
    "Dissection": "Jones dissections",
    "SubprobSet": "Subprobability subset",
    "SubprobValuation": "Subprobability valuations",
    "ProbValuation": "Probability valuations",
    "dirac": "Dirac valuations",
    "IsSimpleValuation": "Simple valuations",
    "pushforward": "Pushforward of valuations",
    "Misc": "Elementary real helpers",
    "sqFamily": "Square family of maps",
    "Component1": "Finite-batch square saturation",
    "profile": "Profile map $k$",
    "profileRange": "Realized profile poset $R$",
    "preimageUpperScottOpen": "Upper-profile preimages",
    "openA": "Upper profile opens $A_S$",
    "openB": "Strict upper opens $B_S$",
    "cellC": "Profile cells $C_S$",
    "profileRep": "Profile representatives",
    "anchor": "Anchors $h_S$",
    "ProfileData": "Profile–anchor package",
    "Component2": "Profile–anchor decomposition",
    "diffVal": "Open-difference masses",
    "cellVal": "Cell valuations $\\mu_S$",
    "ennrealEqAddTsubOfAddEq": "ENNReal modularity rearrange",
    "finsetExistsMinimalSubset": "Minimal finset elements",
    "upperEraseMinimalProps": "Erasing minimal upper profiles",
    "upperPreimageScottOpen": "Upper-set profile preimages",
    "telescopingInter": "Upper-set telescoping",
    "component3Telescoping": "Cell-mass telescoping",
    "component3PushforwardSum": "Pushforward cell splitting",
    "Component3": "Cell valuations and telescoping",
    "TentParams": "Logarithmic tent parameters",
    "clamp": "Finite-level clamping",
    "wPlusReal": "Rising log ramp $w_+$",
    "wTentReal": "Two-sided log tent $w$",
    "WPlusReal": "Antiderivative of $w_+$",
    "FPlusReal": "Cross-profile buffer $F_+$",
    "psiReal": "Self-taper buffer $\\psi$",
    "wPlus": "Lifted ramp $w_+$",
    "wTent": "Lifted tent $w$",
    "FPlus": "Lifted buffer $F_+$",
    "psiBuf": "Lifted buffer $\\psi$",
    "eta": "Damping parameter $\\eta$",
    "kappa": "Buffer coefficients $\\kappa_S$",
    "rawTerm": "Raw cell pushforward terms",
    "rawCoeff": "Raw anchor coefficients",
    "anchorCoeff": "Total anchor coefficients",
    "coeffMax": "Uniform coefficient bound",
    "approxOp": "Approximating operator $Q$",
    "anchorBound": "Anchor capacity bound $\\tau$",
    "activeProfiles": "Active profile sets",
    "gridMesh": "Finite-separation grid mesh",
    "gridVal": "Rounded grid valuations",
    "Component5": "Capacity and finite separation",
    "indReal": "Real-valued open indicators",
    "cellPushReal": "Real cell pushforward mass",
    "cellSelfTaperLe": "Self-taper cell compensation",
    "atomAddUpdates": "Atom-addition updates",
    "upwardMoveUpdates": "Upward-move updates",
    "approxOpReal": "Real-valued form of $Q$",
    "splittingLemmaSimple": "Splitting lemma for simples",
    "component6ElementaryTransport": "Elementary transport chains",
    "Component6": "Scott continuity of $Q$",
    "Component7": "Finite-batch reaching",
    "Main": "Main FS theorems for $\\mathbf{V}$",
}

ALIGNMENT: dict[str, str] = {
    "Main": (
        "Xi–Shen–Zhao (arXiv:2610.25051, Thm 1.1) prove the pointed cases of "
        "$\\mathbf{V}_{\\le 1}$ and $\\mathbf{V}_1$ informally; whether theirs "
        "is the first informal proof is unknown. This module recovers those "
        "pointed cases as the $K_0=1$ / Scott-retraction specializations of "
        "extended $Q$ (adapting their square-saturation argument) and includes "
        "extended $\\mathbf{V}$ and unpointed readout relative to that preprint. "
        "Whether a prior formalization of this combined material exists is "
        "unknown. Chen–Kou–Lyu (arXiv:2608.03073) solve a related Jung–Tix form "
        "($\\omega\\mathbf{FVA}$), not the same theorem."
    ),
    "Component1": (
        "Finite-batch square saturation adapts Xi–Shen–Zhao Lemma 2.3 "
        "(related to Chen–Kou–Lyu Lemma 4.4)."
    ),
    "TentParams": (
        "Upper cutoffs $K_0,K$ appear in the extended-$\\mathbf{V}$ construction "
        "relative to Xi–Shen–Zhao (mass $\\le 1$); comparison only."
    ),
    "wTentReal": (
        "Descending log limb on $[K_0,K]$ is absent from Xi–Shen–Zhao "
        "(mass $\\le 1$); comparison only."
    ),
    "psiReal": (
        "Self-taper $\\psi$ is absent from the mass-$\\le 1$ Xi–Shen–Zhao "
        "development; comparison only."
    ),
}

PAPER_BOXES: dict[str, list[dict[str, str]]] = {
    "Main": [
        {
            "source": "Goubault-Larrecq, A few open problems in the theory of continuous valuations",
            "ref": "Problem 2.1",
            "text": (
                "Does $\\mathbf{V}$ define an endofunctor on $\\mathbf{FS}$? "
                "What about $\\mathbf{V}_{\\leq 1}$, $\\mathbf{V}_1$?"
            ),
        },
        {
            "source": "Xi–Shen–Zhao, Probabilistic Powerdomains of Pointed FS-Domains are FS-Domains (arXiv:2610.25051v1)",
            "ref": "Theorem 1.1",
            "text": (
                "If $D$ is a pointed FS-domain, then both "
                "$\\mathbf{V}_{\\le 1}(D)$ and $\\mathbf{V}_1(D)$ are FS-domains."
            ),
        },
    ],
    "Component1": [
        {
            "source": "Xi–Shen–Zhao (arXiv:2610.25051v1)",
            "ref": "Lemma 2.3 (Finite-batch square saturation)",
            "text": (
                "Let $X$ be a continuous dcpo, and let $\\mathcal{H}$ be "
                "a nonempty family of finitely separated Scott-continuous maps "
                "$h:X\\to X$. Suppose that for every finite list "
                "$u_1\\ll x_1,\\dots,u_L\\ll x_L$ in $X$ there exists "
                "$h\\in\\mathcal{H}$ with $u_j\\le h(x_j)$ for all $j$. "
                "Then $\\{h^2:h\\in\\mathcal{H}\\}$ is a directed FS approximate "
                "identity on $X$."
            ),
        }
    ],
}
