# Act 3: Weights (two-sided tent and buffers)

Pure real analysis for the extended functor $\mathbf{V}$: parameters $(a,b,K_0,K)$, rising ramp $w_+$, two-sided tent $w$, buffers $F_+$ and $\psi$. Setting $K_0=1$ kills $\psi$ on $[0,1]$ and recovers the one-sided weight of Xi–Shen–Zhao. The descending limb and $\psi$ are absent from that preprint (comparison only).

@import "Act3.svg" {code_block=false, caption="Module dependencies within Act 3: Weights (two-sided tent and buffers): arrows point from a prerequisite module to the module that imports it; edges implied by longer paths may still appear."}

Subsections follow Lean import order within this chapter.

- [Logarithmic tent parameters](Act3/TentParams.md)
- [Rising log ramp $w_+$](Act3/wPlusReal.md)
- [Antiderivative of $w_+$](Act3/WPlusReal.md)
- [Two-sided log tent $w$](Act3/wTentReal.md)
- [Cross-profile buffer $F_+$](Act3/FPlusReal.md)
- [Finite-level clamping](Act3/clamp.md)
- [Lifted tent $w$](Act3/wTent.md)
- [Lifted buffer $F_+$](Act3/FPlus.md)
- [Damping parameter $\eta$](Act3/eta.md)
- [Self-taper buffer $\psi$](Act3/psiReal.md)
- [Lifted buffer $\psi$](Act3/psiBuf.md)
- [Lifted ramp $w_+$](Act3/wPlus.md)
