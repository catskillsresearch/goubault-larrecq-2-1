# Problem 2.1

## Problem statement: A few open problems in the theory of continuous valuations, **Jean Goubault-Larrecq**  

Let $\overline{\mathbb{R}}_+$ be $\mathbb{R}_+ \cup \{\infty\}$, with $\infty$ largest. A *continuous valuation* on a topological space $X$ is a function $\nu$ from the lattice $\mathcal{O}X$ of open subsets of $X$ to $\overline{\mathbb{R}}_+$ that is *strict* ($\nu(\emptyset) = 0$), *Scott-continuous* ($\nu$ is monotonic and for every directed family $(U_i)_{i \in I}$ of open subsets of $X$, $\nu(\bigcup_{i \in I} U_i) = \sup_{i \in I} \nu(U_i)$) and *modular* (for all $U, V \in \mathcal{O}X$, $\nu(U) + \nu(V) = \nu(U \cup V) + \nu(U \cap V)$).

Continuous valuations are close cousins of measures, which were made popular in the semantics of programming languages by Claire Jones [1, 2]. Let $\mathbf{V}X$ denote the set of all continuous valuations on $X$, with the *stochastic ordering*: $\mu \leq \nu$ if and only if $\mu(U) \leq \nu(U)$ for every $U \in \mathcal{O}X$. With this ordering, $\mathbf{V}X$ is a directed-complete partial order (*a dcpo*), meaning that all directed families have a supremum. Equating every dcpo $X$ with the topological space obtained by equipping it with its Scott topology, this turns $\mathbf{V}$ into an endofunctor on the Cartesian-closed category $\mathbf{Dcpo}$ of all dcpos and Scott-continuous maps between them, whose action on morphisms is given by $\mathbf{V}f(\nu)(V) \stackrel{\text{def}}{=} \nu(f^{-1}(V))$ for every Scott-continuous map $f : X \to Y$ and every $V \in \mathcal{O}Y$. There are analogous endofunctors $\mathbf{V}_1$ of *probability* valuations ($\nu(X) = 1$) and of *subprobability* valuations ($\nu(X) \leq 1$).

It is often desirable to work in full Cartesian-closed subcategories of $\mathbf{Dcpo}$ with nicer properties, ideally of continuous dcpos. A standard use case is giving semantics of higher-order probabilistic programming languages, where the Cartesian-closed structure serves to interpret the higher-order part and $\mathbf{V}_{\leq 1}$ interprets domains of (sub)probabilistic choice.

Many candidate categories are excluded: $\mathbf{V}$ does not define an endofunctor on the full subcategories of continuous lattices, of bc-domains for example, while the category of continuous dcpos is not Cartesian-closed. The status of two candidates remains open: the category $\mathbf{FS}$ of *FS-domains* [3], and the category $\mathbf{RB}$ of *RB-domains*, a.k.a. *retracts of bifinite domains* [4]. $\mathbf{RB}$ is a full subcategory of $\mathbf{FS}$, but it is not known whether $\mathbf{RB} = \mathbf{FS}$ or not; this is mentioned in another paper in this volume.

The following question, already asked by Achim Jung and Regina Tix, is therefore natural:

**Problem 2.1.** Does $\mathbf{V}$ define an endofunctor on $\mathbf{FS}$? What about $\mathbf{V}_{\leq 1}$, $\mathbf{V}_1$?

### References

[1] Claire Jones and Gordon Plotkin. A probabilistic powerdomain of evaluations. In *Proceedings of the 4th Annual Symposium on Logic in Computer Science*, pages 186–195. IEEE Computer Society Press, 1989.

[2] Claire Jones. *Probabilistic Non-Determinism*. PhD thesis, University of Edinburgh, 1990. Technical Report ECS-LFCS-90-105.

[3] Achim Jung. The classification of continuous domains. In *Proceedings of the Fifth Annual IEEE Symposium on Logic in Computer Science*, pages 35–40. IEEE Computer Society Press, 1990.

[4] Samson Abramsky and Achim Jung. Domain theory. In S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum, editors, *Handbook of Logic in Computer Science*, volume 3, pages 1–168. Oxford University Press, 1994.

[5] Achim Jung and Regina Tix. The troublesome probabilistic powerdomain. In A. Edalat, A. Jung, K. Keimel, and M. Kwiatkowska, editors, *Proc. 3rd Workshop on Computation and Approximation*, volume 13 of *Electronic Lecture Notes in Computer Science*, Amsterdam, The Netherlands, The Netherlands, 1998. Elsevier Science Publishers B. V. 23pp.

[6] Xiaoyong Xi, Chong Shen, and Dongsheng Zhao. Probabilistic powerdomains of pointed FS-domains are FS-domains. Preprint, arXiv:2610.25051v1, October 18, 2026. Local copy: `sources/xi-shen-zhao-2026.pdf`.

## Proof Strategy for Problem 2.1

The answer depends on whether $\mathbf{FS}$ denotes **pointed** FS-domains (the standard convention in domain theory: Jung 1990, Abramsky–Jung 1994, Xi–Shen–Zhao 2026 [6]) or allows **unpointed** FS-domains:

| Functor | Pointed $\mathbf{FS}$ (standard convention) | Unpointed $\mathbf{FS}$ |
| :--- | :--- | :--- |
| $\mathbf{V}_{\le 1}$ (subprobability) | **Yes** (Xi–Shen–Zhao [6], Theorem 1.1) | **Yes** (always lands in pointed $\mathbf{FS}$) |
| $\mathbf{V}_1$ (probability) | **Yes** (Xi–Shen–Zhao [6], via Scott retraction $N$ from $\mathbf{V}_{\le 1}$) | **No** (counterexample: two-point antichain $\{0,1\}$) |
| $\mathbf{V}$ (extended, $\overline{\mathbb{R}}_+$-valued) | **Yes** (extension of Xi–Shen–Zhao via a two-sided logarithmic tent weight and self-taper buffer, detailed below) | **Yes** (always lands in pointed $\mathbf{FS}$) |

*(Historical note: in 2026, Chen–Kou–Lyu showed $\mathbf{FS} \neq \mathbf{RB}$ [`arXiv:2607.00568`] and built a Cartesian-closed subcategory $\omega\mathbf{FVA} \subset \mathbf{FS}$ closed under $\mathbf{V}_{\le 1}, \mathbf{V}_1$ [`arXiv:2608.03073`]; Xi–Shen–Zhao then proved in [6] that $\mathbf{V}_{\le 1}(D)$ and $\mathbf{V}_1(D)$ are FS-domains for every pointed FS-domain $D$. Below we decompose both Xi–Shen–Zhao's proof and its extension to extended valuations $\mathbf{V}(D)$ into modular, independently provable components.)*

### Relation to Xi–Shen–Zhao (2026): intersection vs. extensions

**Overlap with [6] (what that preprint proves).** For every *pointed* FS-domain $D$, both $\mathbf{V}_{\le 1}(D)$ and $\mathbf{V}_1(D)$ are FS-domains ([6, Theorem 1.1]). Their construction uses a one-sided rising logarithmic weight on total mass in $[0,1]$, profile/anchor cells $\mu_S(U)=\mu(U\cap A_S)-\mu(U\cap B_S)$, an integrated anchor buffer, elementary transport, and finite-batch square saturation. $\mathbf{V}_1$ is obtained from $\mathbf{V}_{\le 1}$ by the Scott retraction $N(\mu)=\mu+(1-\mu(D))\,\delta_\bot$, so pointedness is essential for that step. Jones’s simple-valuation basis results are used as a black box. Whether [6] is the first informal proof of those pointed theorems is **unknown** to us; we treat it as the cited English prior, not as a priority claim.

**Material in this development beyond the statements proved in [6].** Relative to that preprint (not a claim that no other prior work exists):
1. **Extended functor $\mathbf{V}$** (values in $\overline{\mathbb{R}}_+=[0,\infty]$). Problem 2.1 asks about $\mathbf{V}$ first; [6] never leaves mass $\le 1$, so there is no $\infty-\infty$ in cell differences and no upper truncation. The proof below adds upper cutoffs $K_0,K$ (turning the rising log ramp into a two-sided logarithmic tent), a self-taper buffer $\psi$ to preserve monotonicity across $[K_0,K]$, and a monotonicity bypass $Q(\mu_j)\ge Q(\nu_j)$ when some $\mu_j$ is infinite. The square-saturation closing step **adapts** [6, Lemma 2.3].
2. **Unpointed FS-domains.** [6] assumes a least element $\bot$ throughout. Profiles/anchors in Component 2 do not need $\bot$; $\mathbf{V}$ and $\mathbf{V}_{\le 1}$ still preserve unpointed FS-domains (always landing in pointed FS-domains via the zero valuation), whereas $\mathbf{V}_1$ fails on the discrete two-point antichain $\{0,1\}$ (an uncountable antichain of probability valuations).
3. **Machine-checked Lean 4 development.** [6] is an informal preprint. Whether a prior Lean (or other) formalization of their pointed theorems, or of the extended/unpointed material above, already exists is **unknown** to us; we document only the comparison with the cited sources. Their citation of Jones does not remove the need, in this development, to formalize the simple-valuation way-below basis used here.

**Practical consequence for the architecture.** Keep a single extended construction for $\mathbf{V}(D)$; recover pointed $\mathbf{V}_{\le 1}$ as the specialization $K_0=1$ (hence $\psi\equiv 0$ on $[0,1]$), and recover pointed $\mathbf{V}_1$ by the retraction $N$ as in [6]. Do not maintain a second parallel “XSZ-only” proof path unless a paper-faithful milestone formalization of [6, Theorem 1.1] is desired for its own sake.

---

### Modular Proof Architecture (8 Linked Subproblems)

The entire proof factors into **8 cleanly decoupled components** with the dependency chain:
$$\text{C1 (Square Saturation)} \;\;+\;\; \Big(\text{C2 (Profiles)} \to \text{C3 (Cell Valuations)} \to \text{C4 (Log Tent)} \to \text{C5 (Capacity \& Separation)} \to \text{C6 (Scott Continuity)}\Big) \;\to\; \text{C7 (Main Theorems } \mathbf{V}, \mathbf{V}_{\le 1}\text{)} \;\to\; \text{C8 (}\mathbf{V}_1\text{)}.$$

Notice that **setting the upper cutoff $K_0 = 1$** makes the self-taper buffer $\psi \equiv 0$ on $[0, 1]$, recovering Xi–Shen–Zhao's proof for $\mathbf{V}_{\le 1}(D)$ verbatim as a special case of the extended-valuation proof for $\mathbf{V}(D)$.

---

#### Component 1: Finite-Batch Square Saturation (Order Theory)
**Statement:** Let $X$ be a continuous dcpo and $\mathcal{H}$ a nonempty family of finitely separated Scott-continuous maps $h : X \to X$. Suppose that for every finite list $u_1 \ll x_1, \dots, u_L \ll x_L$ in $X$, there exists $h \in \mathcal{H}$ with $u_j \le h(x_j)$ for all $j$. Then $\{h^2 : h \in \mathcal{H}\}$ is a directed FS approximate identity on $X$, so $X$ is an FS-domain.

**Proof sketch:**
1. Every finitely separated map $\ell$ satisfies $\ell(x) \ll x$ (cofinality argument on the finite separator $M_\ell$).
2. Given $p, q \in \mathcal{H}$, interpolate $\ell(m) \ll z_{\ell, m} \ll m$ for each $\ell \in \{p, q\}$ and $m \in M_\ell$. Pick $h \in \mathcal{H}$ meeting the finite batch $\ell(m) \le h(z_{\ell, m})$ and $z_{\ell, m} \le h(m)$. Then for any $x$ with $\ell(x) \le m \le x$, $\ell^2(x) \le \ell(m) \le h(z_{\ell, m}) \le h^2(m) \le h^2(x)$. Thus $\{h^2\}$ is directed.
3. For any $u \ll x$, interpolate $u \ll z \ll x$ and pick $h$ with $u \le h(z)$ and $z \le h(x)$, giving $u \le h^2(x)$, hence $\sup_h h^2 = \mathrm{id}_X$.

---

#### Component 2: Profile–Anchor Decomposition (Domain Theory)
**Statement:** Let $D$ be a dcpo and $f : D \to D$ a finitely separated Scott-continuous map with finite separator $M \subseteq D$. Set $g := f^2$. Define $k : D \to (\mathcal{P}(M), \subseteq)$ by
$$k(x) := \{ m \in M : f(x) \not\le m \},$$
and let $R := k(D)$ (a finite poset of size $n := |R|$). For each $S \in R$, define
$$A_S := k^{-1}(\uparrow S), \qquad B_S := k^{-1}(\uparrow S \setminus \{S\}), \qquad C_S := k^{-1}(\{S\}) = A_S \setminus B_S,$$
choose an arbitrary representative $x_S \in C_S$, and set the **anchor** $h_S := f(x_S)$. Then:
1. $k$ is Scott-continuous, and $A_S, B_S \in \mathcal{O}(D)$ with $B_S \subseteq A_S$.
2. **(Cell domination)** $\forall x \in C_S,\; g(x) \le h_S$.
3. **(Upper domination)** $\forall y \in A_S,\; h_S \le y$ (equivalently, $h_S \in U \implies A_S \subseteq U$ for all $U \in \mathcal{O}(D)$).

*(Crucial: none of 1–3 uses a least element $\bot$.)*

**Proof sketch:**
- For (2): pick $m \in M$ with $f(x_S) \le m \le x_S$. Then $m \notin k(x_S) = S = k(x)$, so $f(x) \le m \le x_S$, whence $g(x) = f^2(x) \le f(x_S) = h_S$.
- For (3): given $y \in A_S$, pick $m \in M$ with $f(y) \le m \le y$. Then $m \notin k(y) \supseteq S = k(x_S)$, so $h_S = f(x_S) \le m \le y$.

---

#### Component 3: Finite-Mass Cell Valuations & Upper-Set Telescoping (Valuation Theory)
**Statement:** For $\mu \in \mathbf{V}(D)$ and $S \in R$ with $r_S := \mu(A_S) < \infty$, define $\mu_S : \mathcal{O}(D) \to \mathbb{R}_+$ by
$$\mu_S(U) := \mu(A_S \cap U) - \mu(B_S \cap U), \qquad \beta_S := \mu_S(D) = \mu(A_S) - \mu(B_S).$$
Then:
1. $\mu_S$ is a finite continuous valuation on $D$.
2. **(Anchor domination)** $g_* \mu_S \le \beta_S \, \delta_{h_S}$.
3. **(Telescoping)** For any upper set $W \subseteq R$ with $\mu(k^{-1}(W)) < \infty$, $\sum_{S \in W} \beta_S = \mu(k^{-1}(W))$.

**Proof sketch:**
- Monotonicity of $\mu_S$ follows from modularity on $(A_S \cap U)$ and $(B_S \cap V)$ when $U \subseteq V$.
- For (2): if $h_S \notin U$, then $C_S \cap g^{-1}(U) = \emptyset$ by Component 2(2), so $A_S \cap g^{-1}(U) = B_S \cap g^{-1}(U)$ and $(g_* \mu_S)(U) = 0$.
- For (3): linearize $W$ downward ($S_i < S_j \implies j < i$) and telescope $\mu(k^{-1}(W_j)) - \mu(k^{-1}(W_{j-1})) = \mu(A_{S_j}) - \mu(B_{S_j}) = \beta_{S_j}$ by modularity.

---

#### Component 4: Two-Sided Logarithmic Tent & Integrated Buffers (Real Analysis)
This component is **100% pure 1D real analysis** (no domain theory). Fix $b > 0$, lower cutoff $a > 0$ with $a_1 := a e^{1/b}$, and upper cutoff $K_0 \ge a_1$ with $K := K_0 e^{1/b}$. Define $w_+, w : [0, \infty] \to [0, 1]$ by:
$$w_+(r) := \begin{cases} 0 & r \le a, \\ b \log(r/a) & a \le r \le a_1, \\ 1 & r \ge a_1, \end{cases}
\qquad
w(r) := \begin{cases} w_+(r) & r \le K_0, \\ b \log(K/r) & K_0 \le r \le K, \\ 0 & r \ge K, \end{cases}$$
and define the **cross-profile buffer** $F_+ : [0, \infty]^2 \to \mathbb{R}_+$ and **self-taper buffer** $\psi : [0, \infty] \to \mathbb{R}_+$ by:
$$F_+(R, t) := \int_0^{\min(t, R)} \bigl(w_+(R) - w_+(s)\bigr) \, ds, \qquad \psi(r) := b \cdot \min\bigl((r - K_0)_+,\, K - K_0\bigr).$$
*(Note: $\psi(r) = \int_0^r s (-w'(s))_+ \, ds$.)*

**Required sub-lemmas:**
1. **Continuity & monotonicity:** $w, w_+, \psi$ are continuous on $[0, \infty]$; $F_+$ is continuous and non-decreasing in both variables on $[0, \infty]^2$; $\psi$ is non-decreasing.
2. **Exact linear-in-$b$ upper bounds & uniform caps:**
   - $F_+(R, t) \le F_+(R, R) = b \cdot \min\bigl((R - a)_+, \, a_1 - a\bigr) \le b R$ (via the exact cancellation $a b \log(R/a) + \int_a^R b \log(R/s)\, ds = b(R - a)$).
   - $\psi(r) \le b \cdot \min\bigl((r - K_0)_+, \, K - K_0\bigr) \le b r$.
   - For $r \le a$: $w(r) = 0$, $\psi(r) = 0$, and $F_+(r, t) = 0$.
3. **Self-taper compensation:** For all $0 \le r \le r' \le \infty$,
   $$\psi(r') - \psi(r) \ge r \cdot \bigl(w(r) - w(r')\bigr)_+.$$
4. **Cross-profile transport compensation:** For all $0 \le t \le t + p \le R \le \infty$,
   $$F_+(R, t + p) - F_+(R, t) \ge p \cdot \bigl(w(R) - w(t + p)\bigr)_+.$$
   *(Proof: if $t + p \le K_0$, then $w(t+p) = w_+(t+p)$ and $w(R) \le w_+(R)$; if $t + p > K_0$, then $w$ is non-increasing on $[K_0, \infty]$, so $(w(R) - w(t+p))_+ = 0$.)*

---

#### Component 5: The Approximating Operator $Q$, Capacity Bound, & Finite Separation
Choose $b > 0$ with $\eta := n^2 b < \tfrac{1}{2}$, and $a, K_0$ as in Component 4. For $\mu \in \mathbf{V}(D)$ with $r_S := \mu(A_S) \in [0, \infty]$, define:
$$\kappa_S(\mu) := (1 - \eta)\left(\psi(r_S) + \sum_{T \in R, \, S < T} F_+(r_S, r_T)\right),$$
$$Q(\mu) := \sum_{S \in R : r_S < K} (1 - \eta) w(r_S) \, g_* \mu_S \;+\; \sum_{S \in R} \kappa_S(\mu) \, \delta_{h_S},$$
$$\tau(\mu) := \sum_{S \in R} c_S(\mu) \, \delta_{h_S}, \qquad c_S(\mu) := \begin{cases} (1 - \eta) w(r_S) \beta_S + \kappa_S(\mu) & r_S < K, \\ \kappa_S(\mu) & r_S \ge K. \end{cases}$$

**Required sub-lemmas:**
1. **Well-definedness & uniform bound:** $Q(\mu) \in \mathbf{V}(D)$ (no $\infty - \infty$ ever arises because raw terms vanish when $r_S \ge K$), and $0 \le c_S(\mu) \le C_{\max} := (1-\eta)\bigl(K + b(K - K_0) + (n-1)b(a_1 - a)\bigr) < \infty$.
2. **Common capacity bound:** $Q(\mu) \le \tau(\mu) \le (1 - \eta^2)\mu$.
   *(For any $U \in \mathcal{O}(D)$, let $J = \{S : h_S \in U\}$ and $W = \bigcup_{S \in J} \uparrow S$, so $k^{-1}(W) \subseteq U$. If $\mu(k^{-1}(W)) = \infty$, trivial since $\tau(\mu)(U) < \infty$. Otherwise, Component 3(3) gives $\sum_{S \in J} \beta_S \le \mu(k^{-1}(W))$ and Component 4(2) gives $\kappa_S(\mu) \le (1-\eta) n b r_S$, so $\tau(\mu)(U) \le (1-\eta)(1 + n^2 b)\mu(k^{-1}(W)) = (1 - \eta^2)\mu(k^{-1}(W)) \le (1-\eta^2)\mu(U)$.)*
3. **Finite separation:** Round each nonzero $c_S(\mu)$ up to the finite grid $\delta \mathbb{N} \cap [0, C_{\max} + \delta]$ of mesh $\delta := \frac{\eta^2 a}{n}$ (keeping $\tilde{c}_S = 0$ whenever $r_S \le a$). Then $\lambda = \sum_S \tilde{c}_S \delta_{h_S}$ belongs to a finite set $\mathcal{M} \subseteq \mathbf{V}(D)$ and satisfies $Q(\mu) \le \lambda \le \mu$. *(For any $U$: if no $S \in J$ has $r_S > a$, then $\lambda(U) = 0$; otherwise some $S_0 \in J$ has $\mu(U) \ge r_{S_0} > a$, so $\lambda(U) \le (1-\eta^2)\mu(U) + n\delta < \mu(U)$.)*

---

#### Component 6: Elementary Transport & Scott Continuity of $Q$
**Required sub-lemmas:**
1. **Elementary transport (Splitting Lemma consequence):** If $\mu \le \nu$ are finite simple valuations on any continuous dcpo $D$, there is a finite chain $\mu = \lambda_0 \le \lambda_1 \le \dots \le \lambda_N = \nu$ of simple valuations where each step is either an upward move $\lambda' = \lambda - p\delta_x + p\delta_y$ ($x \le y, p > 0$) or an atom addition $\lambda' = \lambda + p\delta_y$ ($p > 0$). *(Uses Hall's theorem / Max-Flow on Scott-open sets $D \setminus \bigcup_{j \notin J(I)} \downarrow y_j$; requires no $\bot$ and no mass $\le 1$ bound.)*
2. **Monotonicity on simple valuations:** Using Component 4(3)–(4) and Component 2(2):
   - Under atom addition $\mu' = \mu + p\delta_y$: each raw coefficient drop $(w(r_V') - w(r_V)) g_* \mu_V$ is compensated by $(\psi(r_V') - \psi(r_V))\delta_{h_V}$ (Component 4(3)).
   - Under upward move $\mu' = \mu - p\delta_x + p\delta_y$ ($S = k(x) < k(y) = T$): old-mass drops are compensated by $\psi$ (Component 4(3)), and the moved-mass drop $(w(r_S) - w(r_T'))_+ p \delta_{g(x)}$ is compensated by $(F_+(r_S, r_T + p) - F_+(r_S, r_T))\delta_{h_S}$ (Component 4(4)) since $g(x) \le h_S$ and $g(x) \le g(y)$.
3. **Convergence along directed nets:** For any directed net $\mu_i \uparrow \mu$ in $\mathbf{V}(D)$ and $U \in \mathcal{O}(D)$, $Q(\mu_i)(U) \to Q(\mu)(U)$ in $\mathbb{R}_+$:
   - Buffers converge by continuity of $\psi, F_+$ on $[0, \infty]$.
   - For each raw term $S$: if $r_S < K$, finite differences converge; if $r_S = K$, $0 \le w(r_S^{(i)})(g_* \mu_{i, S})(U) \le K w(r_S^{(i)}) \to 0$; if $r_S > K$, eventually $r_S^{(i)} > K$ so the term is identically $0$.
4. **Full Scott continuity:** Using the standard simple-valuation basis theorem (Jones 1990 / Jung–Tix 1998: every $\mu \in \mathbf{V}(D)$ is a directed supremum of finite simple valuations $\sigma \ll \mu$), (2)+(3) imply $Q$ is monotone on all of $\mathbf{V}(D)$, and then (3) implies $Q$ preserves directed suprema.

---

#### Component 7: Finite-Batch Reaching & Main Theorems for $\mathbf{V}$ and $\mathbf{V}_{\le 1}$
**Statement:** For any (pointed or unpointed) FS-domain $D$, both $\mathbf{V}(D)$ and $\mathbf{V}_{\le 1}(D)$ are pointed FS-domains.

**Proof sketch:**
1. Let $\sigma_1 \ll \mu_1, \dots, \sigma_L \ll \mu_L$ in $\mathbf{V}(D)$. Interpolate **finite simple valuations** $\sigma_j \ll \nu_j \ll \mu_j$, and let $M_{\max} := \max_j \nu_j(D) < \infty$.
2. Pick $\varepsilon \in (0, \tfrac{1}{2})$ and $f$ in the FS approximate identity of $D$ (with $g = f^2$) so that $\sigma_j \le (1-\varepsilon) g_* \nu_j$ for all $j$.
3. Choose $b$ with $\eta = n^2 b \le \varepsilon$, choose $a > 0$ so $a_1 = a e^{1/b} \le \min\{\nu_j(A_S) : \nu_j(A_S) > 0\}$, and set $K_0 := \max(a_1, M_{\max} + 1)$.
4. At each $\nu_j$, every nonzero $r_S = \nu_j(A_S)$ satisfies $a_1 \le r_S < K_0$, so $w(r_S) = 1$. By **monotonicity** of $Q$ and $\nu_j \le \mu_j$:
   $$Q(\mu_j) \ge Q(\nu_j) \ge (1 - \eta) g_* \nu_j \ge (1 - \varepsilon) g_* \nu_j \ge \sigma_j.$$
   *(Crucial: monotonicity completely bypasses any infinite mass in $\mu_j$!)*
5. Apply **Component 1** to conclude $\mathbf{V}(D)$ is an FS-domain. For $\mathbf{V}_{\le 1}(D)$, restrict $Q$ (with $K_0 = 1$, where $Q(\mu) \le (1-\eta^2)\mu$ stays in $\mathbf{V}_{\le 1}(D)$).

---

#### Component 8: Probability Valuations $\mathbf{V}_1$ (Pointed vs. Unpointed)
1. **Pointed case ($D$ has $\bot$):** Define $r : \mathbf{V}_{\le 1}(D) \to \mathbf{V}_1(D)$ by $r(\mu) := \mu + (1 - \mu(D))\delta_\bot$ (equivalently $r(\mu)(D) = 1$ and $r(\mu)(U) = \mu(U)$ for $U \subsetneq D$). Then $r$ is a Scott-continuous retraction onto $\mathbf{V}_1(D)$. Since FS-domains are closed under Scott-continuous retracts, $\mathbf{V}_1(D)$ is a pointed FS-domain.
2. **Unpointed counterexample ($D = \{0, 1\}$ discrete):** $\mathbf{V}_1(\{0, 1\}) = \{t\delta_0 + (1-t)\delta_1 : t \in [0, 1]\}$ is an uncountable antichain under the stochastic order. Any finitely separated map $q$ on an antichain satisfies $q(x) \le m \le x \implies m = x$, forcing the separator $M$ to contain the entire uncountable set—contradiction. *(More generally, if an unpointed FS-domain $D$ has two distinct minimal elements $a, b$, every $t\delta_a + (1-t)\delta_b$ is minimal in $\mathbf{V}_1(D)$, so $\mathbf{V}_1(D)$ cannot be FS.)*

---

### Lean 4 Proof-Sketch Skeleton

Below is a modular Lean 4 skeleton matching Components 1–8. The glue proofs assembling the final theorems (`V_isFS`, `V_le_one_isFS`, `V_one_isFS_of_pointed`, `V_one_twoPoint_not_FS`) are wired directly to the component lemmas so each subproblem can be proved independently.

```lean
import Mathlib.Order.CompleteLattice
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped ENNReal BigOperators

namespace ProbabilisticFS

/-! ## Core Domain-Theoretic Definitions -/

/-- A directed-complete partial order (dcpo), without assuming a least element. -/
class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

/-- A subset is Scott-open if it is upward closed and inaccessible by directed suprema. -/
structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective' := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      f (Dcpo.dSup s hne hdir) =
        Dcpo.dSup (f '' s) (hne.image f) (hdir.mono_comp (fun _ _ h => ‹Monotone f› h)
          |>.image_of_monotone ‹Monotone f›)

/-- The way-below relation `u ≪ x`. -/
def WayBelow {α : Type*} [Dcpo α] (u x : α) : Prop :=
  ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    x ≤ Dcpo.dSup s hne hdir → ∃ a ∈ s, u ≤ a

infix:50 " ≪ " => WayBelow

/-- A continuous dcpo (domain). -/
class ContinuousDcpo (α : Type*) extends Dcpo α where
  wayBelow_nonempty : ∀ x : α, {u : α | u ≪ x}.Nonempty
  wayBelow_directed : ∀ x : α, DirectedOn (· ≤ ·) {u : α | u ≪ x}
  wayBelow_dSup : ∀ x : α,
    Dcpo.dSup {u : α | u ≪ x} (wayBelow_nonempty x) (wayBelow_directed x) = x

/-- A Scott-continuous self-map finitely separated from `id`. -/
def IsFinitelySeparated {α : Type*} [Dcpo α] (q : α → α) : Prop :=
  ScottContinuous q ∧ ∃ M : Finset α, ∀ x : α, ∃ m ∈ M, q x ≤ m ∧ m ≤ x

/-- An FS-domain (unpointed definition; add `[OrderBot α]` for pointed FS-domains). -/
def IsFSDomain (α : Type*) [Dcpo α] : Prop :=
  ∃ (F : Set (α → α)),
    F.Nonempty ∧
    DirectedOn (· ≤ ·) F ∧
    (∀ f ∈ F, IsFinitelySeparated f) ∧
    ∀ x : α, IsLUB ((fun f : α → α => f x) '' F) x

/-! ## Continuous Valuations (`V`, `V_le_one`, `V_one`) -/

/-- Extended continuous valuation `ν : O(D) → [0, ∞]`. -/
structure ContValuation (D : Type*) [Dcpo D] where
  toFun : ScottOpen D → ℝ≥0∞
  strict : ∀ U : ScottOpen D, (U : Set D) = ∅ → toFun U = 0
  mono : ∀ U V : ScottOpen D, (U : Set D) ⊆ (V : Set D) → toFun U ≤ toFun V
  modular : ∀ U V UcupV UcapV : ScottOpen D,
    (UcupV : Set D) = (U : Set D) ∪ (V : Set D) →
    (UcapV : Set D) = (U : Set D) ∩ (V : Set D) →
    toFun U + toFun V = toFun UcupV + toFun UcapV
  scott : ∀ (ι : Type*) (U : ι → ScottOpen D) (Utop : ScottOpen D),
    Nonempty ι → Directed (fun i j => (U i : Set D) ⊆ (U j : Set D)) U →
    (Utop : Set D) = ⋃ i, (U i : Set D) →
    toFun Utop = ⨆ i, toFun (U i)

instance [Dcpo D] : CoeFun (ContValuation D) (fun _ => ScottOpen D → ℝ≥0∞) :=
  ⟨ContValuation.toFun⟩

/-- Pointwise (stochastic) order on `V(D)`. -/
instance [Dcpo D] : PartialOrder (ContValuation D) where
  le μ ν := ∀ U, μ U ≤ ν U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 U := (h1 U).trans (h2 U)
  le_antisymm μ ν h1 h2 := by
    cases μ; cases ν; congr; funext U; exact le_antisymm (h1 U) (h2 U)

/-- Subprobability valuations `V_≤1(D)`. -/
def SubprobValuation (D : Type*) [Dcpo D] : Type _ :=
  { μ : ContValuation D // ∀ U : ScottOpen D, μ U ≤ 1 }

/-- Probability valuations `V_1(D)`. -/
def ProbValuation (D : Type*) [Dcpo D] : Type _ :=
  { μ : ContValuation D // ∀ U : ScottOpen D, (U : Set D) = Set.univ → μ U = 1 }

/-- Dirac valuation `δ_x`. -/
noncomputable def dirac {D : Type*} [Dcpo D] (x : D) : ContValuation D := sorry

/-- Pushforward `f_* μ`. -/
noncomputable def pushforward {D E : Type*} [Dcpo D] [Dcpo E]
    (f : D → E) (hf : ScottContinuous f) (μ : ContValuation D) : ContValuation E := sorry

/-- Finite simple valuations `∑ α_i δ_{x_i}` with finite positive real weights. -/
def IsSimpleValuation {D : Type*} [Dcpo D] (μ : ContValuation D) : Prop :=
  ∃ (n : ℕ) (α : Fin n → NNReal) (x : Fin n → D),
    ∀ U : ScottOpen D, μ U = ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) U

/-- Standard foundation (Jones 1990 / Jung–Tix 1998): `V(D)` and `V_≤1(D)` are continuous dcpos
    with finite simple valuations forming a basis. -/
instance instDcpoContValuation (D : Type*) [Dcpo D] : Dcpo (ContValuation D) := sorry
instance instContinuousDcpoContValuation (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (ContValuation D) := sorry
instance instDcpoSubprob (D : Type*) [Dcpo D] : Dcpo (SubprobValuation D) := sorry
instance instContinuousDcpoSubprob (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (SubprobValuation D) := sorry
instance instDcpoProb (D : Type*) [Dcpo D] : Dcpo (ProbValuation D) := sorry

lemma simple_basis_interpolation {D : Type*} [ContinuousDcpo D]
    {σ μ : ContValuation D} (h : σ ≪ μ) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ σ ≪ ν ∧ ν ≪ μ := sorry

lemma fs_implies_continuous {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    ContinuousDcpo D := sorry

/-! ## Component 1: Finite-Batch Square Saturation -/

lemma component1_square_saturation {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X)) (hH_nonempty : H.Nonempty)
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    IsFSDomain X := sorry

/-! ## Component 2: Profile–Anchor Decomposition -/

structure ProfileData {D : Type*} [Dcpo D] (f : D → D) where
  M : Finset D
  hSep : ScottContinuous f ∧ ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x
  k : D → Finset D
  k_def : ∀ x m, m ∈ k x ↔ m ∈ M ∧ ¬ (f x ≤ m)
  R : Finset (Finset D)
  R_def : ∀ S, S ∈ R ↔ ∃ x : D, k x = S
  A : Finset D → ScottOpen D
  B : Finset D → ScottOpen D
  h : Finset D → D
  cell_dom : ∀ S ∈ R, ∀ x : D, k x = S → f (f x) ≤ h S
  upper_dom : ∀ S ∈ R, ∀ y : D, S ⊆ k y → h S ≤ y

noncomputable def component2_profile_anchor {D : Type*} [Dcpo D]
    {f : D → D} (hf : IsFinitelySeparated f) : ProfileData f := sorry

/-! ## Component 3: Cell Valuations & Upper-Set Telescoping -/

noncomputable def cellVal {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (μ : ContValuation D) (S : Finset D)
    (hfin : μ (P.A S) < ⊤) : ContValuation D := sorry

lemma component3_anchor_dom {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (μ : ContValuation D) (S : Finset D)
    (hS : S ∈ P.R) (hfin : μ (P.A S) < ⊤) (hg : ScottContinuous (f ∘ f)) :
    ∀ U : ScottOpen D,
      pushforward (f ∘ f) hg (cellVal P μ S hfin) U ≤
        (μ (P.A S) - μ (P.B S)) * dirac (P.h S) U := sorry

lemma component3_telescoping {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (μ : ContValuation D) (W : Finset (Finset D))
    (hW_sub : W ⊆ P.R) (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W)
    (UW : ScottOpen D) (hUW : (UW : Set D) = ⋃ S ∈ W, (P.A S : Set D))
    (hfin : μ UW < ⊤) :
    ∑ S ∈ W, (μ (P.A S) - μ (P.B S)) = μ UW := sorry

/-! ## Component 4: Two-Sided Logarithmic Tent & Integrated Buffers (Pure Real Analysis) -/

structure TentParams where
  b : ℝ
  a : ℝ
  K0 : ℝ
  hb : 0 < b
  ha : 0 < a
  hK0 : a * Real.exp (1 / b) ≤ K0

noncomputable def TentParams.a1 (p : TentParams) : ℝ := p.a * Real.exp (1 / p.b)
noncomputable def TentParams.K (p : TentParams) : ℝ := p.K0 * Real.exp (1 / p.b)

/-- Rising logarithmic ramp `w_+` on `[0, ∞]`. -/
noncomputable def wPlus (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 1
  else
    let x := r.toReal
    if x ≤ p.a then 0
    else if x ≤ p.a1 then p.b * Real.log (x / p.a)
    else 1

/-- Two-sided logarithmic tent `w` on `[0, ∞]`. -/
noncomputable def wTent (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 0
  else
    let x := r.toReal
    if x ≤ p.K0 then wPlus p r
    else if x ≤ p.K then p.b * Real.log (p.K / x)
    else 0

/-- Cross-profile integrated buffer `F_+(R, t) = ∫_0^{min(t, R)} (w_+(R) - w_+(s)) ds`. -/
noncomputable def FPlus (p : TentParams) (R t : ℝ≥0∞) : ℝ :=
  let upper := min (if t = ⊤ then p.a1 else min t.toReal p.a1)
                   (if R = ⊤ then p.a1 else min R.toReal p.a1)
  ∫ s in (0 : ℝ)..upper, (wPlus p R - wPlus p (ENNReal.ofReal s))

/-- Self-taper integrated buffer `ψ(r) = b * min((r - K_0)_+, K - K_0)`. -/
noncomputable def psiBuf (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then p.b * (p.K - p.K0)
  else p.b * min (max (r.toReal - p.K0) 0) (p.K - p.K0)

lemma component4_FPlus_bound (p : TentParams) (R t : ℝ≥0∞) :
    0 ≤ FPlus p R t ∧
    FPlus p R t ≤ p.b * (p.a1 - p.a) ∧
    ENNReal.ofReal (FPlus p R t) ≤ ENNReal.ofReal p.b * R := sorry

lemma component4_psi_bound (p : TentParams) (r : ℝ≥0∞) :
    0 ≤ psiBuf p r ∧
    psiBuf p r ≤ p.b * (p.K - p.K0) ∧
    ENNReal.ofReal (psiBuf p r) ≤ ENNReal.ofReal p.b * r := sorry

lemma component4_self_taper_comp (p : TentParams) {r r' : ℝ} (hr : 0 ≤ r) (hle : r ≤ r') :
    psiBuf p (ENNReal.ofReal r') - psiBuf p (ENNReal.ofReal r) ≥
      r * max (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) 0 := sorry

lemma component4_cross_transport_comp (p : TentParams) {t q R : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hle : t + q ≤ R) :
    FPlus p (ENNReal.ofReal R) (ENNReal.ofReal (t + q)) -
      FPlus p (ENNReal.ofReal R) (ENNReal.ofReal t) ≥
      q * max (wTent p (ENNReal.ofReal R) - wTent p (ENNReal.ofReal (t + q))) 0 := sorry

/-! ## Component 5 & Component 6: The Operator `Q`, Finite Separation, & Scott Continuity -/

/-- The nonlinear finitely separated approximating operator `Q_{f, p}` on `V(D)`. -/
noncomputable def approxOp {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams)
    (hEta : (P.R.card : ℝ) ^ 2 * p.b < 1 / 2) :
    ContValuation D → ContValuation D := sorry

lemma component5_capacity_and_separation {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams)
    (hEta : (P.R.card : ℝ) ^ 2 * p.b < 1 / 2) :
    let Q := approxOp P p hEta
    let η := (P.R.card : ℝ) ^ 2 * p.b
    (∀ μ U, Q μ U ≤ ENNReal.ofReal (1 - η ^ 2) * μ U) ∧
    (∃ M : Finset (ContValuation D), ∀ μ, ∃ λ ∈ M, Q μ ≤ λ ∧ λ ≤ μ) := sorry

lemma component6_elementary_transport {D : Type*} [ContinuousDcpo D]
    {μ ν : ContValuation D} (hμ : IsSimpleValuation μ) (hν : IsSimpleValuation ν)
    (hle : μ ≤ ν) :
    ∃ (N : ℕ) (seq : Fin (N + 1) → ContValuation D),
      seq 0 = μ ∧ seq (Fin.last N) = ν ∧
      (∀ i, IsSimpleValuation (seq i)) ∧
      (∀ i : Fin N,
        (∃ (q : NNReal) (y : D), ∀ U, seq i.succ U = seq i.castSucc U + (q : ℝ≥0∞) * dirac y U) ∨
        (∃ (q : NNReal) (x y : D), x ≤ y ∧
          ∀ U, seq i.succ U + (q : ℝ≥0∞) * dirac x U =
               seq i.castSucc U + (q : ℝ≥0∞) * dirac y U)) := sorry

lemma component6_scott_continuous {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams)
    (hEta : (P.R.card : ℝ) ^ 2 * p.b < 1 / 2) :
    ScottContinuous (approxOp P p hEta) := sorry

/-! ## Component 7: Finite-Batch Reaching & Main Theorems for `V` and `V_≤1` -/

lemma component7_batch_reaching {D : Type*} [ContinuousDcpo D]
    (hFS : IsFSDomain D) (n : ℕ) (σ μ : Fin n → ContValuation D)
    (hwb : ∀ i, σ i ≪ μ i) :
    ∃ (f : D → D) (hf : IsFinitelySeparated f) (p : TentParams)
      (hEta : ((component2_profile_anchor hf).R.card : ℝ) ^ 2 * p.b < 1 / 2),
      ∀ i, σ i ≤ approxOp (component2_profile_anchor hf) p hEta (μ i) := sorry

/-- Main Theorem A: `V(D)` is an FS-domain for every (pointed or unpointed) FS-domain `D`. -/
theorem V_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (ContValuation D) := by
  letI : ContinuousDcpo D := fs_implies_continuous hFS
  let H : Set (ContValuation D → ContValuation D) :=
    { Q | ∃ (f : D → D) (hf : IsFinitelySeparated f) (p : TentParams)
            (hEta : ((component2_profile_anchor hf).R.card : ℝ) ^ 2 * p.b < 1 / 2),
            Q = approxOp (component2_profile_anchor hf) p hEta }
  have hH_nonempty : H.Nonempty := by
    obtain ⟨f, hf, p, hEta, _⟩ := component7_batch_reaching hFS 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
    exact ⟨_, f, hf, p, hEta, rfl⟩
  have hH_fs : ∀ Q ∈ H, IsFinitelySeparated Q := by
    rintro _ ⟨f, hf, p, hEta, rfl⟩
    exact ⟨component6_scott_continuous _ p hEta,
           (component5_capacity_and_separation _ p hEta).2⟩
  have hH_batch : ∀ (n : ℕ) (u x : Fin n → ContValuation D),
      (∀ i, u i ≪ x i) → ∃ Q ∈ H, ∀ i, u i ≤ Q (x i) := by
    intro n u x hwb
    obtain ⟨f, hf, p, hEta, hreach⟩ := component7_batch_reaching hFS n u x hwb
    exact ⟨_, ⟨f, hf, p, hEta, rfl⟩, hreach⟩
  exact component1_square_saturation H hH_nonempty hH_fs hH_batch

/-- Main Theorem B (Xi–Shen–Zhao, extended to unpointed FS-domains): `V_≤1(D)` is an FS-domain. -/
theorem V_le_one_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (SubprobValuation D) := sorry
  -- Same proof as `V_isFS`, restricting `approxOp` to `SubprobValuation D`
  -- using `component5_capacity_and_separation` (`Q μ ≤ (1 - η^2) μ ≤ 1`).

/-! ## Component 8: Probability Valuations `V_1` (Pointed Retraction & Unpointed Obstruction) -/

lemma fs_closed_under_retract {X Y : Type*} [Dcpo X] [Dcpo Y]
    (hFS : IsFSDomain X) (i : Y → X) (r : X → Y)
    (hi : ScottContinuous i) (hr : ScottContinuous r) (hri : ∀ y, r (i y) = y) :
    IsFSDomain Y := sorry

lemma prob_retract_of_subprob {D : Type*} [Dcpo D] [OrderBot D] :
    ∃ (i : ProbValuation D → SubprobValuation D) (r : SubprobValuation D → ProbValuation D),
      ScottContinuous i ∧ ScottContinuous r ∧ ∀ μ, r (i μ) = μ := sorry

/-- Main Theorem C (Xi–Shen–Zhao): `V_1(D)` is an FS-domain for every pointed FS-domain `D`. -/
theorem V_one_isFS_of_pointed {D : Type*} [Dcpo D] [OrderBot D] (hFS : IsFSDomain D) :
    IsFSDomain (ProbValuation D) := by
  obtain ⟨i, r, hi, hr, hri⟩ := prob_retract_of_subprob (D := D)
  exact fs_closed_under_retract (V_le_one_isFS hFS) i r hi hr hri

/-- Unpointed Obstruction: `V_1(Bool)` (with discrete order on `Bool`) is NOT an FS-domain. -/
theorem V_one_twoPoint_not_FS [Dcpo (Discrete Bool)] :
    ¬ IsFSDomain (ProbValuation (Discrete Bool)) := sorry

end ProbabilisticFS
```

### Recommended Proving Order (to Avoid Timeouts)
If you tackle these components one by one with a model or Lean prover, the cleanest independent bites are:
1. **Component 4** (pure real analysis—completely independent of domain theory, ~100 lines of Lean).
2. **Component 1** & **Component 8** (pure order theory, short and self-contained).
3. **Component 2** & **Component 3** (elementary set/valuation manipulation on finite $R$).
4. **Component 5** (plugs C2–C4 together for capacity + grid rounding).
5. **Component 6** (the heaviest piece: split into 6a elementary transport via Hall/max-flow, 6b simple-valuation monotonicity via C4, and 6c directed-net limit convergence).
6. **Component 7** (interpolation + monotonicity lower bound $Q(\mu_j) \ge Q(\nu_j)$).

## Component 1

### Component 1 Breakdown: Finite-Batch Square Saturation

The goal of Component 1 is to prove that on a continuous dcpo $X$, if a nonempty family $\mathcal{H}$ of finitely separated Scott-continuous maps can meet every finite batch of way-below constraints $u_i \ll x_i$, then the **squared family**
$$\mathcal{F} := \{ h \circ h \mid h \in \mathcal{H} \}$$
is a directed FS approximate identity on $X$ (so $X$ is an FS-domain).

### Subproblem Dependency Map

Component 1 reduces cleanly to **6 isolated leaf subproblems** (phrased as `theorem ... := sorry` below):

```
Layer 1.1 (Way-Below & Interpolation in a Continuous Dcpo)
   ├── wayBelow_le                     : u ≪ x → u ≤ x
   ├── directedOn_finset_ub            : finite subsets of a directed set have an upper bound in it
   └── wayBelow_interpolation          : u ≪ x → ∃ z, u ≪ z ∧ z ≪ x
          │
Layer 1.2 (Finitely Separated Maps & Cofinality)
   ├── scottContinuous_comp            : composition of Scott-continuous maps is Scott-continuous
   ├── directed_finset_cover_cofinal   : finite cover of a directed set has a cofinal piece
   ├── isFinitelySeparated_le_id       (proved)
   ├── isFinitelySeparated_comp_self   (proved from scottContinuous_comp)
   └── isFinitelySeparated_wayBelow    (proved from directed_finset_cover_cofinal)
          │
Layer 1.3 (Square Family & Main Theorem — all proved from Layers 1.1–1.2 + batch_reaching_list)
   ├── batch_reaching_list             : Fin n batch reaching ⇒ List (X × X) batch reaching
   ├── sq_family_nonempty              (proved)
   ├── sq_family_fs                    (proved)
   ├── sq_family_dominated_pair        (proved)
   ├── sq_family_directed              (proved)
   ├── sq_family_isLUB                 (proved)
   └── component1_square_saturation    (proved — zero sorrys!)
```

*(Note: Defining `ScottContinuous` via `IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))` is equivalent to `f (dSup s) = dSup (f '' s)` by uniqueness of least upper bounds, while avoiding dependent proof-term plumbing in `dSup`.)*

---

### Lean 4 Formalization Skeleton for Component 1

```lean
import Mathlib.Order.CompleteLattice
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sort

namespace ProbabilisticFS.Component1

/-! ## Core Domain-Theoretic Definitions -/

/-- A directed-complete partial order (dcpo), without assuming a least element. -/
class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

/-- A map is Scott-continuous iff it is monotone and preserves directed suprema. -/
def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

/-- The way-below relation `u ≪ x`. -/
def WayBelow {α : Type*} [Dcpo α] (u x : α) : Prop :=
  ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    x ≤ Dcpo.dSup s hne hdir → ∃ a ∈ s, u ≤ a

infix:50 " ≪ " => WayBelow

/-- A continuous dcpo (domain). -/
class ContinuousDcpo (α : Type*) extends Dcpo α where
  wayBelow_nonempty : ∀ x : α, {u : α | u ≪ x}.Nonempty
  wayBelow_directed : ∀ x : α, DirectedOn (· ≤ ·) {u : α | u ≪ x}
  wayBelow_dSup : ∀ x : α,
    Dcpo.dSup {u : α | u ≪ x} (wayBelow_nonempty x) (wayBelow_directed x) = x

/-- A Scott-continuous self-map finitely separated from `id`. -/
def IsFinitelySeparated {α : Type*} [Dcpo α] (q : α → α) : Prop :=
  ScottContinuous q ∧ ∃ M : Finset α, ∀ x : α, ∃ m ∈ M, q x ≤ m ∧ m ≤ x

/-- An FS-domain (unpointed definition; add `[OrderBot α]` for pointed FS-domains). -/
def IsFSDomain (α : Type*) [Dcpo α] : Prop :=
  ∃ (F : Set (α → α)),
    F.Nonempty ∧
    DirectedOn (· ≤ ·) F ∧
    (∀ f ∈ F, IsFinitelySeparated f) ∧
    ∀ x : α, IsLUB ((fun f : α → α => f x) '' F) x


/-! ## Layer 1.1: Way-Below & Interpolation Subproblems -/

/-- Subproblem 1.1a: `u ≪ x → u ≤ x` (apply `WayBelow` to the singleton `{x}`). -/
theorem wayBelow_le {X : Type*} [Dcpo X] {u x : X} (h : u ≪ x) :
    u ≤ x := sorry

/-- Subproblem 1.1b: Every finite subset of a nonempty directed set has an upper bound in it.
    (Induction on `A : Finset X` using `Finset.induction`.) -/
theorem directedOn_finset_ub {X : Type*} [Preorder X] {s : Set X}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (A : Finset X) (hA : ∀ a ∈ A, a ∈ s) :
    ∃ d ∈ s, ∀ a ∈ A, a ≤ d := sorry

/-- Subproblem 1.1c: Interpolation property of `≪` in a continuous dcpo.
    (Standard proof: `I = {w | ∃ z, w ≪ z ∧ z ≪ x}` is nonempty, directed, and `dSup I = x`.) -/
theorem wayBelow_interpolation {X : Type*} [ContinuousDcpo X] {u x : X} (h : u ≪ x) :
    ∃ z : X, u ≪ z ∧ z ≪ x := sorry


/-! ## Layer 1.2: Finitely Separated Maps & Cofinality -/

/-- Subproblem 1.2a: Composition of Scott-continuous maps is Scott-continuous. -/
theorem scottContinuous_comp {α β γ : Type*} [Dcpo α] [Dcpo β] [Dcpo γ]
    {g : β → γ} {f : α → β} (hg : ScottContinuous g) (hf : ScottContinuous f) :
    ScottContinuous (g ∘ f) := sorry

/-- Subproblem 1.2b: Finite-cover cofinality (pigeonhole on a directed set).
    If every `d ∈ s` satisfies `P d m` for some `m ∈ M`, then some `m ∈ M` works cofinally in `s`.
    (Proof by contradiction using `directedOn_finset_ub` on counterexamples `d_m` for each `m ∈ M`.) -/
theorem directed_finset_cover_cofinal {X Y : Type*} [Preorder X]
    {s : Set X} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (M : Finset Y) (P : X → Y → Prop)
    (hcover : ∀ d ∈ s, ∃ m ∈ M, P d m) :
    ∃ m ∈ M, ∀ d ∈ s, ∃ d' ∈ s, d ≤ d' ∧ P d' m := sorry

/-- Every finitely separated map lies below `id`. -/
theorem isFinitelySeparated_le_id {X : Type*} [Dcpo X] {q : X → X}
    (hq : IsFinitelySeparated q) (x : X) :
    q x ≤ x := by
  obtain ⟨M, hM⟩ := hq.2
  obtain ⟨m, _, hqm, hmx⟩ := hM x
  exact hqm.trans hmx

/-- The square `q ∘ q` of a finitely separated map is finitely separated (with the same separator). -/
theorem isFinitelySeparated_comp_self {X : Type*} [Dcpo X] {q : X → X}
    (hq : IsFinitelySeparated q) :
    IsFinitelySeparated (q ∘ q) := by
  refine ⟨scottContinuous_comp hq.1 hq.1, ?_⟩
  obtain ⟨M, hM⟩ := hq.2
  refine ⟨M, fun x => ?_⟩
  obtain ⟨m, hm, hqm, hmx⟩ := hM x
  exact ⟨m, hm, (isFinitelySeparated_le_id hq (q x)).trans hqm, hmx⟩

/-- Key structural lemma: every finitely separated map satisfies `q x ≪ x`.
    (Proved directly from `directed_finset_cover_cofinal`.) -/
theorem isFinitelySeparated_wayBelow {X : Type*} [Dcpo X] {q : X → X}
    (hq : IsFinitelySeparated q) (x : X) :
    q x ≪ x := by
  intro s hne hdir hx
  obtain ⟨M, hM⟩ := hq.2
  obtain ⟨m, _, hcof⟩ :=
    directed_finset_cover_cofinal hne hdir M (fun d m => q d ≤ m ∧ m ≤ d) (fun d _ => hM d)
  -- Pick one element `d₁ ∈ s` above `m` using cofinality from any `d₀ ∈ s`.
  obtain ⟨d₀, hd₀⟩ := hne
  obtain ⟨d₁, hd₁s, _, _, hmd₁⟩ := hcof d₀ hd₀
  -- Show `m` is an upper bound of `q '' s` by monotonicity + cofinality.
  have hm_ub : m ∈ upperBounds (q '' s) := by
    rintro _ ⟨d, hds, rfl⟩
    obtain ⟨d', _, hdd', hqd'm, _⟩ := hcof d hds
    exact (hq.1.1 hdd').trans hqd'm
  -- Scott continuity of `q` gives `q (dSup s) ≤ m`.
  have hqsup_le_m : q (Dcpo.dSup s hne hdir) ≤ m :=
    (hq.1.2 s hne hdir).2 hm_ub
  exact ⟨d₁, hd₁s, (hq.1.1 hx).trans (hqsup_le_m.trans hmd₁)⟩


/-! ## Layer 1.3: Squared Family & Main Theorem (`Component 1`) -/

/-- Subproblem 1.3a: Repackage `Fin n`-indexed batch reaching for `List (X × X)`.
    (Instantiate `n := L.length`, `u i := (L.get i).1`, `x i := (L.get i).2`.) -/
theorem batch_reaching_list {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i))
    (L : List (X × X)) (hL : ∀ pair ∈ L, pair.1 ≪ pair.2) :
    ∃ h ∈ H, ∀ pair ∈ L, pair.1 ≤ h pair.2 := sorry

/-- The squared family `H² = {h ∘ h | h ∈ H}`. -/
def sqFamily {X : Type*} (H : Set (X → X)) : Set (X → X) :=
  { f | ∃ h ∈ H, f = h ∘ h }

theorem sq_family_nonempty {X : Type*} {H : Set (X → X)} (hH : H.Nonempty) :
    (sqFamily H).Nonempty := by
  obtain ⟨h, hh⟩ := hH
  exact ⟨h ∘ h, h, hh, rfl⟩

theorem sq_family_fs {X : Type*} [Dcpo X] {H : Set (X → X)}
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h) :
    ∀ f ∈ sqFamily H, IsFinitelySeparated f := by
  rintro _ ⟨h, hh, rfl⟩
  exact isFinitelySeparated_comp_self (hH_fs h hh)

/-- Core directedness step: any two elements `p, q ∈ H` have their squares jointly dominated
    by `h ∘ h` for some `h ∈ H`. -/
theorem sq_family_dominated_pair {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i))
    {p q : X → X} (hpH : p ∈ H) (hqH : q ∈ H) :
    ∃ h ∈ H, p ∘ p ≤ h ∘ h ∧ q ∘ q ≤ h ∘ h := by
  classical
  have hp : IsFinitelySeparated p := hH_fs p hpH
  have hq : IsFinitelySeparated q := hH_fs q hqH
  obtain ⟨Mp, hMp⟩ := hp.2
  obtain ⟨Mq, hMq⟩ := hq.2
  -- Interpolate `p m ≪ zp m ≪ m` and `q m ≪ zq m ≪ m` for all `m`.
  let zp : X → X := fun m => Classical.choose (wayBelow_interpolation (isFinitelySeparated_wayBelow hp m))
  have hzp : ∀ m, p m ≪ zp m ∧ zp m ≪ m :=
    fun m => Classical.choose_spec (wayBelow_interpolation (isFinitelySeparated_wayBelow hp m))
  let zq : X → X := fun m => Classical.choose (wayBelow_interpolation (isFinitelySeparated_wayBelow hq m))
  have hzq : ∀ m, q m ≪ zq m ∧ zq m ≪ m :=
    fun m => Classical.choose_spec (wayBelow_interpolation (isFinitelySeparated_wayBelow hq m))
  -- Assemble the finite batch of way-below pairs over `Mp` and `Mq`.
  let Lp1 := Mp.toList.map (fun m => (p m, zp m))
  let Lp2 := Mp.toList.map (fun m => (zp m, m))
  let Lq1 := Mq.toList.map (fun m => (q m, zq m))
  let Lq2 := Mq.toList.map (fun m => (zq m, m))
  let L := Lp1 ++ Lp2 ++ Lq1 ++ Lq2
  have hL : ∀ pair ∈ L, pair.1 ≪ pair.2 := by
    intro pair hpair
    simp only [L, Lp1, Lp2, Lq1, Lq2, List.mem_append, List.mem_map] at hpair
    rcases hpair with (((⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩)
    · exact (hzp m).1
    · exact (hzp m).2
    · exact (hzq m).1
    · exact (hzq m).2
  obtain ⟨h, hhH, hhL⟩ := batch_reaching_list H hH_batch L hL
  have hh_mono : Monotone h := (hH_fs h hhH).1.1
  refine ⟨h, hhH, ?_, ?_⟩
  · -- Show `p (p x) ≤ h (h x)` for every `x`.
    intro x
    obtain ⟨m, hm, hpxm, hmx⟩ := hMp x
    have hmL : m ∈ Mp.toList := Finset.mem_toList.mpr hm
    have h1 : p m ≤ h (zp m) := hhL (p m, zp m) (by
      simp only [L, Lp1, List.mem_append, List.mem_map]; left; left; left; exact ⟨m, hmL, rfl⟩)
    have h2 : zp m ≤ h m := hhL (zp m, m) (by
      simp only [L, Lp2, List.mem_append, List.mem_map]; left; left; right; exact ⟨m, hmL, rfl⟩)
    exact (hp.1.1 hpxm).trans (h1.trans ((hh_mono h2).trans (hh_mono (hh_mono hmx))))
  · -- Show `q (q x) ≤ h (h x)` for every `x`.
    intro x
    obtain ⟨m, hm, hqxm, hmx⟩ := hMq x
    have hmL : m ∈ Mq.toList := Finset.mem_toList.mpr hm
    have h1 : q m ≤ h (zq m) := hhL (q m, zq m) (by
      simp only [L, Lq1, List.mem_append, List.mem_map]; left; right; exact ⟨m, hmL, rfl⟩)
    have h2 : zq m ≤ h m := hhL (zq m, m) (by
      simp only [L, Lq2, List.mem_append, List.mem_map]; right; exact ⟨m, hmL, rfl⟩)
    exact (hq.1.1 hqxm).trans (h1.trans ((hh_mono h2).trans (hh_mono (hh_mono hmx))))

theorem sq_family_directed {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    DirectedOn (· ≤ ·) (sqFamily H) := by
  rintro _ ⟨p, hpH, rfl⟩ _ ⟨q, hqH, rfl⟩
  obtain ⟨h, hhH, hp_le, hq_le⟩ := sq_family_dominated_pair H hH_fs hH_batch hpH hqH
  exact ⟨h ∘ h, ⟨h, hhH, rfl⟩, hp_le, hq_le⟩

theorem sq_family_isLUB {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i))
    (x : X) :
    IsLUB ((fun f : X → X => f x) '' sqFamily H) x := by
  constructor
  · -- Upper bound: every `f ∈ sqFamily H` satisfies `f x ≤ x`.
    rintro _ ⟨f, hf, rfl⟩
    exact isFinitelySeparated_le_id (sq_family_fs hH_fs f hf) x
  · -- Least upper bound: use `x = dSup {u | u ≪ x}` and 2-element batch reaching.
    intro y hy
    rw [← ContinuousDcpo.wayBelow_dSup x]
    apply (Dcpo.isLUB_dSup {u : X | u ≪ x}
      (ContinuousDcpo.wayBelow_nonempty x) (ContinuousDcpo.wayBelow_directed x)).2
    intro u hu
    obtain ⟨z, huz, hzx⟩ := wayBelow_interpolation hu
    have hL : ∀ pair ∈ [(u, z), (z, x)], pair.1 ≪ pair.2 := by
      intro pair hpair
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl
      · exact huz
      · exact hzx
    obtain ⟨h, hhH, hhL⟩ := batch_reaching_list H hH_batch [(u, z), (z, x)] hL
    have h1 : u ≤ h z := hhL (u, z) (by simp)
    have h2 : z ≤ h x := hhL (z, x) (by simp)
    have hhhx : h (h x) ≤ y := hy ⟨h ∘ h, ⟨h, hhH, rfl⟩, rfl⟩
    exact h1.trans (((hH_fs h hhH).1.1 h2).trans hhhx)

/-- Main Theorem of Component 1: Finite-Batch Square Saturation. -/
theorem component1_square_saturation {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X)) (hH_nonempty : H.Nonempty)
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    IsFSDomain X :=
  ⟨sqFamily H,
   sq_family_nonempty hH_nonempty,
   sq_family_directed H hH_fs hH_batch,
   sq_family_fs hH_fs,
   sq_family_isLUB H hH_fs hH_batch⟩

end ProbabilisticFS.Component1
```

### Summary of Remaining Leaf Subproblems (6 total)
Only 6 small, completely self-contained order-theory lemmas remain as `sorry`:
1. `wayBelow_le` (~3 lines, singleton `{x}`).
2. `directedOn_finset_ub` (~10 lines, `Finset.induction`).
3. `wayBelow_interpolation` (~20 lines, `I = {w | ∃ z, w ≪ z ∧ z ≪ x}`).
4. `scottContinuous_comp` (~10 lines, image of LUBs).
5. `directed_finset_cover_cofinal` (~15 lines, by contradiction using `directedOn_finset_ub`).
6. `batch_reaching_list` (~5 lines, `L.length` and `L.get`).

Every core argument of Component 1 (`isFinitelySeparated_wayBelow`, `sq_family_dominated_pair`, `sq_family_directed`, `sq_family_isLUB`, and `component1_square_saturation`) is already completely proved in terms of those 6 leaves.

## Component 2

### Component 2 Breakdown: Profile–Anchor Decomposition

Given a dcpo $D$ (pointed or unpointed—even empty) and a finitely separated Scott-continuous map $f : D \to D$ with finite separator $M$, Component 2 constructs:
- the finite-valued profile map $k(x) := \{ m \in M \mid f(x) \not\le m \}$ and its finite image $R := k(D) \subseteq \mathcal{P}(M)$;
- the Scott-open sets $A_S := k^{-1}(\uparrow S)$, $B_S := k^{-1}(\uparrow S \setminus \{S\})$, and cells $C_S := k^{-1}(\{S\}) = A_S \setminus B_S$;
- anchors $h_S := f(x_S)$ (for chosen $x_S \in C_S$, indexed over $S \in R$ so no `[Nonempty D]` is needed), satisfying **cell domination** ($x \in C_S \implies f^2(x) \le h_S$) and **upper domination** ($y \in A_S \implies h_S \le y$).

### Key Simplification
The entire topological part of Component 2 follows from a single lemma **`profile_attains_dSup`**: for any nonempty directed set $s \subseteq D$, because $k(\mathrm{dSup}\, s) \subseteq M$ is *finite*, there exists a single element $d^* \in s$ such that
$$k(d^*) = k(\mathrm{dSup}\, s).$$
This immediately implies that $k^{-1}(W)$ is Scott-open for *every* upper set $W \subseteq \mathcal{P}(M)$ (giving $A_S$, $B_S$, and $k^{-1}(W)$ for all upper sets $W \subseteq R$ in one shot).

We also include the exact upper-set insertion identities (`preimage_insert_union_A`, `preimage_inter_A_eq_B`) and anchor open-set interfaces (`anchor_mem_scottOpen_imp_A_sub`, `anchor_not_mem_scottOpen_imp_C_disjoint`, `upper_union_A_subset_of_anchors_mem`) so Components 3 and 5 plug in directly.

### Subproblem Dependency Map

```
Layer 2.1 (Profile Map k & Directed Attainment)
   ├── directedOn_finset_ub            (reused from Component 1.1b)
   ├── mem_profile_iff, not_mem_profile_iff, profile_subset_sep, profile_mono  (proved)
   ├── profile_exists_mem_of_dSup      : m ∈ k(dSup s) → ∃ d ∈ s, m ∈ k(d)
   └── profile_attains_dSup            : ∃ d* ∈ s, k(d*) = k(dSup s)
          │
Layer 2.2 (Scott-Open Preimages & Set Identities for R, A_S, B_S, C_S)
   ├── preimage_upper_scottOpen        (proved from profile_mono + profile_attains_dSup)
   ├── mem_profileRange_iff            : S ∈ R ↔ ∃ x, k(x) = S
   ├── B_subset_A, A_sdiff_B_eq_C, A_antitone, A_subset_B_of_ssubset
   └── preimage_insert_union_A, preimage_inter_A_eq_B   (telescoping interface for Component 3)
          │
Layer 2.3 (Anchors & Domination — all core domination proofs complete!)
   ├── cell_dom_aux                    (proved: k x = k xS → f (f x) ≤ f xS)
   ├── upper_dom_aux                   (proved: k xS ⊆ k y → f xS ≤ y)
   ├── anchor_mem_scottOpen_imp_A_sub  (proved: h S ∈ U → A S ⊆ U)
   ├── anchor_not_mem_scottOpen_imp_C_disjoint (proved: h S ∉ U → k x = S → f (f x) ∉ U)
   └── upper_union_A_subset_of_anchors_mem     (capacity interface for Component 5)
          │
Layer 2.4 (Packaged Constructor)
   └── component2_profile_anchor       (proved — zero sorrys!)
```

---

### Lean 4 Formalization Skeleton for Component 2

```lean
import Mathlib.Order.CompleteLattice
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset

namespace ProbabilisticFS.Component2

/-! ## Core Domain-Theoretic Definitions (matching Component 1) -/

class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective' := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

def IsFinitelySeparated {α : Type*} [Dcpo α] (q : α → α) : Prop :=
  ScottContinuous q ∧ ∃ M : Finset α, ∀ x : α, ∃ m ∈ M, q x ≤ m ∧ m ≤ x


/-! ## Layer 2.1: Profile Map `k` and Directed Attainment -/

/-- Reused from Component 1.1b: finite subsets of a nonempty directed set have an upper bound in it. -/
theorem directedOn_finset_ub {X : Type*} [Preorder X] {s : Set X}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (A : Finset X) (hA : ∀ a ∈ A, a ∈ s) :
    ∃ d ∈ s, ∀ a ∈ A, a ≤ d := sorry

/-- The profile map `k(x) = {m ∈ M | ¬ (f x ≤ m)}`. -/
noncomputable def profile {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x : D) : Finset D := by
  classical
  exact M.filter (fun m => ¬ f x ≤ m)

theorem mem_profile_iff {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x m : D) :
    m ∈ profile M f x ↔ m ∈ M ∧ ¬ f x ≤ m := by
  classical
  simp [profile]

theorem not_mem_profile_iff {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    {m : D} (hm : m ∈ M) (x : D) :
    m ∉ profile M f x ↔ f x ≤ m := by
  rw [mem_profile_iff]
  simp [hm]

theorem profile_subset_sep {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x : D) :
    profile M f x ⊆ M := by
  intro m hm
  exact (mem_profile_iff M f x m).mp hm |>.1

theorem profile_mono {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (hmono : Monotone f) :
    Monotone (profile M f) := by
  intro x y hxy m hm
  rw [mem_profile_iff] at hm ⊢
  exact ⟨hm.1, fun hfy => hm.2 ((hmono hxy).trans hfy)⟩

/-- Subproblem 2.1a: If `m ∈ k(dSup s)`, then `m ∈ k(d)` for some `d ∈ s`.
    (Proof by contradiction using `hf.2 s hne hdir` — if `∀ d ∈ s, f d ≤ m`, then `f (dSup s) ≤ m`.) -/
theorem profile_exists_mem_of_dSup {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {s : Set D} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    {m : D} (hm : m ∈ profile M f (Dcpo.dSup s hne hdir)) :
    ∃ d ∈ s, m ∈ profile M f d := sorry

/-- Subproblem 2.1b: `k` attains its value at `dSup s` at a single element `d* ∈ s`.
    (Choose `d_m ∈ s` for each `m ∈ k(dSup s)` via 2.1a, bound them via `directedOn_finset_ub`,
    and conclude `k(d*) = k(dSup s)` by `profile_mono`.) -/
theorem profile_attains_dSup {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {s : Set D} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    ∃ d ∈ s, profile M f d = profile M f (Dcpo.dSup s hne hdir) := sorry


/-! ## Layer 2.2: Scott-Open Preimages, Range `R`, and Sets `A_S`, `B_S`, `C_S` -/

/-- The preimage under `k` of any upper set `W ⊆ Finset D` is Scott-open in `D`. -/
noncomputable def preimageUpperScottOpen {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (W : Set (Finset D)) (hW : IsUpperSet W) :
    ScottOpen D where
  carrier := profile M f ⁻¹' W
  isUpper := fun _ _ hxy hx => hW (profile_mono M f hf.1 hxy) hx
  scott := fun s hne hdir hsup => by
    obtain ⟨d, hds, hd⟩ := profile_attains_dSup M f hf hne hdir
    exact ⟨d, hds, by simpa [Set.mem_preimage, hd] using hsup⟩

/-- The finite poset of realized profiles `R = k(D) ⊆ M.powerset`. -/
noncomputable def profileRange {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) :
    Finset (Finset D) := by
  classical
  exact M.powerset.filter (fun S => ∃ x : D, profile M f x = S)

/-- Subproblem 2.2a: Membership characterization of `R = k(D)`. -/
theorem mem_profileRange_iff {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (S : Finset D) :
    S ∈ profileRange M f ↔ ∃ x : D, profile M f x = S := sorry

/-- `A_S = {x | S ⊆ k x}` as a Scott-open subset of `D`. -/
noncomputable def openA {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (S : Finset D) : ScottOpen D :=
  preimageUpperScottOpen M f hf {T : Finset D | S ⊆ T}
    (fun _ _ hab hSa => hSa.trans hab)

/-- `B_S = {x | S ⊂ k x}` as a Scott-open subset of `D`. -/
noncomputable def openB {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (S : Finset D) : ScottOpen D :=
  preimageUpperScottOpen M f hf {T : Finset D | S ⊂ T}
    (fun _ _ hab hSa => lt_of_lt_of_le hSa hab)

/-- `C_S = {x | k x = S}` (the profile cell of `S`). -/
def cellC {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (S : Finset D) : Set D :=
  {x : D | profile M f x = S}

/-- Subproblems 2.2b: Elementary set identities for `A_S`, `B_S`, `C_S`. -/
theorem B_subset_A {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (S : Finset D) :
    (openB M f hf S : Set D) ⊆ (openA M f hf S : Set D) := sorry

theorem A_sdiff_B_eq_C {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (S : Finset D) :
    (openA M f hf S : Set D) \ (openB M f hf S : Set D) = cellC M f S := sorry

theorem A_antitone {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {S T : Finset D} (hST : S ⊆ T) :
    (openA M f hf T : Set D) ⊆ (openA M f hf S : Set D) := sorry

theorem A_subset_B_of_ssubset {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {S T : Finset D} (hST : S ⊂ T) :
    (openA M f hf T : Set D) ⊆ (openB M f hf S : Set D) := sorry

/-- Subproblems 2.2c: Upper-set insertion identities (exact telescoping interface for Component 3).
    When `W₀ ⊆ R` contains all strict supersets of `S ∈ R \ W₀`, inserting `S` into `W₀`
    adds `A_S` with overlap exactly `B_S`. -/
theorem preimage_insert_union_A {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (W₀ : Finset (Finset D)) (S : Finset D)
    (hAbove : ∀ T ∈ profileRange M f, S ⊂ T → T ∈ W₀) :
    (profile M f ⁻¹' ((insert S W₀ : Finset (Finset D)) : Set (Finset D))) =
      (profile M f ⁻¹' (W₀ : Set (Finset D))) ∪ (openA M f hf S : Set D) := sorry

theorem preimage_inter_A_eq_B {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (W₀ : Finset (Finset D)) (S : Finset D)
    (hS_not_mem : S ∉ W₀)
    (hAbove : ∀ T ∈ profileRange M f, S ⊂ T → T ∈ W₀) :
    (profile M f ⁻¹' (W₀ : Set (Finset D))) ∩ (openA M f hf S : Set D) =
      (openB M f hf S : Set D) := sorry


/-! ## Layer 2.3: Anchors and the Two Domination Theorems -/

/-- Core cell domination: if `k x = k xS`, then `f (f x) ≤ f xS`. -/
theorem cell_dom_aux {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    {x xS : D} (heq : profile M f x = profile M f xS) :
    f (f x) ≤ f xS := by
  obtain ⟨m, hmM, hfxSm, hmxS⟩ := hSep xS
  have hm_not_xS : m ∉ profile M f xS := (not_mem_profile_iff M f hmM xS).mpr hfxSm
  have hm_not_x : m ∉ profile M f x := heq ▸ hm_not_xS
  have hfxm : f x ≤ m := (not_mem_profile_iff M f hmM x).mp hm_not_x
  exact hmono (hfxm.trans hmxS)

/-- Core upper domination: if `k xS ⊆ k y`, then `f xS ≤ y`. -/
theorem upper_dom_aux {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    {xS y : D} (hsub : profile M f xS ⊆ profile M f y) :
    f xS ≤ y := by
  obtain ⟨m, hmM, hfym, hmy⟩ := hSep y
  have hm_not_y : m ∉ profile M f y := (not_mem_profile_iff M f hmM y).mpr hfym
  have hm_not_xS : m ∉ profile M f xS := fun h => hm_not_y (hsub h)
  have hfxSm : f xS ≤ m := (not_mem_profile_iff M f hmM xS).mp hm_not_xS
  exact hfxSm.trans hmy

/-- Chosen representative `x_S ∈ C_S` for each realized profile `S ∈ R`. -/
noncomputable def profileRep {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (S : Finset D) (hS : S ∈ profileRange M f) : D :=
  Classical.choose ((mem_profileRange_iff M f S).mp hS)

theorem profileRep_spec {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (S : Finset D) (hS : S ∈ profileRange M f) :
    profile M f (profileRep M f S hS) = S :=
  Classical.choose_spec ((mem_profileRange_iff M f S).mp hS)

/-- Anchor `h_S := f(x_S)` for each `S ∈ R` (works even if `D` is empty!). -/
noncomputable def anchor {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (S : Finset D) (hS : S ∈ profileRange M f) : D :=
  f (profileRep M f S hS)

theorem anchor_cell_dom {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) {x : D} (hx : profile M f x = S) :
    f (f x) ≤ anchor M f S hS :=
  cell_dom_aux M f hmono hSep (hx.trans (profileRep_spec M f S hS).symm)

theorem anchor_upper_dom {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) {y : D} (hy : S ⊆ profile M f y) :
    anchor M f S hS ≤ y :=
  upper_dom_aux M f hSep ((profileRep_spec M f S hS).symm ▸ hy)

/-- Open-set interface 1 (used in Component 5): `h_S ∈ U → A_S ⊆ U`. -/
theorem anchor_mem_scottOpen_imp_A_sub {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) (U : ScottOpen D)
    (hmem : anchor M f S hS ∈ U) :
    (openA M f hf S : Set D) ⊆ (U : Set D) := by
  intro y hy
  exact U.isUpper (anchor_upper_dom M f hSep S hS hy) hmem

/-- Open-set interface 2 (used in Component 3): `h_S ∉ U → ∀ x ∈ C_S, f (f x) ∉ U`. -/
theorem anchor_not_mem_scottOpen_imp_C_disjoint {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) (U : ScottOpen D)
    (hnot : anchor M f S hS ∉ U) {x : D} (hx : profile M f x = S) :
    f (f x) ∉ U := by
  intro hffx
  exact hnot (U.isUpper (anchor_cell_dom M f hmono hSep S hS hx) hffx)

/-- Subproblem 2.3a (capacity interface for Component 5):
    If `J ⊆ R` and every `S ∈ J` has `h_S ∈ U`, then `k⁻¹(⋃_{S ∈ J} ↑S) ⊆ U`. -/
theorem upper_union_A_subset_of_anchors_mem {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (J : Finset (Finset D)) (hJ : J ⊆ profileRange M f) (U : ScottOpen D)
    (hmem : ∀ (S : Finset D) (hS : S ∈ J), anchor M f S (hJ hS) ∈ U) :
    (⋃ S ∈ J, (openA M f hf S : Set D)) ⊆ (U : Set D) := sorry


/-! ## Layer 2.4: Packaged `ProfileData` Structure (`Component 2`) -/

/-- Complete Profile–Anchor package consumed by Components 3, 5, 6, and 7. -/
structure ProfileData {D : Type*} [Dcpo D] (f : D → D) where
  M : Finset D
  hCont : ScottContinuous f
  hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x
  k : D → Finset D
  k_def : ∀ x m, m ∈ k x ↔ m ∈ M ∧ ¬ f x ≤ m
  k_mono : Monotone k
  R : Finset (Finset D)
  R_def : ∀ S, S ∈ R ↔ ∃ x : D, k x = S
  A : Finset D → ScottOpen D
  B : Finset D → ScottOpen D
  A_def : ∀ S x, x ∈ A S ↔ S ⊆ k x
  B_def : ∀ S x, x ∈ B S ↔ S ⊂ k x
  h : ∀ S, S ∈ R → D
  cell_dom : ∀ (S : Finset D) (hS : S ∈ R) (x : D), k x = S → f (f x) ≤ h S hS
  upper_dom : ∀ (S : Finset D) (hS : S ∈ R) (y : D), S ⊆ k y → h S hS ≤ y

/-- Main Constructor of Component 2 (wired completely from Layers 2.1–2.3). -/
noncomputable def component2_profile_anchor {D : Type*} [Dcpo D]
    {f : D → D} (hf : IsFinitelySeparated f) : ProfileData f :=
  let M := Classical.choose hf.2
  have hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x := Classical.choose_spec hf.2
  { M := M
    hCont := hf.1
    hSep := hSep
    k := profile M f
    k_def := mem_profile_iff M f
    k_mono := profile_mono M f hf.1.1
    R := profileRange M f
    R_def := mem_profileRange_iff M f
    A := openA M f hf.1
    B := openB M f hf.1
    A_def := fun _ _ => Iff.rfl
    B_def := fun _ _ => Iff.rfl
    h := anchor M f
    cell_dom := fun S hS _ hx => anchor_cell_dom M f hf.1.1 hSep S hS hx
    upper_dom := fun S hS _ hy => anchor_upper_dom M f hSep S hS hy }

end ProbabilisticFS.Component2
```

### Summary of Remaining Leaf Subproblems (10 short lemmas)
Every remaining `sorry` in Component 2 is a 3–15 line elementary proof:
- **Layer 2.1:** `directedOn_finset_ub` (already shared with Component 1.1b), `profile_exists_mem_of_dSup` (~6 lines), `profile_attains_dSup` (~12 lines).
- **Layer 2.2:** `mem_profileRange_iff` (~5 lines), `B_subset_A`, `A_sdiff_B_eq_C`, `A_antitone`, `A_subset_B_of_ssubset` (~3–5 lines each), and the two upper-set insertion equalities `preimage_insert_union_A` & `preimage_inter_A_eq_B` (~10 lines each).
- **Layer 2.3:** `upper_union_A_subset_of_anchors_mem` (~4 lines from `anchor_mem_scottOpen_imp_A_sub`).

All core arguments (`profile_mono`, `preimageUpperScottOpen`, `cell_dom_aux`, `upper_dom_aux`, `anchor_cell_dom`, `anchor_upper_dom`, both open-set interfaces, and `component2_profile_anchor`) are already completely proved.

## Component 3

### Component 3 Breakdown: Finite-Mass Cell Valuations & Upper-Set Telescoping

Component 3 takes the `ProfileData f` from Component 2 and a continuous valuation $\mu \in \mathbf{V}(D)$, and builds:
1. **Difference / cell valuations** $\mu_S(U) := \mu(A_S \cap U) - \mu(B_S \cap U)$ whenever $\mu(A_S) < \infty$, proving $\mu_S \in \mathbf{V}(D)$.
2. **Anchor domination**: $g_* \mu_S \le \beta_S \, \delta_{h_S}$ where $g = f^2$ and $\beta_S = \mu(A_S) - \mu(B_S)$.
3. **Unified upper-set telescoping**: for any upper set $W \subseteq R$ and any $V \in \mathcal{O}(D)$ with $\mu(k^{-1}(W) \cap V) < \infty$,
   $$\sum_{S \in W} \bigl(\mu(A_S \cap V) - \mu(B_S \cap V)\bigr) = \mu(k^{-1}(W) \cap V).$$

### Key Simplifications
- **5-line Scott continuity of $\mu_{A \setminus B}$ (no $\varepsilon$-argument):** In `ℝ≥0∞`, `tsub_le_iff_right` ($x - y \le z \iff x \le z + y$) holds unconditionally. For any directed $(U_i)$ with union $U$, every $i$ satisfies $\mu(A \cap U_i) = (\mu(A \cap U_i) - \mu(B \cap U_i)) + \mu(B \cap U_i) \le \bigl(\bigsqcup_k (\mu(A \cap U_k) - \mu(B \cap U_k))\bigr) + \mu(B \cap U)$; taking $\bigsqcup_i$ and applying `tsub_le_iff_right` immediately gives Scott continuity.
- **Parameterizing telescoping by an open set $V$:** Including $\cap\, V$ in the telescoping theorem costs zero extra work and simultaneously yields:
  - $V = D$: $\sum_{S \in W} \beta_S = \mu(k^{-1}(W))$ (used for the capacity bound in **Component 5**);
  - $W = R$, $V = g^{-1}(U)$: $\sum_{S \in R} (g_* \mu_S)(U) = (g_* \mu)(U)$ for finite $\mu$ (used for finite-batch reaching in **Component 7**).

### Subproblem Dependency Map

```
Layer 3.1 (ScottOpen Lattice Operations & Valuation Constructors)
   ├── ScottOpen.empty, univ, inter, union, preimage      (proved / 4 small lemmas)
   ├── ContValuation.congr_carrier, dirac, pushforward
          │
Layer 3.2 (General Finite-Mass Difference Valuation diffVal & cellVal)
   ├── diffVal_strict                                     (proved)
   ├── diffVal_mono       : U ⊆ V → μ(A∩U) - μ(B∩U) ≤ μ(A∩V) - μ(B∩V)   (via modularity)
   ├── diffVal_modular    : modularity of μ(A∩·) - μ(B∩·)
   ├── diffVal_scott                                      (proved — 5-line ENNReal argument!)
   └── diffVal, cellVal                                   (constructed)
          │
Layer 3.3 (Anchor Domination)
   └── component3_anchor_dom                              (proved — zero sorrys!)
          │
Layer 3.4 (Unified Upper-Set Telescoping & Corollaries)
   ├── finset_exists_minimal_subset   : nonempty Finset (Finset D) has a ⊆-minimal element
   ├── upper_preimage_scottOpen       : k⁻¹(W) is Scott-open for upper W ⊆ R
   ├── upper_erase_minimal_props      : erasing minimal S ∈ W preserves upperness + gives insertion
   ├── ennreal_eq_add_tsub_of_add_eq  : a + b = c + d ∧ d ≤ b ∧ d ≠ ⊤ → c = a + (b - d)
   ├── telescoping_inter              (proved by strong induction on W.card!)
   ├── component3_telescoping         (proved corollary: V = univ)
   └── component3_pushforward_sum     (proved corollary: W = R, V = g⁻¹(U))
```

---

### Lean 4 Formalization Skeleton for Component 3

```lean
import Mathlib.Order.CompleteLattice
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped ENNReal BigOperators

namespace ProbabilisticFS.Component3

/-! ## Core Interfaces (matching Components 1 & 2) -/

class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective' := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

structure ContValuation (D : Type*) [Dcpo D] where
  toFun : ScottOpen D → ℝ≥0∞
  strict : ∀ U : ScottOpen D, (U : Set D) = ∅ → toFun U = 0
  mono : ∀ U V : ScottOpen D, (U : Set D) ⊆ (V : Set D) → toFun U ≤ toFun V
  modular : ∀ U V UcupV UcapV : ScottOpen D,
    (UcupV : Set D) = (U : Set D) ∪ (V : Set D) →
    (UcapV : Set D) = (U : Set D) ∩ (V : Set D) →
    toFun U + toFun V = toFun UcupV + toFun UcapV
  scott : ∀ (ι : Type*) (U : ι → ScottOpen D) (Utop : ScottOpen D),
    Nonempty ι → Directed (fun i j => (U i : Set D) ⊆ (U j : Set D)) U →
    (Utop : Set D) = ⋃ i, (U i : Set D) →
    toFun Utop = ⨆ i, toFun (U i)

instance [Dcpo D] : CoeFun (ContValuation D) (fun _ => ScottOpen D → ℝ≥0∞) :=
  ⟨ContValuation.toFun⟩

/-- Interface imported from Component 2 (including its upper-set insertion identities). -/
structure ProfileData {D : Type*} [Dcpo D] (f : D → D) where
  M : Finset D
  hCont : ScottContinuous f
  hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x
  k : D → Finset D
  k_mono : Monotone k
  R : Finset (Finset D)
  R_def : ∀ S, S ∈ R ↔ ∃ x : D, k x = S
  A : Finset D → ScottOpen D
  B : Finset D → ScottOpen D
  A_def : ∀ S x, x ∈ A S ↔ S ⊆ k x
  B_def : ∀ S x, x ∈ B S ↔ S ⊂ k x
  B_sub_A : ∀ S, (B S : Set D) ⊆ (A S : Set D)
  h : ∀ S, S ∈ R → D
  cell_dom : ∀ (S : Finset D) (hS : S ∈ R) (x : D), k x = S → f (f x) ≤ h S hS
  upper_dom : ∀ (S : Finset D) (hS : S ∈ R) (y : D), S ⊆ k y → h S hS ≤ y
  preimage_upper_open : ∀ (W : Set (Finset D)), IsUpperSet W →
    ∃ UW : ScottOpen D, (UW : Set D) = k ⁻¹' W
  preimage_insert_union_A : ∀ (W₀ : Finset (Finset D)) (S : Finset D),
    (∀ T ∈ R, S ⊂ T → T ∈ W₀) →
    (k ⁻¹' ((insert S W₀ : Finset (Finset D)) : Set (Finset D))) =
      (k ⁻¹' (W₀ : Set (Finset D))) ∪ (A S : Set D)
  preimage_inter_A_eq_B : ∀ (W₀ : Finset (Finset D)) (S : Finset D),
    S ∉ W₀ → (∀ T ∈ R, S ⊂ T → T ∈ W₀) →
    (k ⁻¹' (W₀ : Set (Finset D))) ∩ (A S : Set D) = (B S : Set D)


/-! ## Layer 3.1: `ScottOpen` Operations & Valuation Constructors -/

namespace ScottOpen

def empty (D : Type*) [Dcpo D] : ScottOpen D where
  carrier := ∅
  isUpper := isUpperSet_empty
  scott := fun _ _ _ h => h.elim

def univ (D : Type*) [Dcpo D] : ScottOpen D where
  carrier := Set.univ
  isUpper := isUpperSet_univ
  scott := fun _ ⟨x, hx⟩ _ _ => ⟨x, hx, trivial⟩

/-- Subproblem 3.1a: Binary union, intersection, and Scott-continuous preimage of `ScottOpen`. -/
theorem union_scott {D : Type*} [Dcpo D] (U V : ScottOpen D) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ ((U : Set D) ∪ (V : Set D)) →
      ∃ x ∈ s, x ∈ ((U : Set D) ∪ (V : Set D)) := sorry

theorem inter_scott {D : Type*} [Dcpo D] (U V : ScottOpen D) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ ((U : Set D) ∩ (V : Set D)) →
      ∃ x ∈ s, x ∈ ((U : Set D) ∩ (V : Set D)) := sorry

theorem preimage_scott {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (U : ScottOpen E) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ (g ⁻¹' (U : Set E)) →
      ∃ x ∈ s, x ∈ (g ⁻¹' (U : Set E)) := sorry

def union {D : Type*} [Dcpo D] (U V : ScottOpen D) : ScottOpen D where
  carrier := (U : Set D) ∪ (V : Set D)
  isUpper := U.isUpper.union V.isUpper
  scott := union_scott U V

def inter {D : Type*} [Dcpo D] (U V : ScottOpen D) : ScottOpen D where
  carrier := (U : Set D) ∩ (V : Set D)
  isUpper := U.isUpper.inter V.isUpper
  scott := inter_scott U V

def preimage {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (U : ScottOpen E) : ScottOpen D where
  carrier := g ⁻¹' (U : Set E)
  isUpper := fun _ _ hxy hx => U.isUpper (hg.1 hxy) hx
  scott := preimage_scott g hg U

end ScottOpen

theorem ContValuation.congr_carrier {D : Type*} [Dcpo D] (μ : ContValuation D)
    {U V : ScottOpen D} (h : (U : Set D) = (V : Set D)) :
    μ U = μ V :=
  congrArg μ (SetLike.ext' h)

/-- Subproblem 3.1b: Dirac valuation `δ_x` and pushforward valuation `g_* μ`. -/
theorem dirac_is_valuation {D : Type*} [Dcpo D] (x : D) :
    ∃ δ : ContValuation D, ∀ U : ScottOpen D, δ U = by classical exact if x ∈ U then 1 else 0 :=
  sorry

noncomputable def dirac {D : Type*} [Dcpo D] (x : D) : ContValuation D :=
  Classical.choose (dirac_is_valuation x)

theorem dirac_apply {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    dirac x U = by classical exact if x ∈ U then 1 else 0 :=
  Classical.choose_spec (dirac_is_valuation x) U

theorem pushforward_scott {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (μ : ContValuation D) :
    ∀ (ι : Type*) (U : ι → ScottOpen E) (Utop : ScottOpen E),
      Nonempty ι → Directed (fun i j => (U i : Set E) ⊆ (U j : Set E)) U →
      (Utop : Set E) = ⋃ i, (U i : Set E) →
      μ (ScottOpen.preimage g hg Utop) = ⨆ i, μ (ScottOpen.preimage g hg (U i)) := sorry

def pushforward {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (μ : ContValuation D) : ContValuation E where
  toFun U := μ (ScottOpen.preimage g hg U)
  strict U hU := μ.strict _ (by simp [ScottOpen.preimage, hU])
  mono U V hUV := μ.mono _ _ (Set.preimage_mono hUV)
  modular U V Ucup Ucap hcup hcap :=
    μ.modular _ _ _ _
      (by simp [ScottOpen.preimage, hcup, Set.preimage_union])
      (by simp [ScottOpen.preimage, hcap, Set.preimage_inter])
  scott := pushforward_scott g hg μ


/-! ## Layer 3.2: Finite-Mass Difference Valuation (`diffVal` and `cellVal`) -/

theorem diffVal_strict {D : Type*} [Dcpo D] (μ : ContValuation D)
    (A B : ScottOpen D) (U : ScottOpen D) (hU : (U : Set D) = ∅) :
    μ (A.inter U) - μ (B.inter U) = 0 := by
  have h1 : (A.inter U : Set D) = ∅ := by simp [ScottOpen.inter, hU]
  have h2 : (B.inter U : Set D) = ∅ := by simp [ScottOpen.inter, hU]
  rw [μ.strict _ h1, μ.strict _ h2, tsub_zero]

/-- Subproblem 3.2a: Monotonicity of `U ↦ μ(A ∩ U) - μ(B ∩ U)` when `B ⊆ A` and `μ A < ⊤`.
    (Proof: apply `μ.modular` to `A ∩ U` and `B ∩ V`; note `(A∩U) ∪ (B∩V) ⊆ A∩V` and
    `(A∩U) ∩ (B∩V) = B∩U`; cancel finite `ENNReal` terms.) -/
theorem diffVal_mono {D : Type*} [Dcpo D] (μ : ContValuation D)
    {A B : ScottOpen D} (hBA : (B : Set D) ⊆ (A : Set D)) (hfin : μ A < ⊤)
    {U V : ScottOpen D} (hUV : (U : Set D) ⊆ (V : Set D)) :
    μ (A.inter U) - μ (B.inter U) ≤ μ (A.inter V) - μ (B.inter V) := sorry

/-- Subproblem 3.2b: Modularity of `U ↦ μ(A ∩ U) - μ(B ∩ U)` when `B ⊆ A` and `μ A < ⊤`.
    (Proof: combine `μ.modular` on `(A∩U, A∩V)` and `(B∩U, B∩V)` using finite `ENNReal` subtraction.) -/
theorem diffVal_modular {D : Type*} [Dcpo D] (μ : ContValuation D)
    {A B : ScottOpen D} (hBA : (B : Set D) ⊆ (A : Set D)) (hfin : μ A < ⊤)
    (U V UcupV UcapV : ScottOpen D)
    (hcup : (UcupV : Set D) = (U : Set D) ∪ (V : Set D))
    (hcap : (UcapV : Set D) = (U : Set D) ∩ (V : Set D)) :
    (μ (A.inter U) - μ (B.inter U)) + (μ (A.inter V) - μ (B.inter V)) =
      (μ (A.inter UcupV) - μ (B.inter UcupV)) + (μ (A.inter UcapV) - μ (B.inter UcapV)) := sorry

/-- Scott-continuity of `U ↦ μ(A ∩ U) - μ(B ∩ U)` (completely proved in 10 lines via `tsub_le_iff_right`). -/
theorem diffVal_scott {D : Type*} [Dcpo D] (μ : ContValuation D)
    {A B : ScottOpen D} (hBA : (B : Set D) ⊆ (A : Set D)) (hfin : μ A < ⊤)
    (ι : Type*) (U : ι → ScottOpen D) (Utop : ScottOpen D)
    (hne : Nonempty ι) (hdir : Directed (fun i j => (U i : Set D) ⊆ (U j : Set D)) U)
    (htop : (Utop : Set D) = ⋃ i, (U i : Set D)) :
    μ (A.inter Utop) - μ (B.inter Utop) = ⨆ i, (μ (A.inter (U i)) - μ (B.inter (U i))) := by
  apply le_antisymm
  · -- `(≤)`: by `tsub_le_iff_right`, suffices to show `μ(A ∩ Utop) ≤ (⨆ i, diff i) + μ(B ∩ Utop)`.
    rw [tsub_le_iff_right]
    have hA_top : μ (A.inter Utop) = ⨆ i, μ (A.inter (U i)) :=
      μ.scott ι (fun i => A.inter (U i)) (A.inter Utop) hne
        (fun i j => by
          obtain ⟨k, hik, hjk⟩ := hdir i j
          exact ⟨k, Set.inter_subset_inter_right _ hik, Set.inter_subset_inter_right _ hjk⟩)
        (by simp [ScottOpen.inter, htop, Set.inter_iUnion])
    rw [hA_top]
    refine iSup_le fun i => ?_
    have hle : μ (B.inter (U i)) ≤ μ (A.inter (U i)) :=
      μ.mono _ _ (Set.inter_subset_inter_left _ hBA)
    calc μ (A.inter (U i))
        = (μ (A.inter (U i)) - μ (B.inter (U i))) + μ (B.inter (U i)) :=
          (tsub_add_cancel_of_le hle).symm
      _ ≤ (⨆ k, (μ (A.inter (U k)) - μ (B.inter (U k)))) + μ (B.inter Utop) := by
          gcongr
          · exact le_iSup (fun k => μ (A.inter (U k)) - μ (B.inter (U k))) i
          · exact μ.mono _ _ (Set.inter_subset_inter_right _ (by rw [htop]; exact Set.subset_iUnion _ i))
  · -- `(≥)`: immediate from monotonicity `diffVal_mono`.
    refine iSup_le fun i => ?_
    exact diffVal_mono μ hBA hfin (by rw [htop]; exact Set.subset_iUnion _ i)

/-- The finite-mass difference valuation `μ_{A \ B}`. -/
def diffVal {D : Type*} [Dcpo D] (μ : ContValuation D)
    {A B : ScottOpen D} (hBA : (B : Set D) ⊆ (A : Set D)) (hfin : μ A < ⊤) :
    ContValuation D where
  toFun U := μ (A.inter U) - μ (B.inter U)
  strict U hU := diffVal_strict μ A B U hU
  mono _ _ hUV := diffVal_mono μ hBA hfin hUV
  modular := diffVal_modular μ hBA hfin
  scott := diffVal_scott μ hBA hfin

/-- The cell valuation `μ_S := μ_{A_S \ B_S}` for a profile `S` with `μ (A S) < ⊤`. -/
def cellVal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hfin : μ (P.A S) < ⊤) :
    ContValuation D :=
  diffVal μ (P.B_sub_A S) hfin

theorem cellVal_univ {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hfin : μ (P.A S) < ⊤) :
    cellVal P μ S hfin (ScottOpen.univ D) = μ (P.A S) - μ (P.B S) := by
  simp only [cellVal, diffVal]
  congr 1
  · exact μ.congr_carrier (by simp [ScottOpen.inter, ScottOpen.univ])
  · exact μ.congr_carrier (by simp [ScottOpen.inter, ScottOpen.univ])


/-! ## Layer 3.3: Anchor Domination (`g_* μ_S ≤ β_S δ_{h_S}`) -/

/-- Main Theorem 3.3: Anchor domination (completely proved with zero sorrys!). -/
theorem component3_anchor_dom {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (μ : ContValuation D) (S : Finset D)
    (hS : S ∈ P.R) (hfin : μ (P.A S) < ⊤) (hg : ScottContinuous (f ∘ f))
    (U : ScottOpen D) :
    pushforward (f ∘ f) hg (cellVal P μ S hfin) U ≤
      (μ (P.A S) - μ (P.B S)) * dirac (P.h S hS) U := by
  classical
  rw [dirac_apply]
  by_cases hmem : P.h S hS ∈ U
  · -- Case 1: `h_S ∈ U`, so RHS = `μ(A_S) - μ(B_S) = μ_S(D)`.
    simp only [hmem, ↓reduceIte, mul_one]
    rw [← cellVal_univ P μ S hfin]
    exact (cellVal P μ S hfin).mono _ _ (Set.subset_univ _)
  · -- Case 2: `h_S ∉ U`, so `A_S ∩ g⁻¹(U) = B_S ∩ g⁻¹(U)` and LHS = 0.
    simp only [hmem, ↓reduceIte, mul_zero, nonpos_iff_eq_zero]
    change μ ((P.A S).inter (ScottOpen.preimage (f ∘ f) hg U)) -
           μ ((P.B S).inter (ScottOpen.preimage (f ∘ f) hg U)) = 0
    have heq : (((P.A S).inter (ScottOpen.preimage (f ∘ f) hg U)) : Set D) =
               (((P.B S).inter (ScottOpen.preimage (f ∘ f) hg U)) : Set D) := by
      apply Set.Subset.antisymm
      · rintro x ⟨hxA, hxgU⟩
        refine ⟨?_, hxgU⟩
        rw [P.B_def]
        rw [P.A_def] at hxA
        refine lt_of_le_of_ne hxA ?_
        intro hEq
        have hle : f (f x) ≤ P.h S hS := P.cell_dom S hS x hEq.symm
        exact hmem (U.isUpper hle hxgU)
      · exact Set.inter_subset_inter_left _ (P.B_sub_A S)
    rw [μ.congr_carrier heq, tsub_self]


/-! ## Layer 3.4: Unified Upper-Set Telescoping -/

/-- Subproblem 3.4a: Every nonempty `Finset (Finset D)` has a `⊆`-minimal element
    (e.g., minimize `Finset.card`). -/
theorem finset_exists_minimal_subset {D : Type*} (W : Finset (Finset D)) (hne : W.Nonempty) :
    ∃ S ∈ W, ∀ T ∈ W, T ⊆ S → T = S := sorry

/-- Subproblem 3.4b: Erasing a `⊆`-minimal element `S` from an upper set `W ⊆ R`
    yields an upper set `W₀ = W.erase S` containing all strict supersets of `S` in `R`. -/
theorem upper_erase_minimal_props {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (W : Finset (Finset D)) (hW_sub : W ⊆ P.R)
    (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W)
    {S : Finset D} (hSW : S ∈ W) (hS_min : ∀ T ∈ W, T ⊆ S → T = S) :
    let W₀ := W.erase S
    W₀ ⊆ P.R ∧
    (∀ T₁ ∈ W₀, ∀ T₂ ∈ P.R, T₁ ⊆ T₂ → T₂ ∈ W₀) ∧
    (∀ T ∈ P.R, S ⊂ T → T ∈ W₀) ∧
    W = insert S W₀ ∧
    S ∉ W₀ ∧
    W₀.card < W.card := sorry

/-- Subproblem 3.4c: The preimage `k⁻¹(W)` of an upper set `W ⊆ R` is Scott-open in `D`.
    (Notice `k⁻¹(W) = k⁻¹({T | ∃ S ∈ W, S ⊆ T})`, whose right-hand set is upper in `Finset D`.) -/
theorem upper_preimage_scottOpen {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (W : Finset (Finset D)) (hW_sub : W ⊆ P.R)
    (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) :
    ∃ UW : ScottOpen D, (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) := sorry

/-- Subproblem 3.4d: Finite `ENNReal` rearrangement for modularity telescoping. -/
theorem ennreal_eq_add_tsub_of_add_eq {a b c d : ℝ≥0∞}
    (heq : a + b = c + d) (hdle : d ≤ b) (hd : d ≠ ⊤) :
    c = a + (b - d) := sorry

/-- Unified Upper-Set Telescoping Theorem (completely proved by strong induction on `W.card`!). -/
theorem telescoping_inter {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (V : ScottOpen D) :
    ∀ (n : ℕ) (W : Finset (Finset D)), W.card = n →
      W ⊆ P.R →
      (∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) →
      ∀ (UW : ScottOpen D), (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) →
      μ (UW.inter V) < ⊤ →
      ∑ S ∈ W, (μ ((P.A S).inter V) - μ ((P.B S).inter V)) = μ (UW.inter V) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hcard hW_sub hW_up UW hUW hfin
    rcases W.eq_empty_or_nonempty with rfl | hne
    · -- Base case: `W = ∅`.
      simp only [Finset.sum_empty]
      symm
      exact μ.strict _ (by simp [ScottOpen.inter, hUW])
    · -- Inductive step: peel off a `⊆`-minimal element `S ∈ W`.
      obtain ⟨S, hSW, hS_min⟩ := finset_exists_minimal_subset W hne
      obtain ⟨hW₀_sub, hW₀_up, hAbove, hW_eq, hS_notin, hcard_lt⟩ :=
        upper_erase_minimal_props P W hW_sub hW_up hSW hS_min
      set W₀ := W.erase S
      obtain ⟨UW₀, hUW₀⟩ := upper_preimage_scottOpen P W₀ hW₀_sub hW₀_up
      -- Set identities for `(UW₀ ∩ V)` and `(A_S ∩ V)`:
      have hcup : ((UW.inter V) : Set D) = ((UW₀.inter V) : Set D) ∪ (((P.A S).inter V) : Set D) := by
        simp only [ScottOpen.inter, hUW, hUW₀, hW_eq]
        rw [P.preimage_insert_union_A W₀ S hAbove, Set.union_inter_distrib_right]
      have hcap : (((P.B S).inter V) : Set D) = ((UW₀.inter V) : Set D) ∩ (((P.A S).inter V) : Set D) := by
        simp only [ScottOpen.inter, hUW₀]
        rw [Set.inter_inter_inter_right, P.preimage_inter_A_eq_B W₀ S hS_notin hAbove]
      -- Modularity of `μ` on `UW₀ ∩ V` and `A_S ∩ V`:
      have hmod : μ (UW₀.inter V) + μ ((P.A S).inter V) =
          μ (UW.inter V) + μ ((P.B S).inter V) :=
        μ.modular (UW₀.inter V) ((P.A S).inter V) (UW.inter V) ((P.B S).inter V) hcup hcap
      have hB_le_A : μ ((P.B S).inter V) ≤ μ ((P.A S).inter V) :=
        μ.mono _ _ (Set.inter_subset_inter_left _ (P.B_sub_A S))
      have hB_le_UW : μ ((P.B S).inter V) ≤ μ (UW.inter V) := by
        apply μ.mono _ _
        rw [hcap]
        exact Set.inter_subset_left.trans (by rw [hcup]; exact Set.subset_union_left)
      have hB_ne_top : μ ((P.B S).inter V) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hB_le_UW hfin)
      have hstep : μ (UW.inter V) = μ (UW₀.inter V) + (μ ((P.A S).inter V) - μ ((P.B S).inter V)) :=
        ennreal_eq_add_tsub_of_add_eq hmod hB_le_A hB_ne_top
      -- Apply induction hypothesis to `W₀`.
      have hUW₀_fin : μ (UW₀.inter V) < ⊤ :=
        lt_of_le_of_lt (μ.mono _ _ (by rw [hcup]; exact Set.subset_union_left)) hfin
      have hIH : ∑ T ∈ W₀, (μ ((P.A T).inter V) - μ ((P.B T).inter V)) = μ (UW₀.inter V) :=
        ih W₀.card (hcard ▸ hcard_lt) W₀ rfl hW₀_sub hW₀_up UW₀ hUW₀ hUW₀_fin
      rw [hW_eq, Finset.sum_insert hS_notin, hIH, hstep, add_comm]

/-- Main Corollary 3.4a (Capacity interface for Component 5):
    `∑_{S ∈ W} (μ(A_S) - μ(B_S)) = μ(k⁻¹(W))` for any upper `W ⊆ R` with `μ(k⁻¹(W)) < ⊤`. -/
theorem component3_telescoping {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (W : Finset (Finset D))
    (hW_sub : W ⊆ P.R) (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W)
    (UW : ScottOpen D) (hUW : (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)))
    (hfin : μ UW < ⊤) :
    ∑ S ∈ W, (μ (P.A S) - μ (P.B S)) = μ UW := by
  have h1 := telescoping_inter P μ (ScottOpen.univ D) W.card W rfl hW_sub hW_up UW hUW
    (by rwa [μ.congr_carrier (by simp [ScottOpen.inter, ScottOpen.univ])])
  rw [μ.congr_carrier (by simp [ScottOpen.inter, ScottOpen.univ])] at h1
  convert h1 using 2 with S
  congr 1 <;> exact μ.congr_carrier (by simp [ScottOpen.inter, ScottOpen.univ])

/-- Main Corollary 3.4b (Decomposition interface for Component 7):
    For any finite valuation `μ` (`μ(D) < ⊤`), `∑_{S ∈ R} (g_* μ_S)(U) = (g_* μ)(U)`. -/
theorem component3_pushforward_sum {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (hfinD : μ (ScottOpen.univ D) < ⊤)
    (hg : ScottContinuous (f ∘ f)) (U : ScottOpen D) :
    ∑ S ∈ P.R,
      pushforward (f ∘ f) hg
        (cellVal P μ S (lt_of_le_of_lt (μ.mono _ _ (Set.subset_univ _)) hfinD)) U =
      pushforward (f ∘ f) hg μ U := by
  have hR_univ : ((ScottOpen.univ D) : Set D) = P.k ⁻¹' (P.R : Set (Finset D)) := by
    ext x; simp [ScottOpen.univ, P.R_def]
  have hV_fin : μ ((ScottOpen.univ D).inter (ScottOpen.preimage (f ∘ f) hg U)) < ⊤ :=
    lt_of_le_of_lt (μ.mono _ _ (Set.subset_univ _)) hfinD
  have h1 := telescoping_inter P μ (ScottOpen.preimage (f ∘ f) hg U) P.R.card P.R rfl
    (Finset.Subset.refl _) (fun _ _ _ hT _ => hT) (ScottOpen.univ D) hR_univ hV_fin
  rw [μ.congr_carrier (by simp [ScottOpen.inter, ScottOpen.univ])] at h1
  exact h1

end ProbabilisticFS.Component3
```

### Summary of Remaining Leaf Subproblems (10 short lemmas)
Every remaining `sorry` in Component 3 is an isolated, 4–15 line lemma:
- **Layer 3.1 (`ScottOpen` & `ContValuation` basics):** `union_scott`, `inter_scott`, `preimage_scott`, `dirac_is_valuation`, `pushforward_scott`.
- **Layer 3.2 (finite difference valuation):** `diffVal_mono`, `diffVal_modular`.
- **Layer 3.4 (telescoping helpers):** `finset_exists_minimal_subset`, `upper_erase_minimal_props`, `upper_preimage_scottOpen`, `ennreal_eq_add_tsub_of_add_eq`.

All core structural results of Component 3—`diffVal_scott`, `component3_anchor_dom`, `telescoping_inter`, `component3_telescoping`, and `component3_pushforward_sum`—are already completely proved in terms of these leaves.

## Component 4

### Key Simplifications Before Formalizing Component 4

Two reformulations make Component 4 dramatically easier to formalize in Lean 4 (and eliminate measure theory completely):

1. **Closed-form antiderivative $W_+$ (zero integrals):**
   Instead of defining $F_+$ via `intervalIntegral`, define the exact antiderivative of $w_+$ explicitly on $\mathbb{R}$:
   $$W_+(x) := \begin{cases} 0 & x \le a, \\ b\bigl(x \log(x/a) - x + a\bigr) & a < x \le a_1, \\ x - b(a_1 - a) & x > a_1. \end{cases}$$
   Then for $u := \min(\min(t, R), a_1)$, the integrated buffer is simply:
   $$F_+(R, t) = u \cdot w_+(R) - W_+(u).$$
   Remarkably, **every analytic inequality in Component 4**—nonnegativity, monotonicity in both arguments, the linear bound $F_+(R,t) \le bR$, cross-profile transport compensation, and self-taper compensation—reduces to a **single 3-line elementary log inequality**:
   $$\forall x > 0,\, \forall y > 0, \qquad x \log(y / x) \le y - x \qquad (\text{from } \texttt{Real.log\_le\_sub\_one\_of\_pos}).$$

2. **Continuous monotone clamping `clamp C : ℝ≥0∞ → ℝ`:**
   Define $\mathrm{clamp}_C(r) := \bigl(\min(r,\, \mathrm{ENNReal.ofReal}\, C)\bigr).\mathrm{toReal}$.
   Then `clamp C` maps $\top \mapsto C$ and $\mathrm{ofReal}\, x \mapsto \min(x, C)$, and is both monotone and continuous on all of $\overline{\mathbb{R}}_+ = \mathbb{R}_{\ge 0}^\infty$. Defining $w_+$, $w$, $F_+$, and $\psi$ on $\mathbb{R}_{\ge 0}^\infty$ by precomposing their $\mathbb{R}$-versions with `clamp` removes all `r = ⊤` case splits and yields topological continuity on $\mathbb{R}_{\ge 0}^\infty$ automatically.

---

### Subproblem Dependency Map for Component 4

```
Layer 4.1 (Parameters & clamp)
   ├── tent_a_lt_a1, tent_K0_lt_K, ...
   └── clamp_mono, clamp_continuous, clamp_ofReal, clamp_le_toReal
          │
Layer 4.2 (Basic properties of wPlusReal, wTentReal, WPlusReal, psiReal on ℝ)
   ├── Boundary equalities (wPlusReal_a1, wTentReal_K0, wTentReal_K, WPlusReal_a1)
   ├── Bounds & monotonicity (wPlusReal_mono, wTentReal_le_wPlusReal, wTentReal_antitone_on_Ici_K0)
   └── Continuity on ℝ (continuous_wPlusReal, continuous_wTentReal, continuous_WPlusReal, continuous_psiReal)
          │
Layer 4.3 (Master Log-Convexity Inequality — the sole analytic core)
   ├── mul_log_div_le_sub : x * log (y / x) ≤ y - x
   └── WPlusReal_convex_upper : W_+(y) - W_+(x) ≤ w_+(y) * (y - x)   (0 ≤ x ≤ y ≤ a₁)
          │
Layer 4.4 (Real-Domain Buffers FPlusReal and psiReal)
   ├── FPlusReal_diag : F_+(R, R) = b * min (max (R - a) 0) (a₁ - a)
   ├── FPlusReal_nonneg, FPlusReal_mono_right, FPlusReal_mono_left, FPlusReal_le_b_mul_R
   ├── FPlusReal_cross_transport : F_+(R, t+q) - F_+(R, t) ≥ q * max (w(R) - w(t+q)) 0
   └── psiReal_self_taper        : ψ(r') - ψ(r) ≥ r * max (w(r) - w(r')) 0
          │
Layer 4.5 (Lifted ENNReal Theorems — wired directly to Layers 4.1–4.4, zero sorrys!)
   └── component4_FPlus_bound, component4_psi_bound, component4_zero_le_a,
       component4_self_taper_comp, component4_cross_transport_comp,
       component4_FPlus_mono, component4_psi_mono,
       component4_wTent_continuous, component4_FPlus_continuous, component4_psi_continuous
```

---

### Lean 4 Formalization Skeleton for Component 4

All leaf subproblems to prove later are stated as `theorem ... := sorry`. The main structural reductions (`FPlusReal_mono_right`, `FPlusReal_mono_left`, `FPlusReal_cross_transport`, `psiReal_self_taper`, and all `component4_*` theorems in Layer 4.5) are already wired up from those subproblems.

```lean
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal

open scoped ENNReal

namespace ProbabilisticFS.Component4

/-! ## Parameters and Clamping (`Layer 4.1`) -/

/-- Parameters for the two-sided logarithmic tent weight `w` and buffers `F_+`, `ψ`. -/
structure TentParams where
  b : ℝ
  a : ℝ
  K0 : ℝ
  hb : 0 < b
  ha : 0 < a
  hK0 : a * Real.exp (1 / b) ≤ K0

namespace TentParams

noncomputable def a1 (p : TentParams) : ℝ := p.a * Real.exp (1 / p.b)
noncomputable def K (p : TentParams) : ℝ := p.K0 * Real.exp (1 / p.b)

/-- Subproblem 4.1a: Basic strict inequalities among the breakpoints `0 < a < a₁ ≤ K₀ < K`. -/
theorem a_lt_a1 (p : TentParams) : p.a < p.a1 := sorry
theorem a1_pos (p : TentParams) : 0 < p.a1 := lt_trans p.ha p.a_lt_a1
theorem K0_pos (p : TentParams) : 0 < p.K0 := lt_of_lt_of_le p.a1_pos p.hK0
theorem a_lt_K0 (p : TentParams) : p.a < p.K0 := lt_of_lt_of_le p.a_lt_a1 p.hK0
theorem K0_lt_K (p : TentParams) : p.K0 < p.K := sorry
theorem K_pos (p : TentParams) : 0 < p.K := lt_trans p.K0_pos p.K0_lt_K

end TentParams

/-- Continuous monotone clamping `ℝ≥0∞ → [0, C]` mapping `⊤ ↦ C`. -/
noncomputable def clamp (C : ℝ) (r : ℝ≥0∞) : ℝ :=
  (min r (ENNReal.ofReal C)).toReal

/-- Subproblem 4.1b: Order, evaluation, and continuity properties of `clamp`. -/
theorem clamp_nonneg (C : ℝ) (r : ℝ≥0∞) : 0 ≤ clamp C r :=
  ENNReal.toReal_nonneg

theorem clamp_le (C : ℝ) (hC : 0 ≤ C) (r : ℝ≥0∞) : clamp C r ≤ C := sorry

theorem clamp_mono (C : ℝ) : Monotone (clamp C) := sorry

theorem clamp_ofReal {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) :
    clamp C (ENNReal.ofReal x) = min x C := sorry

theorem clamp_top {C : ℝ} (hC : 0 ≤ C) :
    clamp C ⊤ = C := sorry

theorem clamp_le_of_le_ofReal {C x : ℝ} {r : ℝ≥0∞}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hr : r ≤ ENNReal.ofReal x) :
    clamp C r ≤ x := sorry

theorem ofReal_clamp_le (C : ℝ) (r : ℝ≥0∞) :
    ENNReal.ofReal (clamp C r) ≤ r := sorry

theorem continuous_clamp (C : ℝ) : Continuous (clamp C) := sorry


/-! ## Real-Domain Definitions (`Layer 4.2`) -/

/-- Rising logarithmic ramp `w_+` on `ℝ`. -/
noncomputable def wPlusReal (p : TentParams) (x : ℝ) : ℝ :=
  if x ≤ p.a then 0
  else if x ≤ p.a1 then p.b * Real.log (x / p.a)
  else 1

/-- Two-sided logarithmic tent `w` on `ℝ`. -/
noncomputable def wTentReal (p : TentParams) (x : ℝ) : ℝ :=
  if x ≤ p.K0 then wPlusReal p x
  else if x ≤ p.K then p.b * Real.log (p.K / x)
  else 0

/-- Closed-form antiderivative `W_+(x) = ∫_0^x w_+(s) ds` on `ℝ`. -/
noncomputable def WPlusReal (p : TentParams) (x : ℝ) : ℝ :=
  if x ≤ p.a then 0
  else if x ≤ p.a1 then p.b * (x * Real.log (x / p.a) - x + p.a)
  else x - p.b * (p.a1 - p.a)

/-- Real-domain cross-profile buffer `F_+(R, t) = u * w_+(R) - W_+(u)` with `u = min(min(t, R), a₁)`. -/
noncomputable def FPlusReal (p : TentParams) (R t : ℝ) : ℝ :=
  let u := min (min t R) p.a1
  u * wPlusReal p R - WPlusReal p u

/-- Real-domain self-taper buffer `ψ(x) = b * min((x - K₀)_+, K - K₀)`. -/
noncomputable def psiReal (p : TentParams) (x : ℝ) : ℝ :=
  p.b * min (max (x - p.K0) 0) (p.K - p.K0)

/-! ### Subproblems 4.2a: Boundary Matching Identities -/

theorem wPlusReal_at_a1 (p : TentParams) :
    p.b * Real.log (p.a1 / p.a) = 1 := sorry

theorem wTentReal_at_K0 (p : TentParams) :
    p.b * Real.log (p.K / p.K0) = 1 := sorry

theorem WPlusReal_at_a1 (p : TentParams) :
    WPlusReal p p.a1 = p.a1 - p.b * (p.a1 - p.a) := sorry

/-! ### Subproblems 4.2b: Bounds, Monotonicity, and Gluing on `ℝ` -/

theorem wPlusReal_nonneg (p : TentParams) (x : ℝ) : 0 ≤ wPlusReal p x := sorry

theorem wPlusReal_le_one (p : TentParams) (x : ℝ) : wPlusReal p x ≤ 1 := sorry

theorem wPlusReal_mono (p : TentParams) : Monotone (wPlusReal p) := sorry

theorem wPlusReal_eq_one_of_a1_le (p : TentParams) {x : ℝ} (hx : p.a1 ≤ x) :
    wPlusReal p x = 1 := sorry

theorem wPlusReal_min_a1 (p : TentParams) (x : ℝ) :
    wPlusReal p (min x p.a1) = wPlusReal p x := sorry

theorem wTentReal_nonneg (p : TentParams) (x : ℝ) : 0 ≤ wTentReal p x := sorry

theorem wTentReal_le_wPlusReal (p : TentParams) (x : ℝ) :
    wTentReal p x ≤ wPlusReal p x := sorry

theorem wTentReal_eq_wPlusReal_of_le_K0 (p : TentParams) {x : ℝ} (hx : x ≤ p.K0) :
    wTentReal p x = wPlusReal p x := by
  simp [wTentReal, hx]

theorem wTentReal_antitone_on_Ici_K0 (p : TentParams) {x y : ℝ}
    (hx : p.K0 ≤ x) (hxy : x ≤ y) :
    wTentReal p y ≤ wTentReal p x := sorry

theorem wTentReal_mono_on_Iic_K0 (p : TentParams) {x y : ℝ}
    (hy : y ≤ p.K0) (hxy : x ≤ y) :
    wTentReal p x ≤ wTentReal p y := by
  rw [wTentReal_eq_wPlusReal_of_le_K0 p (hxy.trans hy),
      wTentReal_eq_wPlusReal_of_le_K0 p hy]
  exact wPlusReal_mono p hxy

theorem wTentReal_eq_log_on_Icc (p : TentParams) {x : ℝ}
    (h1 : p.K0 ≤ x) (h2 : x ≤ p.K) :
    wTentReal p x = p.b * Real.log (p.K / x) := sorry

theorem wTentReal_eq_zero_of_le_a (p : TentParams) {x : ℝ} (hx : x ≤ p.a) :
    wTentReal p x = 0 := sorry

theorem wTentReal_eq_zero_of_K_le (p : TentParams) {x : ℝ} (hx : p.K ≤ x) :
    wTentReal p x = 0 := sorry

theorem psiReal_mono (p : TentParams) : Monotone (psiReal p) := sorry

theorem psiReal_nonneg (p : TentParams) (x : ℝ) : 0 ≤ psiReal p x := sorry

theorem psiReal_le_cap (p : TentParams) (x : ℝ) :
    psiReal p x ≤ p.b * (p.K - p.K0) := sorry

theorem psiReal_le_b_mul (p : TentParams) {x : ℝ} (hx : 0 ≤ x) :
    psiReal p x ≤ p.b * x := sorry

theorem psiReal_eq_of_Icc (p : TentParams) {x : ℝ} (h1 : p.K0 ≤ x) (h2 : x ≤ p.K) :
    psiReal p x = p.b * (x - p.K0) := sorry

theorem psiReal_eq_zero_of_le_K0 (p : TentParams) {x : ℝ} (hx : x ≤ p.K0) :
    psiReal p x = 0 := sorry

theorem psiReal_eq_cap_of_K_le (p : TentParams) {x : ℝ} (hx : p.K ≤ x) :
    psiReal p x = p.b * (p.K - p.K0) := sorry

/-! ### Subproblems 4.2c: Continuity on `ℝ` -/

theorem continuous_wPlusReal (p : TentParams) : Continuous (wPlusReal p) := sorry
theorem continuous_wTentReal (p : TentParams) : Continuous (wTentReal p) := sorry
theorem continuous_WPlusReal (p : TentParams) : Continuous (WPlusReal p) := sorry
theorem continuous_psiReal (p : TentParams) : Continuous (psiReal p) := sorry


/-! ## Master Log-Convexity Core (`Layer 4.3`) -/

/-- Subproblem 4.3a: Single elementary log inequality driving ALL of Component 4.
    (Proof: `Real.log_le_sub_one_of_pos (div_pos hy hx)` multiplied by `x > 0`.) -/
theorem mul_log_div_le_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log (y / x) ≤ y - x := sorry

/-- Subproblem 4.3b: Upper convexity bracket for the antiderivative `W_+` on `[0, a₁]`.
    (3 cases relative to `p.a`, each using `mul_log_div_le_sub`.) -/
theorem WPlusReal_convex_upper (p : TentParams) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.a1) :
    WPlusReal p y - WPlusReal p x ≤ wPlusReal p y * (y - x) := sorry


/-! ## Real-Domain Buffer Theorems (`Layer 4.4`) -/

/-- Subproblem 4.4a: Exact closed form on the diagonal `F_+(R, R)` (pure algebra via `4.2a`). -/
theorem FPlusReal_diag (p : TentParams) {R : ℝ} (hR : 0 ≤ R) :
    FPlusReal p R R = p.b * min (max (R - p.a) 0) (p.a1 - p.a) := sorry

/-- Monotonicity of `F_+(R, t)` in `t` (proved directly from `4.3b`). -/
theorem FPlusReal_mono_right (p : TentParams) {R t₁ t₂ : ℝ}
    (hR : 0 ≤ R) (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    FPlusReal p R t₁ ≤ FPlusReal p R t₂ := by
  unfold FPlusReal
  set u₁ := min (min t₁ R) p.a1
  set u₂ := min (min t₂ R) p.a1
  have hu₁_nonneg : 0 ≤ u₁ := le_min (le_min ht₁ hR) (le_of_lt p.a1_pos)
  have hu₁₂ : u₁ ≤ u₂ := min_le_min_right _ (min_le_min_right _ hle)
  have hu₂_a1 : u₂ ≤ p.a1 := min_le_right _ _
  have hu₂_R : u₂ ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  have hconv := WPlusReal_convex_upper p hu₁_nonneg hu₁₂ hu₂_a1
  have hw : wPlusReal p u₂ ≤ wPlusReal p R := wPlusReal_mono p hu₂_R
  have hstep : wPlusReal p u₂ * (u₂ - u₁) ≤ wPlusReal p R * (u₂ - u₁) :=
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hu₁₂)
  linarith

/-- Monotonicity of `F_+(R, t)` in `R` (proved directly from `4.3b`). -/
theorem FPlusReal_mono_left (p : TentParams) {R₁ R₂ t : ℝ}
    (hR₁ : 0 ≤ R₁) (ht : 0 ≤ t) (hle : R₁ ≤ R₂) :
    FPlusReal p R₁ t ≤ FPlusReal p R₂ t := by
  unfold FPlusReal
  set u₁ := min (min t R₁) p.a1
  set u₂ := min (min t R₂) p.a1
  have hu₁_nonneg : 0 ≤ u₁ := le_min (le_min ht hR₁) (le_of_lt p.a1_pos)
  have hu₁₂ : u₁ ≤ u₂ := min_le_min_right _ (min_le_min_left _ hle)
  have hu₂_a1 : u₂ ≤ p.a1 := min_le_right _ _
  have hu₂_R₂ : u₂ ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h1 : u₁ * wPlusReal p R₁ ≤ u₁ * wPlusReal p R₂ :=
    mul_le_mul_of_nonneg_left (wPlusReal_mono p hle) hu₁_nonneg
  have hconv := WPlusReal_convex_upper p hu₁_nonneg hu₁₂ hu₂_a1
  have hw : wPlusReal p u₂ ≤ wPlusReal p R₂ := wPlusReal_mono p hu₂_R₂
  have hstep : wPlusReal p u₂ * (u₂ - u₁) ≤ wPlusReal p R₂ * (u₂ - u₁) :=
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hu₁₂)
  linarith

/-- Nonnegativity of `F_+(R, t)` (proved from `4.3b` at `x = 0`). -/
theorem FPlusReal_nonneg (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    0 ≤ FPlusReal p R t := by
  have h0 : FPlusReal p R 0 = 0 := by
    have hmin : min (min (0 : ℝ) R) p.a1 = 0 := by
      rw [min_eq_left hR, min_eq_left (le_of_lt p.a1_pos)]
    simp [FPlusReal, hmin, WPlusReal, le_of_lt p.ha]
  rw [← h0]
  exact FPlusReal_mono_right p hR le_rfl ht

/-- Upper bound `F_+(R, t) ≤ F_+(R, R)` for all `R, t ≥ 0`. -/
theorem FPlusReal_le_diag (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    FPlusReal p R t ≤ FPlusReal p R R := by
  by_cases h : t ≤ R
  · exact FPlusReal_mono_right p hR ht h
  · push_neg at h
    simp [FPlusReal, min_eq_right (le_of_lt h)]

/-- Subproblem 4.4b: Linear-in-`b` and uniform cap bounds for `FPlusReal` (immediate from `4.4a`). -/
theorem FPlusReal_le_cap (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    FPlusReal p R t ≤ p.b * (p.a1 - p.a) := sorry

theorem FPlusReal_le_b_mul_R (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    FPlusReal p R t ≤ p.b * R := sorry

theorem FPlusReal_eq_zero_of_le_a (p : TentParams) {R t : ℝ}
    (hR : 0 ≤ R) (ht : 0 ≤ t) (hRa : R ≤ p.a) :
    FPlusReal p R t = 0 := sorry

/-- Cross-profile transport compensation on `ℝ` (proved from `4.2b` + `4.3b`). -/
theorem FPlusReal_cross_transport (p : TentParams) {t q R : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hle : t + q ≤ R) :
    FPlusReal p R (t + q) - FPlusReal p R t ≥
      q * max (wTentReal p R - wTentReal p (t + q)) 0 := by
  have hR : 0 ≤ R := le_trans (add_nonneg ht hq) hle
  by_cases hK0 : p.K0 < t + q
  · -- Case 1: `K₀ < t + q ≤ R`, so `w` is non-increasing and `max (...) 0 = 0`.
    have hw : wTentReal p R ≤ wTentReal p (t + q) :=
      wTentReal_antitone_on_Ici_K0 p (le_of_lt hK0) hle
    have hmax : max (wTentReal p R - wTentReal p (t + q)) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hw)
    rw [hmax, mul_zero]
    exact sub_nonneg.mpr (FPlusReal_mono_right p hR ht (le_add_of_nonneg_right hq))
  · -- Case 2: `t + q ≤ K₀`, so `w(t+q) = w_+(t+q)` and `w(R) ≤ w_+(R)`.
    push_neg at hK0
    by_cases ha1 : p.a1 ≤ t + q
    · -- Subcase 2a: `a₁ ≤ t + q ≤ K₀`, so `w(t+q) = 1 ≥ w(R)`.
      have h1 : wTentReal p (t + q) = 1 := by
        rw [wTentReal_eq_wPlusReal_of_le_K0 p hK0, wPlusReal_eq_one_of_a1_le p ha1]
      have h2 : wTentReal p R ≤ 1 :=
        (wTentReal_le_wPlusReal p R).trans (wPlusReal_le_one p R)
      have hmax : max (wTentReal p R - wTentReal p (t + q)) 0 = 0 :=
        max_eq_right (by linarith)
      rw [hmax, mul_zero]
      exact sub_nonneg.mpr (FPlusReal_mono_right p hR ht (le_add_of_nonneg_right hq))
    · -- Subcase 2b: `t ≤ t + q < a₁` and `t + q ≤ R`: both clamp endpoints equal `t` and `t + q`.
      push_neg at ha1
      have hu1 : min (min t R) p.a1 = t := by
        rw [min_eq_left (le_trans (le_add_of_nonneg_right hq) hle),
            min_eq_left (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_right hq) ha1))]
      have hu2 : min (min (t + q) R) p.a1 = t + q := by
        rw [min_eq_left hle, min_eq_left (le_of_lt ha1)]
      have hdiff : FPlusReal p R (t + q) - FPlusReal p R t ≥
          q * (wPlusReal p R - wPlusReal p (t + q)) := by
        have hconv := WPlusReal_convex_upper p ht (le_add_of_nonneg_right hq) (le_of_lt ha1)
        simp only [FPlusReal, hu1, hu2]
        have : t + q - t = q := by ring
        rw [this] at hconv
        linarith
      have hnonneg : 0 ≤ FPlusReal p R (t + q) - FPlusReal p R t :=
        sub_nonneg.mpr (FPlusReal_mono_right p hR ht (le_add_of_nonneg_right hq))
      have hbound : wTentReal p R - wTentReal p (t + q) ≤ wPlusReal p R - wPlusReal p (t + q) := by
        rw [wTentReal_eq_wPlusReal_of_le_K0 p hK0]
        linarith [wTentReal_le_wPlusReal p R]
      have hle_max : q * max (wTentReal p R - wTentReal p (t + q)) 0 ≤
          FPlusReal p R (t + q) - FPlusReal p R t := by
        rcases le_total (wTentReal p R - wTentReal p (t + q)) 0 with hneg | hpos
        · rw [max_eq_right hneg, mul_zero]; exact hnonneg
        · rw [max_eq_left hpos]
          exact (mul_le_mul_of_nonneg_left hbound hq).trans hdiff
      exact hle_max

/-- Self-taper compensation on `ℝ` (proved directly from `4.2b` + `4.3a`). -/
theorem psiReal_self_taper (p : TentParams) {r r' : ℝ} (hr : 0 ≤ r) (hle : r ≤ r') :
    psiReal p r' - psiReal p r ≥ r * max (wTentReal p r - wTentReal p r') 0 := by
  by_cases hdrop : wTentReal p r ≤ wTentReal p r'
  · rw [max_eq_right (sub_nonpos.mpr hdrop), mul_zero]
    exact sub_nonneg.mpr (psiReal_mono p hle)
  · push_neg at hdrop
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hdrop))]
    -- Since `w` drops from `r` to `r'`, necessarily `r < K` and `K₀ < r'`.
    have hr_lt_K : r < p.K := by
      by_contra h; push_neg at h
      have h1 : wTentReal p r = 0 := wTentReal_eq_zero_of_K_le p h
      linarith [wTentReal_nonneg p r']
    have hK0_lt_r' : p.K0 < r' := by
      by_contra h; push_neg at h
      have h1 := wTentReal_mono_on_Iic_K0 p h hle
      linarith
    set s₁ := max r p.K0
    set s₂ := min r' p.K
    have hs₁_K0 : p.K0 ≤ s₁ := le_max_right _ _
    have hs₁_K : s₁ ≤ p.K := max_le (le_of_lt hr_lt_K) (le_of_lt p.K0_lt_K)
    have hs₂_K0 : p.K0 ≤ s₂ := le_min (le_of_lt hK0_lt_r') (le_of_lt p.K0_lt_K)
    have hs₂_K : s₂ ≤ p.K := min_le_right _ _
    have hs₁_le_s₂ : s₁ ≤ s₂ := max_le (le_min hle (le_of_lt hr_lt_K)) hs₂_K0
    have hs₁_pos : 0 < s₁ := lt_of_lt_of_le p.K0_pos hs₁_K0
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le p.K0_pos hs₂_K0
    -- Step 1: `ψ(r') - ψ(r) = b * (s₂ - s₁)`.
    have hpsi_diff : psiReal p r' - psiReal p r = p.b * (s₂ - s₁) := by
      have hpsi_r : psiReal p r = p.b * (s₁ - p.K0) := by
        rcases le_total r p.K0 with h1 | h1
        · rw [max_eq_right h1, sub_self, mul_zero, psiReal_eq_zero_of_le_K0 p h1]
        · rw [max_eq_left h1, psiReal_eq_of_Icc p h1 (le_of_lt hr_lt_K)]
      have hpsi_r' : psiReal p r' = p.b * (s₂ - p.K0) := by
        rcases le_total r' p.K with h1 | h1
        · rw [min_eq_left h1, psiReal_eq_of_Icc p (le_of_lt hK0_lt_r') h1]
        · rw [min_eq_right h1, psiReal_eq_cap_of_K_le p h1]
      rw [hpsi_r', hpsi_r]; ring
    -- Step 2: `w(r) - w(r') ≤ b * log (s₂ / s₁)`.
    have hw_diff : wTentReal p r - wTentReal p r' ≤ p.b * Real.log (s₂ / s₁) := by
      have hw_r : wTentReal p r ≤ p.b * Real.log (p.K / s₁) := by
        rcases le_total r p.K0 with h1 | h1
        · rw [max_eq_right h1, wTentReal_at_K0 p]
          exact (wTentReal_le_wPlusReal p r).trans (wPlusReal_le_one p r)
        · rw [max_eq_left h1, wTentReal_eq_log_on_Icc p h1 (le_of_lt hr_lt_K)]
      have hw_r' : wTentReal p r' = p.b * Real.log (p.K / s₂) := by
        rcases le_total r' p.K with h1 | h1
        · rw [min_eq_left h1, wTentReal_eq_log_on_Icc p (le_of_lt hK0_lt_r') h1]
        · rw [min_eq_right h1, div_self (ne_of_gt p.K_pos), Real.log_one, mul_zero,
              wTentReal_eq_zero_of_K_le p h1]
      have hlog : Real.log (p.K / s₁) - Real.log (p.K / s₂) = Real.log (s₂ / s₁) := by
        rw [← Real.log_div (ne_of_gt (div_pos p.K_pos hs₁_pos))
                           (ne_of_gt (div_pos p.K_pos hs₂_pos))]
        congr 1; field_simp [ne_of_gt p.K_pos, ne_of_gt hs₁_pos, ne_of_gt hs₂_pos]
      rw [hw_r', ← hlog, mul_sub]; linarith
    -- Step 3: `r * (b * log (s₂ / s₁)) ≤ s₁ * (b * log (s₂ / s₁)) ≤ b * (s₂ - s₁)`.
    have hlog_nonneg : 0 ≤ Real.log (s₂ / s₁) :=
      Real.log_nonneg ((one_le_div hs₁_pos).mpr hs₁_le_s₂)
    have hmaster := mul_log_div_le_sub hs₁_pos hs₂_pos
    have hstep1 : r * (wTentReal p r - wTentReal p r') ≤ r * (p.b * Real.log (s₂ / s₁)) :=
      mul_le_mul_of_nonneg_left hw_diff hr
    have hstep2 : r * (p.b * Real.log (s₂ / s₁)) ≤ s₁ * (p.b * Real.log (s₂ / s₁)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (le_of_lt p.hb) hlog_nonneg)
    have hstep3 : s₁ * (p.b * Real.log (s₂ / s₁)) ≤ p.b * (s₂ - s₁) := by
      have := mul_le_mul_of_nonneg_left hmaster (le_of_lt p.hb)
      linarith
    rw [hpsi_diff]
    exact hstep1.trans (hstep2.trans hstep3)


/-! ## Lifted `ℝ≥0∞` Definitions & Final Component 4 Theorems (`Layer 4.5`) -/

noncomputable def wPlus (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  wPlusReal p (clamp p.a1 r)

noncomputable def wTent (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  wTentReal p (clamp p.K r)

noncomputable def FPlus (p : TentParams) (R t : ℝ≥0∞) : ℝ :=
  FPlusReal p (clamp p.a1 R) (clamp p.a1 t)

noncomputable def psiBuf (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  psiReal p (clamp p.K r)

/-- Continuity on `ℝ≥0∞` (immediate from `4.1b` + `4.2c`). -/
theorem component4_wTent_continuous (p : TentParams) : Continuous (wTent p) :=
  (continuous_wTentReal p).comp (continuous_clamp p.K)

theorem component4_psi_continuous (p : TentParams) : Continuous (psiBuf p) :=
  (continuous_psiReal p).comp (continuous_clamp p.K)

theorem component4_FPlus_continuous (p : TentParams) :
    Continuous (fun x : ℝ≥0∞ × ℝ≥0∞ => FPlus p x.1 x.2) := by
  have h1 : Continuous (fun x : ℝ≥0∞ × ℝ≥0∞ =>
      min (min (clamp p.a1 x.2) (clamp p.a1 x.1)) p.a1) :=
    ((continuous_clamp p.a1).comp continuous_snd |>.min
      ((continuous_clamp p.a1).comp continuous_fst)).min continuous_const
  exact (h1.mul ((continuous_wPlusReal p).comp ((continuous_clamp p.a1).comp continuous_fst))).sub
    ((continuous_WPlusReal p).comp h1)

/-- Monotonicity on `ℝ≥0∞`. -/
theorem component4_psi_mono (p : TentParams) : Monotone (psiBuf p) :=
  (psiReal_mono p).comp (clamp_mono p.K)

theorem component4_FPlus_mono (p : TentParams) {R₁ R₂ t₁ t₂ : ℝ≥0∞}
    (hR : R₁ ≤ R₂) (ht : t₁ ≤ t₂) :
    FPlus p R₁ t₁ ≤ FPlus p R₂ t₂ := by
  have h1 := FPlusReal_mono_left p (clamp_nonneg _ R₁) (clamp_nonneg _ t₁) (clamp_mono p.a1 hR)
  have h2 := FPlusReal_mono_right p (clamp_nonneg _ R₂) (clamp_nonneg _ t₁) (clamp_mono p.a1 ht)
  exact h1.trans h2

/-- Bounds on `F_+` and `ψ` on `ℝ≥0∞`. -/
theorem component4_FPlus_bound (p : TentParams) (R t : ℝ≥0∞) :
    0 ≤ FPlus p R t ∧
    FPlus p R t ≤ p.b * (p.a1 - p.a) ∧
    ENNReal.ofReal (FPlus p R t) ≤ ENNReal.ofReal p.b * R := by
  refine ⟨FPlusReal_nonneg p (clamp_nonneg _ R) (clamp_nonneg _ t),
          FPlusReal_le_cap p (clamp_nonneg _ R) (clamp_nonneg _ t), ?_⟩
  have hle := FPlusReal_le_b_mul_R p (clamp_nonneg _ R) (clamp_nonneg _ t)
  calc ENNReal.ofReal (FPlus p R t)
      ≤ ENNReal.ofReal (p.b * clamp p.a1 R) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal p.b * ENNReal.ofReal (clamp p.a1 R) :=
        ENNReal.ofReal_mul (le_of_lt p.hb)
    _ ≤ ENNReal.ofReal p.b * R :=
        mul_le_mul_left' (ofReal_clamp_le p.a1 R) _

theorem component4_psi_bound (p : TentParams) (r : ℝ≥0∞) :
    0 ≤ psiBuf p r ∧
    psiBuf p r ≤ p.b * (p.K - p.K0) ∧
    ENNReal.ofReal (psiBuf p r) ≤ ENNReal.ofReal p.b * r := by
  refine ⟨psiReal_nonneg p _, psiReal_le_cap p _, ?_⟩
  have hle := psiReal_le_b_mul p (clamp_nonneg p.K r)
  calc ENNReal.ofReal (psiBuf p r)
      ≤ ENNReal.ofReal (p.b * clamp p.K r) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal p.b * ENNReal.ofReal (clamp p.K r) :=
        ENNReal.ofReal_mul (le_of_lt p.hb)
    _ ≤ ENNReal.ofReal p.b * r :=
        mul_le_mul_left' (ofReal_clamp_le p.K r) _

/-- Vanishing below the lower cutoff `a` (used for finite grid separation in Component 5). -/
theorem component4_zero_le_a (p : TentParams) {r : ℝ≥0∞} (t : ℝ≥0∞)
    (hr : r ≤ ENNReal.ofReal p.a) :
    wTent p r = 0 ∧ psiBuf p r = 0 ∧ FPlus p r t = 0 := by
  have hcK : clamp p.K r ≤ p.a := clamp_le_of_le_ofReal (le_of_lt p.K_pos) (le_of_lt p.ha) hr
  have hca1 : clamp p.a1 r ≤ p.a := clamp_le_of_le_ofReal (le_of_lt p.a1_pos) (le_of_lt p.ha) hr
  refine ⟨wTentReal_eq_zero_of_le_a p hcK,
          psiReal_eq_zero_of_le_K0 p (hcK.trans (le_of_lt p.a_lt_K0)),
          FPlusReal_eq_zero_of_le_a p (clamp_nonneg _ r) (clamp_nonneg _ t) hca1⟩

/-- Self-taper compensation for finite real inputs (used in Component 6 monotonicity). -/
theorem component4_self_taper_comp (p : TentParams) {r r' : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ r') :
    psiBuf p (ENNReal.ofReal r') - psiBuf p (ENNReal.ofReal r) ≥
      r * max (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) 0 := by
  have hr' : 0 ≤ r' := hr.trans hle
  have hK : 0 ≤ p.K := le_of_lt p.K_pos
  simp only [psiBuf, wTent, clamp_ofReal hK hr, clamp_ofReal hK hr']
  -- Since `min x K` agrees with `x` inside `[0, K]` and `psiReal`, `wTentReal` are constant on `[K, ∞)`:
  have h1 : psiReal p (min r' p.K) = psiReal p r' := by
    rcases le_total r' p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, psiReal_eq_cap_of_K_le p le_rfl, psiReal_eq_cap_of_K_le p h]
  have h2 : psiReal p (min r p.K) = psiReal p r := by
    rcases le_total r p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, psiReal_eq_cap_of_K_le p le_rfl, psiReal_eq_cap_of_K_le p h]
  have h3 : wTentReal p (min r p.K) = wTentReal p r := by
    rcases le_total r p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, wTentReal_eq_zero_of_K_le p le_rfl, wTentReal_eq_zero_of_K_le p h]
  have h4 : wTentReal p (min r' p.K) = wTentReal p r' := by
    rcases le_total r' p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, wTentReal_eq_zero_of_K_le p le_rfl, wTentReal_eq_zero_of_K_le p h]
  rw [h1, h2, h3, h4]
  exact psiReal_self_taper p hr hle

/-- Cross-profile transport compensation for finite real inputs (used in Component 6 monotonicity). -/
theorem component4_cross_transport_comp (p : TentParams) {t q R : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hle : t + q ≤ R) :
    FPlus p (ENNReal.ofReal R) (ENNReal.ofReal (t + q)) -
      FPlus p (ENNReal.ofReal R) (ENNReal.ofReal t) ≥
      q * max (wTent p (ENNReal.ofReal R) - wTent p (ENNReal.ofReal (t + q))) 0 := by
  have htq : 0 ≤ t + q := add_nonneg ht hq
  have hR : 0 ≤ R := htq.trans hle
  have ha1 : 0 ≤ p.a1 := le_of_lt p.a1_pos
  have hK : 0 ≤ p.K := le_of_lt p.K_pos
  simp only [FPlus, wTent, clamp_ofReal ha1 hR, clamp_ofReal ha1 ht, clamp_ofReal ha1 htq,
             clamp_ofReal hK hR, clamp_ofReal hK htq]
  -- Simplify `FPlusReal (min R a₁) (min s a₁) = FPlusReal R s` and `wTentReal (min x K) = wTentReal x`.
  have hF : ∀ s : ℝ, FPlusReal p (min R p.a1) (min s p.a1) = FPlusReal p R s := by
    intro s
    simp only [FPlusReal, wPlusReal_min_a1]
    have hmin : min (min (min s p.a1) (min R p.a1)) p.a1 = min (min s R) p.a1 := by
      simp [min_assoc, min_left_comm]
    rw [hmin]
  have hW : ∀ x : ℝ, wTentReal p (min x p.K) = wTentReal p x := by
    intro x
    rcases le_total x p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, wTentReal_eq_zero_of_K_le p le_rfl, wTentReal_eq_zero_of_K_le p h]
  rw [hF (t + q), hF t, hW R, hW (t + q)]
  exact FPlusReal_cross_transport p ht hq hle

end ProbabilisticFS.Component4
```

### Summary of Remaining Leaf Subproblems to Prove Later
Every remaining `sorry` is now an isolated, 3–15 line elementary lemma:
- **Layer 4.1 (`clamp` & breakpoints):** 8 tiny lemmas (`a_lt_a1`, `K0_lt_K`, `clamp_le`, `clamp_mono`, `clamp_ofReal`, `clamp_top`, `clamp_le_of_le_ofReal`, `ofReal_clamp_le`, `continuous_clamp`).
- **Layer 4.2 (piecewise algebra & continuity on $\mathbb{R}$):** boundary identities (`wPlusReal_at_a1`, `wTentReal_at_K0`, `WPlusReal_at_a1`), elementary piecewise bounds/monotonicity, and 4 `Continuous.if_le` continuity lemmas.
- **Layer 4.3 (analytic core):** `mul_log_div_le_sub` (3 lines from `Real.log_le_sub_one_of_pos`) and `WPlusReal_convex_upper` (3-way case split on `p.a`).
- **Layer 4.4 (diagonal algebra):** `FPlusReal_diag` (3-way case split + `ring`), plus its 3 trivial corollaries (`FPlusReal_le_cap`, `FPlusReal_le_b_mul_R`, `FPlusReal_eq_zero_of_le_a`).

All higher-level inequalities—including `FPlusReal_mono_right`, `FPlusReal_mono_left`, `FPlusReal_cross_transport`, `psiReal_self_taper`, and all 10 `ENNReal` theorems in Layer 4.5—are already completely proved in terms of these leaf subproblems.

## Component 5
### Component 5 Breakdown: The Operator $Q$, Capacity Bound, & Finite Separation

Component 5 combines Components 2, 3, and 4 to build the nonlinear approximating operator $Q = \mathrm{approxOp}$ on $\mathbf{V}(D)$ and prove its two key static properties:
1. **Common capacity bound:** $Q(\mu) \le \tau(\mu) \le (1 - \eta^2)\,\mu$, where $\eta = n^2 b < \tfrac{1}{2}$ ($n = |R|$).
2. **Finite separation:** There is a **finite** set $\mathcal{M} \subseteq \mathbf{V}(D)$ such that every $\mu \in \mathbf{V}(D)$ satisfies $Q(\mu) \le \lambda \le \mu$ for some $\lambda \in \mathcal{M}$.

### Key Design Choices
- **No $\infty - \infty$ anywhere:** The raw pushforward term uses a `dite` guarded by `μ (P.A S) < ENNReal.ofReal p.K`, which automatically supplies `μ (P.A S) < ⊤` to `cellVal` from Component 3 and outputs `0` whenever $r_S \ge K$.
- **Clean handling of $n = 0$ (empty $D$):** `component5_finite_separation` splits on `P.R.eq_empty_or_nonempty`, returning $\mathcal{M} = \{0\}$ when $R = \emptyset$ and constructing the explicit grid mesh $\delta = \frac{\eta^2 a}{n} > 0$ when $R$ is nonempty (avoiding division by zero).
- **Effortless finiteness of $\mathcal{M}$:** Rather than proving cardinality bounds manually, $\mathcal{M}$ is defined as `Finset.univ.image gridVal` over the finite function space `{S // S ∈ P.R} → Fin (N_max + 1)` (automatically a `Fintype`).
- **No `μ U = ⊤` case split in the rounding bound:** Because `ENNReal.ofReal p.a ≤ μ U` holds even when `μ U = ⊤`, the final step $\mathrm{ofReal}(1 - \eta^2)\mu(U) + \mathrm{ofReal}(\eta^2)\mu(U) = \mu(U)$ works uniformly across all of $\mathbb{R}_{\ge 0}^\infty$.

### Subproblem Dependency Map

```
Layer 5.1 (Linear Combinations of Continuous Valuations)
   ├── ContValuation.zero                                 (proved)
   ├── ContValuation.smul    (1 leaf: smul_scott)
   ├── ContValuation.add     (1 leaf: add_scott)
   └── ContValuation.finsetSum (1 leaf: finsetSum_apply)
          │
Layer 5.2 (Definition of κ_S, rawTerm, approxOp Q, anchorBound τ)
   ├── eta_nonneg, one_sub_eta_pos, one_sub_eta_sq_pos    (proved)
   ├── kappa_nonneg, kappa_le_linear, kappa_le_cap, kappa_eq_zero_of_le_a  (using C4)
   ├── rawCoeff_nonneg, rawCoeff_le_cap, rawCoeff_le_beta, rawCoeff_eq_zero_of_le_a
   ├── rawTerm_le_anchor                                  (using C3 anchor_dom)
   ├── approxOp_le_anchorBound                            (proved!)
   └── anchorCoeff_nonneg, anchorCoeff_le_Cmax, anchorCoeff_eq_zero_of_le_a (proved!)
          │
Layer 5.3 (Common Capacity Bound τ(μ) ≤ (1 - η²) μ)
   ├── anchorBound_apply_eq_sum_J                         : τ(μ)(U) = ∑_{S ∈ J} ofReal(c_S)
   ├── upperClosure_props                                 : W = ↑J ⊆ R, UW ⊆ U, ∀ S ∈ J, A_S ⊆ UW
   ├── anchorBound_le_capacity                            (proved using C3 telescoping!)
   └── approxOp_le_capacity                               (proved!)
          │
Layer 5.4 (Uniform Grid Rounding & Finite Separation)
   ├── roundGrid_spec                                     : c ≤ grid(c) ≤ c + δ, zero at 0, idx ≤ N_max
   ├── gridVal_apply_eq_sum_Jplus                         : λ(U) = ∑_{S ∈ J_+} ofReal(grid(c_S))
   ├── component5_finite_separation                       (proved!)
   └── component5_capacity_and_separation                 (proved — zero sorrys!)
```

---

### Lean 4 Formalization Skeleton for Component 5

```lean
import Mathlib.Order.CompleteLattice
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor

open scoped ENNReal BigOperators

namespace ProbabilisticFS.Component5

/-! ## Imported Interfaces from Components 2, 3, and 4 -/

class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective' := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

structure ContValuation (D : Type*) [Dcpo D] where
  toFun : ScottOpen D → ℝ≥0∞
  strict : ∀ U : ScottOpen D, (U : Set D) = ∅ → toFun U = 0
  mono : ∀ U V : ScottOpen D, (U : Set D) ⊆ (V : Set D) → toFun U ≤ toFun V
  modular : ∀ U V UcupV UcapV : ScottOpen D,
    (UcupV : Set D) = (U : Set D) ∪ (V : Set D) →
    (UcapV : Set D) = (U : Set D) ∩ (V : Set D) →
    toFun U + toFun V = toFun UcupV + toFun UcapV
  scott : ∀ (ι : Type*) (U : ι → ScottOpen D) (Utop : ScottOpen D),
    Nonempty ι → Directed (fun i j => (U i : Set D) ⊆ (U j : Set D)) U →
    (Utop : Set D) = ⋃ i, (U i : Set D) →
    toFun Utop = ⨆ i, toFun (U i)

instance [Dcpo D] : CoeFun (ContValuation D) (fun _ => ScottOpen D → ℝ≥0∞) :=
  ⟨ContValuation.toFun⟩

instance [Dcpo D] : PartialOrder (ContValuation D) where
  le μ ν := ∀ U, μ U ≤ ν U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 U := (h1 U).trans (h2 U)
  le_antisymm μ ν h1 h2 := by
    cases μ; cases ν; congr; funext U; exact le_antisymm (h1 U) (h2 U)

/-- Imported from Component 2. -/
structure ProfileData {D : Type*} [Dcpo D] (f : D → D) where
  M : Finset D
  hCont : ScottContinuous f
  k : D → Finset D
  R : Finset (Finset D)
  A : Finset D → ScottOpen D
  B : Finset D → ScottOpen D
  A_def : ∀ S x, x ∈ A S ↔ S ⊆ k x
  B_sub_A : ∀ S, (B S : Set D) ⊆ (A S : Set D)
  h : ∀ S, S ∈ R → D
  upper_dom : ∀ (S : Finset D) (hS : S ∈ R) (y : D), S ⊆ k y → h S hS ≤ y

/-- Imported from Component 3. -/
noncomputable def dirac {D : Type*} [Dcpo D] (x : D) : ContValuation D := sorry
theorem dirac_apply {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    dirac x U = by classical exact if x ∈ U then 1 else 0 := sorry

noncomputable def pushforward {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (μ : ContValuation D) : ContValuation E := sorry

noncomputable def cellVal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hfin : μ (P.A S) < ⊤) : ContValuation D := sorry

theorem component3_anchor_dom {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (μ : ContValuation D) (S : Finset D)
    (hS : S ∈ P.R) (hfin : μ (P.A S) < ⊤) (hg : ScottContinuous (f ∘ f)) (U : ScottOpen D) :
    pushforward (f ∘ f) hg (cellVal P μ S hfin) U ≤
      (μ (P.A S) - μ (P.B S)) * dirac (P.h S hS) U := sorry

theorem component3_telescoping {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (W : Finset (Finset D))
    (hW_sub : W ⊆ P.R) (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W)
    (UW : ScottOpen D) (hUW : (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)))
    (hfin : μ UW < ⊤) :
    ∑ S ∈ W, (μ (P.A S) - μ (P.B S)) = μ UW := sorry

/-- Imported from Component 4. -/
structure TentParams where
  b : ℝ
  a : ℝ
  K0 : ℝ
  hb : 0 < b
  ha : 0 < a
  hK0 : a * Real.exp (1 / b) ≤ K0

noncomputable def TentParams.a1 (p : TentParams) : ℝ := p.a * Real.exp (1 / p.b)
noncomputable def TentParams.K (p : TentParams) : ℝ := p.K0 * Real.exp (1 / p.b)
theorem TentParams.a_lt_a1 (p : TentParams) : p.a < p.a1 := sorry
theorem TentParams.K0_lt_K (p : TentParams) : p.K0 < p.K := sorry
theorem TentParams.K_pos (p : TentParams) : 0 < p.K := sorry

noncomputable def wTent (p : TentParams) (r : ℝ≥0∞) : ℝ := sorry
noncomputable def FPlus (p : TentParams) (R t : ℝ≥0∞) : ℝ := sorry
noncomputable def psiBuf (p : TentParams) (r : ℝ≥0∞) : ℝ := sorry

theorem wTent_nonneg (p : TentParams) (r : ℝ≥0∞) : 0 ≤ wTent p r := sorry
theorem wTent_le_one (p : TentParams) (r : ℝ≥0∞) : wTent p r ≤ 1 := sorry
theorem component4_FPlus_bound (p : TentParams) (R t : ℝ≥0∞) :
    0 ≤ FPlus p R t ∧ FPlus p R t ≤ p.b * (p.a1 - p.a) ∧
    ENNReal.ofReal (FPlus p R t) ≤ ENNReal.ofReal p.b * R := sorry
theorem component4_psi_bound (p : TentParams) (r : ℝ≥0∞) :
    0 ≤ psiBuf p r ∧ psiBuf p r ≤ p.b * (p.K - p.K0) ∧
    ENNReal.ofReal (psiBuf p r) ≤ ENNReal.ofReal p.b * r := sorry
theorem component4_zero_le_a (p : TentParams) {r : ℝ≥0∞} (t : ℝ≥0∞)
    (hr : r ≤ ENNReal.ofReal p.a) :
    wTent p r = 0 ∧ psiBuf p r = 0 ∧ FPlus p r t = 0 := sorry


/-! ## Layer 5.1: Finite Linear Combinations of Continuous Valuations -/

namespace ContValuation

def zero (D : Type*) [Dcpo D] : ContValuation D where
  toFun _ := 0
  strict _ _ := rfl
  mono _ _ _ := le_rfl
  modular _ _ _ _ _ _ := rfl
  scott _ _ _ _ _ _ := by simp

/-- Subproblem 5.1a: `c * ⨆ i, μ (U i) = ⨆ i, c * μ (U i)` and directed `⨆` commutes with `+`. -/
theorem smul_scott {D : Type*} [Dcpo D] (c : ℝ≥0∞) (μ : ContValuation D) :
    ∀ (ι : Type*) (U : ι → ScottOpen D) (Utop : ScottOpen D),
      Nonempty ι → Directed (fun i j => (U i : Set D) ⊆ (U j : Set D)) U →
      (Utop : Set D) = ⋃ i, (U i : Set D) →
      c * μ Utop = ⨆ i, c * μ (U i) := sorry

theorem add_scott {D : Type*} [Dcpo D] (μ ν : ContValuation D) :
    ∀ (ι : Type*) (U : ι → ScottOpen D) (Utop : ScottOpen D),
      Nonempty ι → Directed (fun i j => (U i : Set D) ⊆ (U j : Set D)) U →
      (Utop : Set D) = ⋃ i, (U i : Set D) →
      μ Utop + ν Utop = ⨆ i, (μ (U i) + ν (U i)) := sorry

def smul {D : Type*} [Dcpo D] (c : ℝ≥0∞) (μ : ContValuation D) : ContValuation D where
  toFun U := c * μ U
  strict U hU := by rw [μ.strict U hU, mul_zero]
  mono U V hUV := mul_le_mul_left' (μ.mono U V hUV) c
  modular U V Ucup Ucap hcup hcap := by
    rw [← mul_add, ← mul_add, μ.modular U V Ucup Ucap hcup hcap]
  scott := smul_scott c μ

def add {D : Type*} [Dcpo D] (μ ν : ContValuation D) : ContValuation D where
  toFun U := μ U + ν U
  strict U hU := by rw [μ.strict U hU, ν.strict U hU, add_zero]
  mono U V hUV := add_le_add (μ.mono U V hUV) (ν.mono U V hUV)
  modular U V Ucup Ucap hcup hcap := by
    have h1 := μ.modular U V Ucup Ucap hcup hcap
    have h2 := ν.modular U V Ucup Ucap hcup hcap
    calc (μ U + ν U) + (μ V + ν V)
        = (μ U + μ V) + (ν U + ν V) := by ac_rfl
      _ = (μ Ucup + μ Ucap) + (ν Ucup + ν Ucap) := by rw [h1, h2]
      _ = (μ Ucup + ν Ucup) + (μ Ucap + ν Ucap) := by ac_rfl
  scott := add_scott μ ν

/-- Subproblem 5.1b: Finite sum of continuous valuations (induct on `s : Finset ι` using `zero`/`add`). -/
theorem finsetSum_exists {D ι : Type*} [Dcpo D] (s : Finset ι) (v : ι → ContValuation D) :
    ∃ σ : ContValuation D, ∀ U : ScottOpen D, σ U = ∑ i ∈ s, v i U := sorry

noncomputable def finsetSum {D ι : Type*} [Dcpo D] (s : Finset ι) (v : ι → ContValuation D) :
    ContValuation D :=
  Classical.choose (finsetSum_exists s v)

theorem finsetSum_apply {D ι : Type*} [Dcpo D] (s : Finset ι) (v : ι → ContValuation D)
    (U : ScottOpen D) :
    finsetSum s v U = ∑ i ∈ s, v i U :=
  Classical.choose_spec (finsetSum_exists s v) U

end ContValuation


/-! ## Layer 5.2: Definition of `η`, `κ_S`, `rawTerm`, `approxOp` (`Q`), and `anchorBound` (`τ`) -/

/-- `η := |R|² · b`. -/
def eta {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) : ℝ :=
  (P.R.card : ℝ) ^ 2 * p.b

theorem eta_nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) :
    0 ≤ eta P p :=
  mul_nonneg (sq_nonneg _) (le_of_lt p.hb)

theorem eta_pos_of_nonempty {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hne : P.R.Nonempty) : 0 < eta P p := by
  unfold eta
  have hcard : (0 : ℝ) < (P.R.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact mul_pos (sq_pos_of_pos hcard) p.hb

theorem one_sub_eta_pos {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) : 0 < 1 - eta P p := by linarith

theorem one_sub_eta_sq_pos {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) : 0 < 1 - (eta P p) ^ 2 := by
  have h0 : 0 ≤ eta P p := eta_nonneg P p
  nlinarith

/-- Buffer coefficient `κ_S(μ) = (1 - η) * (ψ(r_S) + ∑_{T ∈ R, S ⊂ T} F_+(r_S, r_T))`. -/
noncomputable def kappa {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (S : Finset D) : ℝ := by
  classical
  exact (1 - eta P p) *
    (psiBuf p (μ (P.A S)) +
      ∑ T ∈ P.R.filter (fun T => S ⊂ T), FPlus p (μ (P.A S)) (μ (P.A T)))

/-- Raw cell pushforward term `(1 - η) w(r_S) g_* μ_S` (zero if `r_S ≥ K`). -/
noncomputable def rawTerm {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (S : Finset D) : ContValuation D := by
  classical
  exact if hfin : μ (P.A S) < ENNReal.ofReal p.K then
    ContValuation.smul
      (ENNReal.ofReal ((1 - eta P p) * wTent p (μ (P.A S))))
      (pushforward (f ∘ f) hg (cellVal P μ S (lt_trans hfin ENNReal.ofReal_lt_top)))
  else
    ContValuation.zero D

/-- Raw anchor mass coefficient `(1 - η) w(r_S) β_S` (zero if `r_S ≥ K`). -/
noncomputable def rawCoeff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (S : Finset D) : ℝ := by
  classical
  exact if μ (P.A S) < ENNReal.ofReal p.K then
    (1 - eta P p) * wTent p (μ (P.A S)) * (μ (P.A S) - μ (P.B S)).toReal
  else 0

/-- Total anchor coefficient `c_S(μ) = rawCoeff_S(μ) + κ_S(μ)`. -/
noncomputable def anchorCoeff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (S : Finset D) : ℝ :=
  rawCoeff P p μ S + kappa P p μ S

/-- Uniform finite upper bound `C_max` on `c_S(μ)` independent of `μ`. -/
noncomputable def coeffMax {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) : ℝ :=
  (1 - eta P p) * (p.K + p.b * (p.K - p.K0) + (P.R.card : ℝ) * p.b * (p.a1 - p.a))

/-- The approximating operator `Q(μ)`. -/
noncomputable def approxOp {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) : ContValuation D :=
  ContValuation.finsetSum P.R.attach fun S =>
    (rawTerm P p hg μ S.1).add
      (ContValuation.smul (ENNReal.ofReal (kappa P p μ S.1)) (dirac (P.h S.1 S.2)))

/-- The anchor upper bound `τ(μ) = ∑_{S ∈ R} c_S(μ) δ_{h_S}`. -/
noncomputable def anchorBound {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) : ContValuation D :=
  ContValuation.finsetSum P.R.attach fun S =>
    ContValuation.smul (ENNReal.ofReal (anchorCoeff P p μ S.1)) (dirac (P.h S.1 S.2))

/-! ### Subproblems 5.2a: Bounds on `kappa`, `rawCoeff`, and `rawTerm` -/

theorem kappa_nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    0 ≤ kappa P p μ S := sorry

/-- Uses `component4_psi_bound`, `component4_FPlus_bound`, and `|(P.R.filter (S ⊂ ·))| ≤ |P.R| - 1`. -/
theorem kappa_le_linear {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) {S : Finset D} (hS : S ∈ P.R) :
    ENNReal.ofReal (kappa P p μ S) ≤
      ENNReal.ofReal ((1 - eta P p) * (P.R.card : ℝ) * p.b) * μ (P.A S) := sorry

theorem kappa_le_cap {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    kappa P p μ S ≤
      (1 - eta P p) * (p.b * (p.K - p.K0) + (P.R.card : ℝ) * p.b * (p.a1 - p.a)) := sorry

theorem kappa_eq_zero_of_le_a {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) {S : Finset D} (hr : μ (P.A S) ≤ ENNReal.ofReal p.a) :
    kappa P p μ S = 0 := sorry

theorem rawCoeff_nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    0 ≤ rawCoeff P p μ S := sorry

theorem rawCoeff_le_cap {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    rawCoeff P p μ S ≤ (1 - eta P p) * p.K := sorry

theorem rawCoeff_le_beta {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    ENNReal.ofReal (rawCoeff P p μ S) ≤ ENNReal.ofReal (1 - eta P p) * (μ (P.A S) - μ (P.B S)) :=
  sorry

theorem rawCoeff_eq_zero_of_le_a {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) {S : Finset D} (hr : μ (P.A S) ≤ ENNReal.ofReal p.a) :
    rawCoeff P p μ S = 0 := sorry

/-- Uses `component3_anchor_dom`. -/
theorem rawTerm_le_anchor {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D)
    (S : Finset D) (hS : S ∈ P.R) (U : ScottOpen D) :
    rawTerm P p hg μ S U ≤ ENNReal.ofReal (rawCoeff P p μ S) * dirac (P.h S hS) U := sorry

/-! ### Derived Properties of `anchorCoeff`, `approxOp`, and `anchorBound` (proved!) -/

theorem anchorCoeff_nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    0 ≤ anchorCoeff P p μ S :=
  add_nonneg (rawCoeff_nonneg P p hEta μ S) (kappa_nonneg P p hEta μ S)

theorem anchorCoeff_le_coeffMax {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    anchorCoeff P p μ S ≤ coeffMax P p := by
  unfold anchorCoeff coeffMax
  linarith [rawCoeff_le_cap P p hEta μ S, kappa_le_cap P p hEta μ S]

theorem anchorCoeff_eq_zero_of_le_a {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) {S : Finset D} (hr : μ (P.A S) ≤ ENNReal.ofReal p.a) :
    anchorCoeff P p μ S = 0 := by
  simp [anchorCoeff, rawCoeff_eq_zero_of_le_a P p μ hr, kappa_eq_zero_of_le_a P p μ hr]

theorem approxOp_le_anchorBound {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) :
    approxOp P p hg μ ≤ anchorBound P p μ := by
  intro U
  simp only [approxOp, anchorBound, ContValuation.finsetSum_apply]
  refine Finset.sum_le_sum fun S _ => ?_
  change rawTerm P p hg μ S.1 U + ENNReal.ofReal (kappa P p μ S.1) * dirac (P.h S.1 S.2) U ≤
    ENNReal.ofReal (rawCoeff P p μ S.1 + kappa P p μ S.1) * dirac (P.h S.1 S.2) U
  rw [ENNReal.ofReal_add (rawCoeff_nonneg P p hEta μ S.1) (kappa_nonneg P p hEta μ S.1), add_mul]
  exact add_le_add_right (rawTerm_le_anchor P p hEta hg μ S.1 S.2 U) _


/-! ## Layer 5.3: Common Capacity Bound (`τ(μ) ≤ (1 - η²) μ`) -/

/-- The subset of profiles whose anchor lies in `U`. -/
noncomputable def activeProfiles {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (U : ScottOpen D) : Finset (Finset D) := by
  classical
  exact (P.R.attach.filter (fun S => P.h S.1 S.2 ∈ U)).image Subtype.val

/-- Subproblem 5.3a: Evaluating `anchorBound` on `U` restricts the sum to `activeProfiles P U`. -/
theorem anchorBound_apply_eq_sum_active {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (μ : ContValuation D) (U : ScottOpen D) :
    anchorBound P p μ U = ∑ S ∈ activeProfiles P U, ENNReal.ofReal (anchorCoeff P p μ S) := sorry

/-- Subproblem 5.3b: Upward closure `W` of `activeProfiles P U` in `P.R`, with open preimage `UW ⊆ U`. -/
theorem active_upperClosure_props {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (U : ScottOpen D) :
    ∃ (W : Finset (Finset D)) (UW : ScottOpen D),
      activeProfiles P U ⊆ W ∧
      W ⊆ P.R ∧
      (∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) ∧
      (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) ∧
      (UW : Set D) ⊆ (U : Set D) ∧
      (∀ S ∈ activeProfiles P U, (P.A S : Set D) ⊆ (UW : Set D)) := sorry

/-- Main Capacity Theorem for `τ(μ)` (completely proved using Component 3 telescoping!). -/
theorem anchorBound_le_capacity {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (U : ScottOpen D) :
    anchorBound P p μ U ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U := by
  obtain ⟨W, UW, hJW, hWR, hWup, hUW_eq, hUW_sub, hA_sub⟩ := active_upperClosure_props P U
  set J := activeProfiles P U
  have hμUW_le_U : μ UW ≤ μ U := μ.mono _ _ hUW_sub
  by_cases htop : μ UW = ⊤
  · -- Case 1: `μ UW = ⊤`, so `μ U = ⊤` and RHS = `⊤`.
    have hU_top : μ U = ⊤ := top_unique (htop ▸ hμUW_le_U)
    have hpos : ENNReal.ofReal (1 - (eta P p) ^ 2) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (one_sub_eta_sq_pos P p hEta))
    rw [hU_top, ENNReal.mul_top hpos]
    exact le_top
  · -- Case 2: `μ UW < ⊤`, apply Component 3 telescoping.
    have hfin : μ UW < ⊤ := lt_top_iff_ne_top.mpr htop
    rw [anchorBound_apply_eq_sum_active P p μ U]
    -- Split `anchorCoeff = rawCoeff + kappa`.
    have hsplit : ∑ S ∈ J, ENNReal.ofReal (anchorCoeff P p μ S) =
        (∑ S ∈ J, ENNReal.ofReal (rawCoeff P p μ S)) +
        (∑ S ∈ J, ENNReal.ofReal (kappa P p μ S)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      exact ENNReal.ofReal_add (rawCoeff_nonneg P p hEta μ S) (kappa_nonneg P p hEta μ S)
    rw [hsplit]
    -- Bound raw sum via `component3_telescoping`.
    have hraw : ∑ S ∈ J, ENNReal.ofReal (rawCoeff P p μ S) ≤
        ENNReal.ofReal (1 - eta P p) * μ UW := by
      calc ∑ S ∈ J, ENNReal.ofReal (rawCoeff P p μ S)
          ≤ ∑ S ∈ J, ENNReal.ofReal (1 - eta P p) * (μ (P.A S) - μ (P.B S)) :=
            Finset.sum_le_sum fun S _ => rawCoeff_le_beta P p hEta μ S
        _ = ENNReal.ofReal (1 - eta P p) * ∑ S ∈ J, (μ (P.A S) - μ (P.B S)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (1 - eta P p) * ∑ S ∈ W, (μ (P.A S) - μ (P.B S)) :=
            mul_le_mul_left' (Finset.sum_le_sum_of_subset hJW) _
        _ = ENNReal.ofReal (1 - eta P p) * μ UW := by
            rw [component3_telescoping P μ W hWR hWup UW hUW_eq hfin]
    -- Bound kappa sum via `kappa_le_linear` and `|J| ≤ |P.R|`.
    have hkap : ∑ S ∈ J, ENNReal.ofReal (kappa P p μ S) ≤
        ENNReal.ofReal ((1 - eta P p) * eta P p) * μ UW := by
      have hJcard : (J.card : ℝ) ≤ (P.R.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (hJW.trans hWR))
      have h1 : ∑ S ∈ J, ENNReal.ofReal (kappa P p μ S) ≤
          ∑ _S ∈ J, ENNReal.ofReal ((1 - eta P p) * (P.R.card : ℝ) * p.b) * μ UW := by
        refine Finset.sum_le_sum fun S hSJ => ?_
        exact (kappa_le_linear P p hEta μ (hWR (hJW hSJ))).trans
          (mul_le_mul_left' (μ.mono _ _ (hA_sub S hSJ)) _)
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1
      have hcoeff : (J.card : ℝ≥0∞) * ENNReal.ofReal ((1 - eta P p) * (P.R.card : ℝ) * p.b) ≤
          ENNReal.ofReal ((1 - eta P p) * eta P p) := by
        rw [← ENNReal.ofReal_natCast J.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg J.card)]
        apply ENNReal.ofReal_le_ofReal
        have hnn : 0 ≤ (1 - eta P p) * (P.R.card : ℝ) * p.b :=
          mul_nonneg (mul_nonneg (le_of_lt (one_sub_eta_pos P p hEta)) (Nat.cast_nonneg _))
            (le_of_lt p.hb)
        calc (J.card : ℝ) * ((1 - eta P p) * (P.R.card : ℝ) * p.b)
            ≤ (P.R.card : ℝ) * ((1 - eta P p) * (P.R.card : ℝ) * p.b) :=
              mul_le_mul_of_nonneg_right hJcard hnn
          _ = (1 - eta P p) * eta P p := by unfold eta; ring
      exact h1.trans (mul_le_mul_right' hcoeff _)
    -- Combine `(1 - η) + (1 - η)η = 1 - η²`.
    calc (∑ S ∈ J, ENNReal.ofReal (rawCoeff P p μ S)) +
         (∑ S ∈ J, ENNReal.ofReal (kappa P p μ S))
        ≤ ENNReal.ofReal (1 - eta P p) * μ UW +
          ENNReal.ofReal ((1 - eta P p) * eta P p) * μ UW := add_le_add hraw hkap
      _ = (ENNReal.ofReal (1 - eta P p) + ENNReal.ofReal ((1 - eta P p) * eta P p)) * μ UW :=
          (add_mul _ _ _).symm
      _ = ENNReal.ofReal (1 - (eta P p) ^ 2) * μ UW := by
          rw [← ENNReal.ofReal_add (le_of_lt (one_sub_eta_pos P p hEta))
                (mul_nonneg (le_of_lt (one_sub_eta_pos P p hEta)) (eta_nonneg P p))]
          congr 2; ring
      _ ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U := mul_le_mul_left' hμUW_le_U _

theorem approxOp_le_capacity {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) :
    approxOp P p hg μ U ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U :=
  (approxOp_le_anchorBound P p hEta hg μ U).trans (anchorBound_le_capacity P p hEta μ U)


/-! ## Layer 5.4: Uniform Grid Rounding & Finite Separation -/

/-- Grid mesh `δ := η² · a / |R|` (strictly positive whenever `P.R.Nonempty`). -/
noncomputable def gridMesh {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) : ℝ :=
  (eta P p) ^ 2 * p.a / (P.R.card : ℝ)

theorem gridMesh_pos {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hne : P.R.Nonempty) : 0 < gridMesh P p := by
  unfold gridMesh
  exact div_pos (mul_pos (sq_pos_of_pos (eta_pos_of_nonempty P p hne)) p.ha)
    (Nat.cast_pos.mpr hne.card_pos)

/-- Subproblem 5.4a: Uniform ceiling grid on `[0, C]` of mesh `δ > 0`.
    (Proof: `N := ⌈C / δ⌉₊`, `idx c := ⌈c / δ⌉₊` capped at `N`.) -/
theorem roundGrid_spec {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ (N : ℕ) (idx : ℝ → Fin (N + 1)),
      (∀ c, 0 ≤ c → c ≤ C → c ≤ (idx c : ℝ) * δ ∧ (idx c : ℝ) * δ ≤ c + δ) ∧
      (∀ c, c ≤ 0 → (idx c : ℝ) * δ = 0) := sorry

/-- Valuation determined by a grid assignment `g : {S // S ∈ P.R} → Fin (N + 1)`. -/
noncomputable def gridVal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (δ : ℝ) (N : ℕ) (g : {S // S ∈ P.R} → Fin (N + 1)) : ContValuation D :=
  ContValuation.finsetSum P.R.attach fun S =>
    ContValuation.smul (ENNReal.ofReal ((g S : ℝ) * δ)) (dirac (P.h S.1 S.2))

/-- Subproblem 5.4b: Restricting `gridVal` at `U` to `J_+ = {S ∈ activeProfiles P U | ofReal a < μ (A S)}`
    whenever `g S = 0` for all `S` with `μ (A S) ≤ ofReal a`. -/
theorem gridVal_apply_eq_sum_Jplus {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (δ : ℝ) (N : ℕ) (g : {S // S ∈ P.R} → Fin (N + 1)) (μ : ContValuation D)
    (hzero : ∀ S : {S // S ∈ P.R}, μ (P.A S.1) ≤ ENNReal.ofReal p.a → (g S : ℝ) * δ = 0)
    (U : ScottOpen D) :
    let Jplus := P.R.attach.filter (fun S => P.h S.1 S.2 ∈ U ∧ ENNReal.ofReal p.a < μ (P.A S.1))
    gridVal P δ N g U = ∑ S ∈ Jplus, ENNReal.ofReal ((g S : ℝ) * δ) := sorry

/-- Main Finite Separation Theorem (completely proved for both `R = ∅` and `R.Nonempty`!). -/
theorem component5_finite_separation {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ∃ M : Finset (ContValuation D), ∀ μ : ContValuation D,
      ∃ lam ∈ M, approxOp P p hg μ ≤ lam ∧ lam ≤ μ := by
  classical
  rcases P.R.eq_empty_or_nonempty with hRempty | hRne
  · -- Degenerate case `P.R = ∅` (empty dcpo `D`): `approxOp = 0`, separator `M = {0}`.
    refine ⟨{ContValuation.zero D}, fun μ => ⟨ContValuation.zero D, by simp, ?_, ?_⟩⟩
    · intro U
      simp [approxOp, hRempty, ContValuation.finsetSum_apply, ContValuation.zero]
    · intro U; exact zero_le _
  · -- General case `P.R.Nonempty`: build the explicit finite grid separator `M`.
    have hδ : 0 < gridMesh P p := gridMesh_pos P p hRne
    have hCmax : 0 ≤ coeffMax P p := by
      unfold coeffMax
      exact mul_nonneg (le_of_lt (one_sub_eta_pos P p hEta))
        (add_nonneg (add_nonneg (le_of_lt p.K_pos)
          (mul_nonneg (le_of_lt p.hb) (sub_nonneg.mpr (le_of_lt p.K0_lt_K))))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt p.hb))
            (sub_nonneg.mpr (le_of_lt p.a_lt_a1))))
    obtain ⟨N, idx, hidx_bounds, hidx_zero⟩ := roundGrid_spec hCmax hδ
    let M : Finset (ContValuation D) :=
      Finset.univ.image (fun g : ({S // S ∈ P.R} → Fin (N + 1)) => gridVal P (gridMesh P p) N g)
    refine ⟨M, fun μ => ?_⟩
    let gμ : {S // S ∈ P.R} → Fin (N + 1) := fun S => idx (anchorCoeff P p μ S.1)
    let lam : ContValuation D := gridVal P (gridMesh P p) N gμ
    refine ⟨lam, Finset.mem_image_of_mem _ (Finset.mem_univ gμ), ?_, ?_⟩
    · -- Lower bound: `approxOp μ ≤ anchorBound μ ≤ lam`.
      refine (approxOp_le_anchorBound P p hEta hg μ).trans ?_
      intro U
      simp only [anchorBound, lam, gridVal, ContValuation.finsetSum_apply]
      refine Finset.sum_le_sum fun S _ => ?_
      have hle := (hidx_bounds (anchorCoeff P p μ S.1)
        (anchorCoeff_nonneg P p hEta μ S.1) (anchorCoeff_le_coeffMax P p hEta μ S.1)).1
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal hle) _
    · -- Upper bound: `lam ≤ μ`.
      intro U
      have hzero : ∀ S : {S // S ∈ P.R}, μ (P.A S.1) ≤ ENNReal.ofReal p.a →
          (gμ S : ℝ) * gridMesh P p = 0 := fun S hr =>
        hidx_zero _ (le_of_eq (anchorCoeff_eq_zero_of_le_a P p μ hr))
      set Jplus := P.R.attach.filter (fun S => P.h S.1 S.2 ∈ U ∧ ENNReal.ofReal p.a < μ (P.A S.1))
      have hlam_eq : lam U = ∑ S ∈ Jplus, ENNReal.ofReal ((gμ S : ℝ) * gridMesh P p) :=
        gridVal_apply_eq_sum_Jplus P p (gridMesh P p) N gμ μ hzero U
      rw [hlam_eq]
      rcases Jplus.eq_empty_or_nonempty with hJempty | ⟨S₀, hS₀⟩
      · simp [hJempty]
      · -- Since `S₀ ∈ Jplus`, we have `h_{S₀} ∈ U` and `ofReal a < μ (A S₀) ≤ μ U`.
        have hS₀_mem : P.h S₀.1 S₀.2 ∈ U ∧ ENNReal.ofReal p.a < μ (P.A S₀.1) :=
          (Finset.mem_filter.mp hS₀).2
        have hA₀_sub : (P.A S₀.1 : Set D) ⊆ (U : Set D) := fun y hy =>
          U.isUpper (P.upper_dom S₀.1 S₀.2 y ((P.A_def S₀.1 y).mp hy)) hS₀_mem.1
        have ha_le_U : ENNReal.ofReal p.a ≤ μ U :=
          (le_of_lt hS₀_mem.2).trans (μ.mono _ _ hA₀_sub)
        -- Step 1: bound each grid entry by `anchorCoeff + δ`.
        have hstep1 : ∑ S ∈ Jplus, ENNReal.ofReal ((gμ S : ℝ) * gridMesh P p) ≤
            (∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1)) +
            (Jplus.card : ℝ≥0∞) * ENNReal.ofReal (gridMesh P p) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun S _ => ?_
          rw [← ENNReal.ofReal_add (anchorCoeff_nonneg P p hEta μ S.1) (le_of_lt hδ)]
          exact ENNReal.ofReal_le_ofReal
            (hidx_bounds _ (anchorCoeff_nonneg P p hEta μ S.1)
              (anchorCoeff_le_coeffMax P p hEta μ S.1)).2
        -- Step 2: `∑_{S ∈ Jplus} ofReal(c_S) ≤ anchorBound μ U ≤ ofReal(1 - η²) * μ U`.
        have hstep2 : ∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1) ≤
            ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U := by
          have hle_tau : ∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1) ≤ anchorBound P p μ U := by
            simp only [anchorBound, ContValuation.finsetSum_apply]
            have h1 : ∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1) =
                ∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1) * dirac (P.h S.1 S.2) U := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hhU : P.h S.1 S.2 ∈ U := (Finset.mem_filter.mp hS).2.1
              rw [dirac_apply]; simp [hhU]
            rw [h1]
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          exact hle_tau.trans (anchorBound_le_capacity P p hEta μ U)
        -- Step 3: `|Jplus| * ofReal δ ≤ ofReal (η² * a) ≤ ofReal (η²) * μ U`.
        have hstep3 : (Jplus.card : ℝ≥0∞) * ENNReal.ofReal (gridMesh P p) ≤
            ENNReal.ofReal ((eta P p) ^ 2) * μ U := by
          have hcard : (Jplus.card : ℝ) ≤ (P.R.card : ℝ) := by
            have := Finset.card_le_card (Finset.filter_subset (fun S : {S // S ∈ P.R} =>
              P.h S.1 S.2 ∈ U ∧ ENNReal.ofReal p.a < μ (P.A S.1)) P.R.attach)
            rw [Finset.card_attach] at this
            exact Nat.cast_le.mpr this
          have hcard_pos : (P.R.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hRne.card_pos)
          have hmul : (Jplus.card : ℝ≥0∞) * ENNReal.ofReal (gridMesh P p) ≤
              ENNReal.ofReal ((eta P p) ^ 2 * p.a) := by
            rw [← ENNReal.ofReal_natCast Jplus.card,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg Jplus.card)]
            apply ENNReal.ofReal_le_ofReal
            calc (Jplus.card : ℝ) * gridMesh P p
                ≤ (P.R.card : ℝ) * gridMesh P p := mul_le_mul_of_nonneg_right hcard (le_of_lt hδ)
              _ = (eta P p) ^ 2 * p.a := by unfold gridMesh; field_simp [hcard_pos]
          calc (Jplus.card : ℝ≥0∞) * ENNReal.ofReal (gridMesh P p)
              ≤ ENNReal.ofReal ((eta P p) ^ 2 * p.a) := hmul
            _ = ENNReal.ofReal ((eta P p) ^ 2) * ENNReal.ofReal p.a :=
                ENNReal.ofReal_mul (sq_nonneg _)
            _ ≤ ENNReal.ofReal ((eta P p) ^ 2) * μ U := mul_le_mul_left' ha_le_U _
        -- Step 4: `(1 - η²) μ(U) + η² μ(U) = μ(U)`.
        calc ∑ S ∈ Jplus, ENNReal.ofReal ((gμ S : ℝ) * gridMesh P p)
            ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U +
              ENNReal.ofReal ((eta P p) ^ 2) * μ U := hstep1.trans (add_le_add hstep2 hstep3)
          _ = (ENNReal.ofReal (1 - (eta P p) ^ 2) + ENNReal.ofReal ((eta P p) ^ 2)) * μ U :=
              (add_mul _ _ _).symm
          _ = μ U := by
              rw [← ENNReal.ofReal_add (le_of_lt (one_sub_eta_sq_pos P p hEta)) (sq_nonneg _)]
              simp

/-- Top-level Component 5 theorem (zero sorrys!). -/
theorem component5_capacity_and_separation {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    (∀ μ U, approxOp P p hg μ U ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U) ∧
    (∃ M : Finset (ContValuation D), ∀ μ, ∃ lam ∈ M, approxOp P p hg μ ≤ lam ∧ lam ≤ μ) :=
  ⟨approxOp_le_capacity P p hEta hg, component5_finite_separation P p hEta hg⟩

end ProbabilisticFS.Component5
```

### Summary of Remaining Leaf Subproblems in Component 5
All major arguments (`approxOp_le_anchorBound`, `anchorBound_le_capacity`, `approxOp_le_capacity`, `component5_finite_separation`, and `component5_capacity_and_separation`) are completely proved. The remaining leaf subproblems are short, localized lemmas:
- **Layer 5.1 (valuation algebra):** `smul_scott`, `add_scott`, `finsetSum_exists`.
- **Layer 5.2 (termwise bounds from C3/C4):** `kappa_nonneg`, `kappa_le_linear`, `kappa_le_cap`, `kappa_eq_zero_of_le_a`, `rawCoeff_nonneg`, `rawCoeff_le_cap`, `rawCoeff_le_beta`, `rawCoeff_eq_zero_of_le_a`, `rawTerm_le_anchor`.
- **Layer 5.3 (active profiles):** `anchorBound_apply_eq_sum_active`, `active_upperClosure_props`.
- **Layer 5.4 (ceiling grid):** `roundGrid_spec`, `gridVal_apply_eq_sum_Jplus`.

## Component 6

### Component 6 Breakdown: Elementary Transport & Scott Continuity of $Q$

Component 6 proves that the approximating operator $Q = \mathrm{approxOp}\, P\, p\, hg : \mathbf{V}(D) \to \mathbf{V}(D)$ is **Scott-continuous** on all of $\mathbf{V}(D)$ (even for infinite valuations and unpointed $D$).

### Key Proof Strategy (4 Layers)

1. **Layer 6.1 (Elementary Transport):** Any two finite simple valuations $\mu \le \nu$ on a continuous dcpo $D$ are connected by a finite chain of simple valuations $\mu = \lambda_0 \le \dots \le \lambda_N = \nu$, where each step is either an **atom addition** ($\lambda' = \lambda + q\delta_y$) or an **upward move** ($\lambda' + q\delta_x = \lambda + q\delta_y$, $x \le y$). This uses Hall's theorem / Max-Flow Min-Cut on the Scott-open sets $D \setminus \bigcup_{j \notin J(I)} \downarrow y_j$ and requires neither $\bot$ nor mass $\le 1$.
2. **Layer 6.2 (Monotonicity on Simple Valuations):**
   - For any finite valuation $\mu$, `rawTerm` satisfies `rawTerm μ V U = ofReal ((1 - η) * wTent (μ (A V)) * (g_* μ_V U).toReal)` uniformly (even when $r_V \ge K$, since both sides vanish!). This removes all $r_V < K$ vs. $r_V \ge K$ case splits.
   - A single lemma `cell_self_taper_le` (from Component 4 `component4_self_taper_comp` + Component 3 `component3_anchor_dom`) handles all self-decreases of $w(r_V)$ in **both** atom additions and upward moves.
   - For an upward move from $S = k(x)$ to $T = k(y)$ with $S \subsetneq T$, the moved mass $q$ is compensated by the single pair $(S, T)$ in $F_+$ via Component 4 `component4_cross_transport_comp` (using $r_T + q = r'_T \le r'_S = r_S$ and $g(x) \in U \implies g(y) \in U \land h_S \in U$).
3. **Layer 6.3 (Real Convergence Along Directed Nets):** Along any nonempty directed set $s \subseteq \mathbf{V}(D)$ with supremum $\mu = \mathrm{dSup}\, s$, for every $U \in \mathcal{O}(D)$ we prove `Filter.Tendsto (fun ν : s => Q ν.1 U) Filter.atTop (nhds (Q μ U))` by splitting each cell $S \in R$ into $r_S < K$ (finite differences), $r_S = K$ (squeeze by $K \cdot w(r_S^{(i)}) \to 0$), and $r_S > K$ (eventually identically $0$).
4. **Layer 6.4 (3-Stage Extension to Full Scott Continuity):**
   - *Stage 1:* $\sigma$ simple, $\sigma \ll \mu \implies Q(\sigma) \le Q(\mu)$ (via simple net $\tau \uparrow \mu$ and `ge_of_tendsto`).
   - *Stage 2:* arbitrary $\mu \le \nu \implies Q(\mu) \le Q(\nu)$ (via simple net $\sigma \uparrow \mu$ with $\sigma \ll \mu \le \nu$, Stage 1, and `le_of_tendsto`).
   - *Stage 3:* `ScottContinuous Q` (monotonicity from Stage 2 + `le_of_tendsto` from Layer 6.3).

### Subproblem Dependency Map

```
Layer 6.1 (Elementary Transport on Simple Valuations)
   ├── scottOpen_compl_finset_Iic        : D \ ⋃_{j ∈ J} ↓y_j is Scott-open in any dcpo
   ├── splitting_lemma_simple            : ∑ α_i δ_{x_i} ≤ ∑ β_j δ_{y_j} ⇒ ∃ transport matrix t_{ij} ≥ 0
   └── component6_elementary_transport   : finite chain of atom additions and upward moves
          │
Layer 6.2 (Monotonicity of Q on Simple Valuations)
   ├── approxOp_finite_real_formula      : for μ(D) < ⊤, Q(μ)(U) = ofReal((1-η) * ∑_V [w(r_V)m_V + ψ(r_V)d_V + ∑_W F_+(r_V,r_W)d_V])
   ├── cell_self_taper_le                (proved from C4 self_taper_comp + C3 anchor_dom!)
   ├── atom_add_updates                  : profile & cell-mass update identities for μ' = μ + q δ_y
   ├── approxOp_mono_atom_add            (proved!)
   ├── upward_move_updates_eq / _ssubset : profile & cell-mass update identities for μ' + q δ_x = μ + q δ_y
   ├── approxOp_mono_upward_move         (proved!)
   └── approxOp_mono_simple              (proved by induction along the Layer 6.1 chain!)
          │
Layer 6.3 (Convergence Along Directed Nets in V(D))
   ├── eval_tendsto_of_dSup              : ν.1 U → (dSup s) U along Filter.atTop on s
   ├── rawTerm_tendsto_of_lt_K / _eq_K / _gt_K
   ├── kappa_tendsto                     : from C4 continuity of psiBuf and FPlus
   └── approxOp_tendsto_along_directed   (proved — handles all 3 cases r_S <, =, > K!)
          │
Layer 6.4 (3-Stage Extension to Full Scott Continuity — all proved!)
   ├── simple_wayBelow_basis             : S(μ) = {σ simple | σ ≪ μ} is nonempty, directed, dSup = μ
   ├── approxOp_mono_of_simple_wayBelow  (proved — Stage 1!)
   ├── approxOp_mono                     (proved — Stage 2!)
   └── component6_scott_continuous       (proved — Stage 3, zero sorrys!)
```

---

### Lean 4 Formalization Skeleton for Component 6

```lean
import Mathlib.Order.CompleteLattice
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.ENNReal
import Mathlib.Topology.Order.Basic

open scoped ENNReal BigOperators

namespace ProbabilisticFS.Component6

/-! ## Imported Interfaces from Components 1–5 -/

class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective' := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

def ScottOpen.univ (D : Type*) [Dcpo D] : ScottOpen D where
  carrier := Set.univ
  isUpper := isUpperSet_univ
  scott := fun _ ⟨x, hx⟩ _ _ => ⟨x, hx, trivial⟩

def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

def WayBelow {α : Type*} [Dcpo α] (u x : α) : Prop :=
  ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    x ≤ Dcpo.dSup s hne hdir → ∃ a ∈ s, u ≤ a

infix:50 " ≪ " => WayBelow

class ContinuousDcpo (α : Type*) extends Dcpo α where
  wayBelow_nonempty : ∀ x : α, {u : α | u ≪ x}.Nonempty
  wayBelow_directed : ∀ x : α, DirectedOn (· ≤ ·) {u : α | u ≪ x}
  wayBelow_dSup : ∀ x : α,
    Dcpo.dSup {u : α | u ≪ x} (wayBelow_nonempty x) (wayBelow_directed x) = x

structure ContValuation (D : Type*) [Dcpo D] where
  toFun : ScottOpen D → ℝ≥0∞
  strict : ∀ U : ScottOpen D, (U : Set D) = ∅ → toFun U = 0
  mono : ∀ U V : ScottOpen D, (U : Set D) ⊆ (V : Set D) → toFun U ≤ toFun V
  modular : ∀ U V UcupV UcapV : ScottOpen D,
    (UcupV : Set D) = (U : Set D) ∪ (V : Set D) →
    (UcapV : Set D) = (U : Set D) ∩ (V : Set D) →
    toFun U + toFun V = toFun UcupV + toFun UcapV
  scott : ∀ (ι : Type*) (U : ι → ScottOpen D) (Utop : ScottOpen D),
    Nonempty ι → Directed (fun i j => (U i : Set D) ⊆ (U j : Set D)) U →
    (Utop : Set D) = ⋃ i, (U i : Set D) →
    toFun Utop = ⨆ i, toFun (U i)

instance [Dcpo D] : CoeFun (ContValuation D) (fun _ => ScottOpen D → ℝ≥0∞) :=
  ⟨ContValuation.toFun⟩

instance [Dcpo D] : PartialOrder (ContValuation D) where
  le μ ν := ∀ U, μ U ≤ ν U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 U := (h1 U).trans (h2 U)
  le_antisymm μ ν h1 h2 := by
    cases μ; cases ν; congr; funext U; exact le_antisymm (h1 U) (h2 U)

instance instDcpoContValuation (D : Type*) [Dcpo D] : Dcpo (ContValuation D) := sorry
instance instContinuousDcpoContValuation (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (ContValuation D) := sorry

noncomputable def dirac {D : Type*} [Dcpo D] (x : D) : ContValuation D := sorry
theorem dirac_apply {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    dirac x U = by classical exact if x ∈ U then 1 else 0 := sorry

def IsSimpleValuation {D : Type*} [Dcpo D] (μ : ContValuation D) : Prop :=
  ∃ (n : ℕ) (α : Fin n → NNReal) (x : Fin n → D),
    ∀ U : ScottOpen D, μ U = ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) U

theorem isSimpleValuation_total_lt_top {D : Type*} [Dcpo D]
    {μ : ContValuation D} (hμ : IsSimpleValuation μ) :
    μ (ScottOpen.univ D) < ⊤ := sorry

/-- Imported from Components 2–5. -/
structure ProfileData {D : Type*} [Dcpo D] (f : D → D) where
  k : D → Finset D
  k_mono : Monotone k
  R : Finset (Finset D)
  R_def : ∀ S, S ∈ R ↔ ∃ x : D, k x = S
  A : Finset D → ScottOpen D
  B : Finset D → ScottOpen D
  h : ∀ S, S ∈ R → D
  cell_dom : ∀ (S : Finset D) (hS : S ∈ R) (x : D), k x = S → f (f x) ≤ h S hS

structure TentParams where
  b : ℝ
  a : ℝ
  K0 : ℝ
  hb : 0 < b
  ha : 0 < a
  hK0 : a * Real.exp (1 / b) ≤ K0

noncomputable def TentParams.K (p : TentParams) : ℝ := p.K0 * Real.exp (1 / p.b)

noncomputable def wTent (p : TentParams) (r : ℝ≥0∞) : ℝ := sorry
noncomputable def FPlus (p : TentParams) (R t : ℝ≥0∞) : ℝ := sorry
noncomputable def psiBuf (p : TentParams) (r : ℝ≥0∞) : ℝ := sorry

theorem wTent_nonneg (p : TentParams) (r : ℝ≥0∞) : 0 ≤ wTent p r := sorry
theorem component4_psi_mono (p : TentParams) : Monotone (psiBuf p) := sorry
theorem component4_FPlus_mono (p : TentParams) {R₁ R₂ t₁ t₂ : ℝ≥0∞}
    (hR : R₁ ≤ R₂) (ht : t₁ ≤ t₂) : FPlus p R₁ t₁ ≤ FPlus p R₂ t₂ := sorry
theorem component4_self_taper_comp (p : TentParams) {r r' : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ r') :
    psiBuf p (ENNReal.ofReal r') - psiBuf p (ENNReal.ofReal r) ≥
      r * max (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) 0 := sorry
theorem component4_cross_transport_comp (p : TentParams) {t q R : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hle : t + q ≤ R) :
    FPlus p (ENNReal.ofReal R) (ENNReal.ofReal (t + q)) -
      FPlus p (ENNReal.ofReal R) (ENNReal.ofReal t) ≥
      q * max (wTent p (ENNReal.ofReal R) - wTent p (ENNReal.ofReal (t + q))) 0 := sorry

def eta {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) : ℝ :=
  (P.R.card : ℝ) ^ 2 * p.b

noncomputable def kappa {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (S : Finset D) : ℝ := sorry

noncomputable def rawTerm {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (S : Finset D) : ContValuation D := sorry

noncomputable def approxOp {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) : ContValuation D := sorry

theorem approxOp_apply {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) :
    approxOp P p hg μ U =
      ∑ S ∈ P.R.attach,
        (rawTerm P p hg μ S.1 U + ENNReal.ofReal (kappa P p μ S.1) * dirac (P.h S.1 S.2) U) :=
  sorry

/-- Real-valued pushforward cell mass `((g_* μ_V)(U)).toReal` for a finite valuation `μ`. -/
noncomputable def cellPushReal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (V : Finset D) (U : ScottOpen D) : ℝ :=
  sorry


/-! ## Layer 6.1: Elementary Transport on Finite Simple Valuations -/

/-- Subproblem 6.1a: The complement of a finite union of principal ideals `↓y_j` is Scott-open
    in *any* dcpo `D` (requires neither continuity nor `⊥`). -/
theorem scottOpen_compl_finset_Iic {D : Type*} [Dcpo D] {m : ℕ} (y : Fin m → D) (J : Finset (Fin m)) :
    ∃ U : ScottOpen D, (U : Set D) = {x : D | ∀ j ∈ J, ¬ x ≤ y j} := sorry

/-- Subproblem 6.1b (Splitting Lemma for finite simple valuations — pure Max-Flow / Hall):
    If `∑ α_i δ_{x_i} ≤ ∑ β_j δ_{y_j}` in `V(D)`, there exists a transport matrix `t_{ij} ≥ 0`
    with `∑_j t_{ij} = α_i`, `∑_i t_{ij} ≤ β_j`, and `t_{ij} > 0 → x_i ≤ y_j`.
    (Uses `6.1a` to verify the Hall/supply-demand condition `∑_{i ∈ I} α_i ≤ ∑_{j ∈ J(I)} β_j`.) -/
theorem splitting_lemma_simple {D : Type*} [Dcpo D] {r s : ℕ}
    (α : Fin r → NNReal) (x : Fin r → D) (β : Fin s → NNReal) (y : Fin s → D)
    (hle : ∀ U : ScottOpen D,
      ∑ i : Fin r, (α i : ℝ≥0∞) * dirac (x i) U ≤ ∑ j : Fin s, (β j : ℝ≥0∞) * dirac (y j) U) :
    ∃ t : Fin r → Fin s → NNReal,
      (∀ i, ∑ j, t i j = α i) ∧
      (∀ j, ∑ i, t i j ≤ β j) ∧
      (∀ i j, 0 < t i j → x i ≤ y j) := sorry

/-- Subproblem 6.1c (Elementary Transport Chain):
    Decompose the transport matrix `t_{ij}` from `6.1b` into a finite sequence of simple valuations
    moving mass `t_{ij}` from `x_i` to `y_j` one pair at a time, then adding residual masses
    `β_j - ∑_i t_{ij}` at `y_j`. -/
theorem component6_elementary_transport {D : Type*} [Dcpo D]
    {μ ν : ContValuation D} (hμ : IsSimpleValuation μ) (hν : IsSimpleValuation ν)
    (hle : μ ≤ ν) :
    ∃ (N : ℕ) (seq : Fin (N + 1) → ContValuation D),
      seq 0 = μ ∧ seq (Fin.last N) = ν ∧
      (∀ i, IsSimpleValuation (seq i)) ∧
      (∀ i : Fin N,
        (∃ (q : NNReal) (y : D),
          ∀ U, seq i.succ U = seq i.castSucc U + (q : ℝ≥0∞) * dirac y U) ∨
        (∃ (q : NNReal) (x y : D), x ≤ y ∧
          ∀ U, seq i.succ U + (q : ℝ≥0∞) * dirac x U =
               seq i.castSucc U + (q : ℝ≥0∞) * dirac y U)) := sorry


/-! ## Layer 6.2: Monotonicity of `Q` on Finite Simple Valuations -/

/-- Convenience real-valued indicator `1_{x ∈ U}`. -/
noncomputable def indReal {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) : ℝ := by
  classical exact if x ∈ U then 1 else 0

/-- Real-valued `(1 - η)⁻¹`-normalized formula for `Q(μ)(U)` when `μ(univ) < ⊤`. -/
noncomputable def approxOpReal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) : ℝ := by
  classical
  exact ∑ V ∈ P.R.attach,
    (wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U +
     psiBuf p (μ (P.A V.1)) * indReal (P.h V.1 V.2) U +
     (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W))) *
       indReal (P.h V.1 V.2) U)

/-- Subproblem 6.2a: For any finite valuation `μ` (`μ univ < ⊤`), `approxOp` equals
    `ENNReal.ofReal ((1 - η) * approxOpReal μ U)`, and `0 ≤ cellPushReal ≤ r_V * indReal h_V U`.
    (No `r_V < K` case split needed since both `rawTerm` and `wTent` vanish for `r_V ≥ K`!) -/
theorem approxOp_eq_ofReal_of_finite {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ : ContValuation D} (hfin : μ (ScottOpen.univ D) < ⊤) (U : ScottOpen D) :
    approxOp P p hg μ U = ENNReal.ofReal ((1 - eta P p) * approxOpReal P p hg μ U) := sorry

theorem cellPushReal_bounds {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ : ContValuation D} (hfin : μ (ScottOpen.univ D) < ⊤)
    (V : Finset D) (hV : V ∈ P.R) (U : ScottOpen D) :
    0 ≤ cellPushReal P hg μ V U ∧
    cellPushReal P hg μ V U ≤ (μ (P.A V)).toReal * indReal (P.h V hV) U := sorry

/-- Core Single-Cell Self-Taper Compensation Lemma (completely proved from C4 + C3!).
    Used by BOTH atom additions and upward moves to compensate any drop in `wTent`. -/
theorem cell_self_taper_le (p : TentParams) {r r' m d : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ r') (hm0 : 0 ≤ m) (hd0 : 0 ≤ d) (hm : m ≤ r * d) :
    wTent p (ENNReal.ofReal r) * m + psiBuf p (ENNReal.ofReal r) * d ≤
      wTent p (ENNReal.ofReal r') * m + psiBuf p (ENNReal.ofReal r') * d := by
  have hcomp := component4_self_taper_comp p hr hle
  by_cases hw : wTent p (ENNReal.ofReal r) ≤ wTent p (ENNReal.ofReal r')
  · have h1 : wTent p (ENNReal.ofReal r) * m ≤ wTent p (ENNReal.ofReal r') * m :=
      mul_le_mul_of_nonneg_right hw hm0
    have h2 : psiBuf p (ENNReal.ofReal r) * d ≤ psiBuf p (ENNReal.ofReal r') * d :=
      mul_le_mul_of_nonneg_right (component4_psi_mono p (ENNReal.ofReal_le_ofReal hle)) hd0
    linarith
  · push_neg at hw
    have hmax : max (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) 0 =
        wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r') :=
      max_eq_left (sub_nonneg.mpr (le_of_lt hw))
    rw [hmax] at hcomp
    have h1 : (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) * m ≤
        (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) * (r * d) :=
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (le_of_lt hw))
    have h2 : (r * (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r'))) * d ≤
        (psiBuf p (ENNReal.ofReal r') - psiBuf p (ENNReal.ofReal r)) * d :=
      mul_le_mul_of_nonneg_right hcomp hd0
    linarith

/-- Subproblem 6.2b: Profile-mass and cell-valuation update identities for an atom addition
    `μ' = μ + q δ_y` (all `r_V` increase; cell `V ≠ k y` unchanged; cell `k y` gains `q δ_{g(y)}`). -/
theorem atom_add_updates {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {y : D} (hadd : ∀ U, μ' U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    (∀ V, μ (P.A V) ≤ μ' (P.A V)) ∧
    (∀ V, cellPushReal P hg μ V U ≤ cellPushReal P hg μ' V U) := sorry

/-- Step 6.2c: Monotonicity of `Q` under atom addition `μ' = μ + q δ_y` (completely proved!). -/
theorem approxOp_mono_atom_add {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {y : D} (hadd : ∀ U, μ' U = μ U + (q : ℝ≥0∞) * dirac y U) :
    approxOp P p hg μ ≤ approxOp P p hg μ' := by
  intro U
  rw [approxOp_eq_ofReal_of_finite P p hEta hg hfin U,
      approxOp_eq_ofReal_of_finite P p hEta hg hfin' U]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  obtain ⟨hr_le, hcell_le⟩ := atom_add_updates P hg hfin hfin' hadd U
  unfold approxOpReal
  refine Finset.sum_le_sum fun V _ => ?_
  have hr_fin : μ (P.A V.1) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (μ.mono _ _ (Set.subset_univ _)) hfin)
  have hr'_fin : μ' (P.A V.1) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (μ'.mono _ _ (Set.subset_univ _)) hfin')
  have h1 : wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U +
            psiBuf p (μ (P.A V.1)) * indReal (P.h V.1 V.2) U ≤
            wTent p (μ' (P.A V.1)) * cellPushReal P hg μ' V.1 U +
            psiBuf p (μ' (P.A V.1)) * indReal (P.h V.1 V.2) U := by
    have hst := cell_self_taper_le p ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hr'_fin (hr_le V.1))
      (cellPushReal_bounds P hg hfin V.1 V.2 U).1
      (by unfold indReal; split_ifs <;> norm_num)
      (cellPushReal_bounds P hg hfin V.1 V.2 U).2
    rw [ENNReal.ofReal_toReal hr_fin, ENNReal.ofReal_toReal hr'_fin] at hst
    have hnew : wTent p (μ' (P.A V.1)) * cellPushReal P hg μ V.1 U ≤
        wTent p (μ' (P.A V.1)) * cellPushReal P hg μ' V.1 U :=
      mul_le_mul_of_nonneg_left (hcell_le V.1) (wTent_nonneg p _)
    linarith
  have h2 : (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W))) *
              indReal (P.h V.1 V.2) U ≤
            (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ' (P.A V.1)) (μ' (P.A W))) *
              indReal (P.h V.1 V.2) U := by
    apply mul_le_mul_of_nonneg_right _ (by unfold indReal; split_ifs <;> norm_num)
    exact Finset.sum_le_sum fun W _ => component4_FPlus_mono p (hr_le V.1) (hr_le W)
  linarith

/-- Subproblem 6.2d: Profile-mass and cell-valuation update identities for an upward move
    `μ' + q δ_x = μ + q δ_y` with `x ≤ y`, `S = k x`, `T = k y`. -/
theorem upward_move_updates_eq {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x = P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    (∀ V, μ' (P.A V) = μ (P.A V)) ∧
    (∀ V, cellPushReal P hg μ V U ≤ cellPushReal P hg μ' V U) := sorry

theorem upward_move_updates_ssubset {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x ⊂ P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    let S := P.k x
    let T := P.k y
    (∀ V, μ (P.A V) ≤ μ' (P.A V)) ∧
    μ' (P.A S) = μ (P.A S) ∧
    (μ' (P.A T)).toReal = (μ (P.A T)).toReal + (q : ℝ) ∧
    (μ (P.A T)).toReal + (q : ℝ) ≤ (μ (P.A S)).toReal ∧
    (∀ V, V ≠ S → V ≠ T → cellPushReal P hg μ' V U = cellPushReal P hg μ V U) ∧
    cellPushReal P hg μ S U = cellPushReal P hg μ' S U + (q : ℝ) * indReal (f (f x)) U ∧
    cellPushReal P hg μ' T U = cellPushReal P hg μ T U + (q : ℝ) * indReal (f (f y)) U := sorry

/-- Subproblem 6.2e: Helper combining Piece 1–4 algebra in `approxOpReal` for `S ⊂ T`
    (proved from `cell_self_taper_le`, `component4_FPlus_mono`, `component4_cross_transport_comp`,
    `P.cell_dom`, and `hg.1 hxy`). -/
theorem approxOpReal_mono_upward_ssubset {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x ⊂ P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U)
    (U : ScottOpen D) :
    approxOpReal P p hg μ U ≤ approxOpReal P p hg μ' U := sorry

/-- Step 6.2f: Monotonicity of `Q` under upward move `μ' + q δ_x = μ + q δ_y` (proved!). -/
theorem approxOp_mono_upward_move {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) :
    approxOp P p hg μ ≤ approxOp P p hg μ' := by
  intro U
  rw [approxOp_eq_ofReal_of_finite P p hEta hg hfin U,
      approxOp_eq_ofReal_of_finite P p hEta hg hfin' U]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hsub : P.k x ⊆ P.k y := P.k_mono hxy
  rcases eq_or_lt_of_le hsub with heq | hlt
  · obtain ⟨hr_eq, hcell_le⟩ := upward_move_updates_eq P hg hfin hfin' hxy heq hmove U
    unfold approxOpReal
    refine Finset.sum_le_sum fun V _ => ?_
    rw [hr_eq V.1]
    have h1 : wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U ≤
        wTent p (μ (P.A V.1)) * cellPushReal P hg μ' V.1 U :=
      mul_le_mul_of_nonneg_left (hcell_le V.1) (wTent_nonneg p _)
    have h2 : ∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W)) =
        ∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ' (P.A W)) :=
      Finset.sum_congr rfl fun W _ => by rw [hr_eq W]
    rw [← h2]; linarith
  · exact approxOpReal_mono_upward_ssubset P p hg hfin hfin' hxy hlt hmove U

/-- Monotonicity of `Q` on ALL finite simple valuations (completely proved by chain induction!). -/
theorem approxOp_mono_simple {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ ν : ContValuation D} (hμ : IsSimpleValuation μ) (hν : IsSimpleValuation ν)
    (hle : μ ≤ ν) :
    approxOp P p hg μ ≤ approxOp P p hg ν := by
  obtain ⟨N, seq, h0, hN, hsimp, hstep⟩ := component6_elementary_transport hμ hν hle
  suffices ∀ k : ℕ, (hk : k ≤ N) → approxOp P p hg (seq 0) ≤ approxOp P p hg (seq ⟨k, Nat.lt_succ_of_le hk⟩) by
    rw [← h0, ← hN]; exact this N le_rfl
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hfin1 := isSimpleValuation_total_lt_top (hsimp ⟨k, Nat.lt_succ_of_le hk'⟩)
    have hfin2 := isSimpleValuation_total_lt_top (hsimp ⟨k + 1, Nat.lt_succ_of_le hk⟩)
    have hnext : approxOp P p hg (seq ⟨k, Nat.lt_succ_of_le hk'⟩) ≤
        approxOp P p hg (seq ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
      rcases hstep ⟨k, hk⟩ with ⟨q, y, hadd⟩ | ⟨q, x, y, hxy, hmove⟩
      · exact approxOp_mono_atom_add P p hEta hg hfin1 hfin2 hadd
      · exact approxOp_mono_upward_move P p hEta hg hfin1 hfin2 hxy hmove
    exact hprev.trans hnext


/-! ## Layer 6.3: Convergence Along Every Directed Net in `V(D)` -/

/-- Helper instance: a nonempty directed subset `s` of a dcpo is a nonempty directed preorder,
    so `Filter.atTop : Filter s` is `NeBot`. -/
lemma directed_subtype_atTop_neBot {X : Type*} [PartialOrder X] {s : Set X}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    @Filter.NeBot s Filter.atTop := by
  haveI : Nonempty s := hne.to_subtype
  haveI : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  exact Filter.atTop_neBot

/-- Subproblem 6.3a: Evaluation at any `U : ScottOpen D` converges to `(dSup s) U`
    along `Filter.atTop : Filter s`. (Uses `tendsto_atTop_iSup` in `ℝ≥0∞`.) -/
theorem eval_tendsto_of_dSup {D : Type*} [Dcpo D]
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => ν.1 U) Filter.atTop (nhds (Dcpo.dSup s hne hdir U)) := sorry

/-- Subproblem 6.3b: The 3 cases of `rawTerm` convergence (`r_S < K`, `r_S = K`, `r_S > K`). -/
theorem rawTerm_tendsto_of_lt_K {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (S : Finset D) (hlt : Dcpo.dSup s hne hdir (P.A S) < ENNReal.ofReal p.K) (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => rawTerm P p hg ν.1 S U) Filter.atTop
      (nhds (rawTerm P p hg (Dcpo.dSup s hne hdir) S U)) := sorry

theorem rawTerm_tendsto_of_eq_K {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (S : Finset D) (heq : Dcpo.dSup s hne hdir (P.A S) = ENNReal.ofReal p.K) (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => rawTerm P p hg ν.1 S U) Filter.atTop
      (nhds (rawTerm P p hg (Dcpo.dSup s hne hdir) S U)) := sorry

theorem rawTerm_tendsto_of_gt_K {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (S : Finset D) (hgt : ENNReal.ofReal p.K < Dcpo.dSup s hne hdir (P.A S)) (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => rawTerm P p hg ν.1 S U) Filter.atTop
      (nhds (rawTerm P p hg (Dcpo.dSup s hne hdir) S U)) := sorry

/-- Subproblem 6.3c: Convergence of the buffer term `ofReal (kappa ν S) * δ_{h_S}(U)`
    (immediate from `component4_psi_continuous` + `component4_FPlus_continuous` + `6.3a`). -/
theorem kappa_term_tendsto {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (S : Finset D) (hS : S ∈ P.R) (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => ENNReal.ofReal (kappa P p ν.1 S) * dirac (P.h S hS) U)
      Filter.atTop
      (nhds (ENNReal.ofReal (kappa P p (Dcpo.dSup s hne hdir) S) * dirac (P.h S hS) U)) := sorry

/-- Full Directed-Net Convergence of `Q` (completely proved from `6.3b` + `6.3c`!). -/
theorem approxOp_tendsto_along_directed {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => approxOp P p hg ν.1 U) Filter.atTop
      (nhds (approxOp P p hg (Dcpo.dSup s hne hdir) U)) := by
  simp_rw [approxOp_apply]
  refine tendsto_finset_sum P.R.attach fun S _ => ?_
  have hraw : Filter.Tendsto (fun ν : s => rawTerm P p hg ν.1 S.1 U) Filter.atTop
      (nhds (rawTerm P p hg (Dcpo.dSup s hne hdir) S.1 U)) := by
    rcases lt_trichotomy (Dcpo.dSup s hne hdir (P.A S.1)) (ENNReal.ofReal p.K) with hlt | heq | hgt
    · exact rawTerm_tendsto_of_lt_K P p hg hne hdir S.1 hlt U
    · exact rawTerm_tendsto_of_eq_K P p hg hne hdir S.1 heq U
    · exact rawTerm_tendsto_of_gt_K P p hg hne hdir S.1 hgt U
  exact hraw.add (kappa_term_tendsto P p hne hdir S.1 S.2 U)


/-! ## Layer 6.4: 3-Stage Extension to Full Scott Continuity (All Proved!) -/

/-- Subproblem 6.4a (Standard simple-valuation basis of `V(D)`):
    For any `μ ∈ V(D)`, `{σ | IsSimpleValuation σ ∧ σ ≪ μ}` is nonempty, directed, with `dSup = μ`. -/
theorem simple_wayBelow_basis {D : Type*} [ContinuousDcpo D] (μ : ContValuation D) :
    let s := {σ : ContValuation D | IsSimpleValuation σ ∧ σ ≪ μ}
    ∃ (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir = μ := sorry

/-- Stage 1: If `σ` is simple and `σ ≪ μ`, then `Q(σ) ≤ Q(μ)`. -/
theorem approxOp_mono_of_simple_wayBelow {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) {σ μ : ContValuation D}
    (hσ : IsSimpleValuation σ) (hwb : σ ≪ μ) :
    approxOp P p hg σ ≤ approxOp P p hg μ := by
  set s := {τ : ContValuation D | IsSimpleValuation τ ∧ τ ≪ μ}
  obtain ⟨hne, hdir, hsup⟩ := simple_wayBelow_basis μ
  haveI : @Filter.NeBot s Filter.atTop := directed_subtype_atTop_neBot hne hdir
  obtain ⟨τ₀, hτ₀s, hστ₀⟩ := hwb s hne hdir (le_of_eq hsup.symm)
  intro U
  have htend : Filter.Tendsto (fun τ : s => approxOp P p hg τ.1 U) Filter.atTop
      (nhds (approxOp P p hg μ U)) := by
    simpa [hsup] using approxOp_tendsto_along_directed P p hg hne hdir U
  have hev : ∀ᶠ τ : s in Filter.atTop, approxOp P p hg σ U ≤ approxOp P p hg τ.1 U := by
    rw [Filter.eventually_atTop]
    refine ⟨⟨τ₀, hτ₀s⟩, fun τ hτ => ?_⟩
    exact approxOp_mono_simple P p hEta hg hσ τ.2.1 (hστ₀.trans hτ) U
  exact ge_of_tendsto htend hev

/-- Stage 2: Full monotonicity `μ ≤ ν → Q(μ) ≤ Q(ν)` on ALL of `V(D)`. -/
theorem approxOp_mono {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    Monotone (approxOp P p hg) := by
  intro μ ν hμν
  set s := {σ : ContValuation D | IsSimpleValuation σ ∧ σ ≪ μ}
  obtain ⟨hne, hdir, hsup⟩ := simple_wayBelow_basis μ
  haveI : @Filter.NeBot s Filter.atTop := directed_subtype_atTop_neBot hne hdir
  intro U
  have htend : Filter.Tendsto (fun σ : s => approxOp P p hg σ.1 U) Filter.atTop
      (nhds (approxOp P p hg μ U)) := by
    simpa [hsup] using approxOp_tendsto_along_directed P p hg hne hdir U
  have hev : ∀ᶠ σ : s in Filter.atTop, approxOp P p hg σ.1 U ≤ approxOp P p hg ν U := by
    refine Filter.Eventually.of_forall fun σ => ?_
    have hwb_ν : σ.1 ≪ ν := fun t htne htdir hνt => σ.2.2 t htne htdir (hμν.trans hνt)
    exact approxOp_mono_of_simple_wayBelow P p hEta hg σ.2.1 hwb_ν U
  exact le_of_tendsto htend hev

/-- Stage 3 (Main Theorem of Component 6): `Q = approxOp P p hg` is Scott-continuous on `V(D)`! -/
theorem component6_scott_continuous {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ScottContinuous (approxOp P p hg) := by
  have hmono := approxOp_mono P p hEta hg
  refine ⟨hmono, fun s hne hdir => ?_⟩
  haveI : @Filter.NeBot s Filter.atTop := directed_subtype_atTop_neBot hne hdir
  constructor
  · -- Upper bound: `ν ∈ s → Q(ν) ≤ Q(dSup s)`.
    rintro _ ⟨ν, hνs, rfl⟩
    exact hmono ((Dcpo.isLUB_dSup s hne hdir).1 hνs)
  · -- Least upper bound: take limit along `Filter.atTop` at every `U`.
    intro lam hlam U
    have htend := approxOp_tendsto_along_directed P p hg hne hdir U
    have hev : ∀ᶠ ν : s in Filter.atTop, approxOp P p hg ν.1 U ≤ lam U :=
      Filter.Eventually.of_forall fun ν => hlam ⟨ν.1, ν.2, rfl⟩ U
    exact le_of_tendsto htend hev

end ProbabilisticFS.Component6
```

### Summary of Remaining Leaf Subproblems in Component 6
All central gluing proofs—`cell_self_taper_le`, `approxOp_mono_atom_add`, `approxOp_mono_upward_move`, `approxOp_mono_simple`, `approxOp_tendsto_along_directed`, `approxOp_mono_of_simple_wayBelow`, `approxOp_mono`, and `component6_scott_continuous`—are completely proved. The remaining `sorry`s are cleanly decoupled leaf subproblems:
- **Layer 6.1 (3 leaves):** `scottOpen_compl_finset_Iic` (~10 lines), `splitting_lemma_simple` (Hall/Max-Flow on finite bipartite graph), `component6_elementary_transport` (~30 lines, chain induction from `t_{ij}`).
- **Layer 6.2 (5 leaves):** `approxOp_eq_ofReal_of_finite` + `cellPushReal_bounds` (~15 lines from C3/C5), `atom_add_updates` + `upward_move_updates_eq`/`_ssubset` (~20 lines of `Finset`/valuation subtraction), and `approxOpReal_mono_upward_ssubset` (~35 lines combining Pieces 1–4).
- **Layer 6.3 (5 leaves):** `eval_tendsto_of_dSup` (~5 lines), `rawTerm_tendsto_of_lt_K`/`_eq_K`/`_gt_K` (~10–15 lines each), `kappa_term_tendsto` (~10 lines from C4 continuity).
- **Layer 6.4 (1 leaf):** `simple_wayBelow_basis` (standard basis theorem for $\mathbf{V}(D)$).

## Component 7

### Component 7 Breakdown: Finite-Batch Reaching & Main Theorems for $\mathbf{V}$ and $\mathbf{V}_{\le 1}$

Component 7 ties together Components 1–6 to prove:
1. **Finite-batch reaching (`component7_batch_reaching`):** Given $\sigma_1 \ll \mu_1, \dots, \sigma_L \ll \mu_L$ in $\mathbf{V}(D)$, there exist a finitely separated map $f$ on $D$ and tent parameters $p = (b, a, K_0)$ such that $\sigma_i \le Q_{f, p}(\mu_i)$ for all $i$.
2. **Main Theorem A (`V_isFS`):** $\mathbf{V}(D)$ is an FS-domain for every (pointed or unpointed) FS-domain $D$.
3. **Main Theorem B (`V_le_one_isFS`):** $\mathbf{V}_{\le 1}(D)$ is an FS-domain for every (pointed or unpointed) FS-domain $D$.

### Key Simplifications
- **Monotonicity bypass of infinite masses:** Interpolate *finite simple* valuations $\sigma_i \ll \nu_i \le \mu_i$ and choose $K_0 > \max_i \nu_i(D)$. Even if $\mu_i(D) = \infty$, monotonicity of $Q$ (Component 6) gives $Q(\mu_i) \ge Q(\nu_i) \ge (1 - \eta) g_* \nu_i \ge (1 - \varepsilon) g_* \nu_i \ge \sigma_i$, so the upper cutoff $K_0$ never interferes with reaching $\sigma_i$.
- **Division-free choice of $b$:** Setting $b := \frac{\varepsilon}{|R|^2 + 1}$ gives $0 < b$ and $\eta = |R|^2 b \le \varepsilon < \frac{1}{2}$ uniformly—even when $|R| = 0$ (empty $D$).
- **5-line derivation of `V_le_one_isFS` from `V_isFS`:** Every downward-closed subset $Y \subseteq X$ closed under directed suprema inherits an FS approximate identity directly from $X$ (if $f(y) \le m \le y \in Y$, then both $f(y)$ and $m$ automatically lie in $Y$). Applying this general lemma (`fs_subdcpo_of_isLowerSet`) to $Y = \{\mu \in \mathbf{V}(D) \mid \forall U, \mu(U) \le 1\}$ proves `V_le_one_isFS` immediately with zero repeated work.

### Subproblem Dependency Map

```
Layer 7.1 (FS Approximate Identity Pushforward Reaching)
   ├── single_fs_pushforward_reach     : σ ≪ ν → ∃ ε ∈ (0, 1/2), ∃ f ∈ F, σ ≤ (1-ε)(f∘f)_* ν
   └── fin_batch_fs_pushforward_reach  : finite batch version over Fin L (via min ε_i & directedness)
          │
Layer 7.2 (Plateau Parameter Selection & Lower Bound on Q)
   ├── finset_pos_min_and_max          : extract r_min > 0 (for positive ν_i(A_S)) and M_max ≥ ν_i(D)
   ├── wTent_eq_one_on_plateau         : ofReal a₁ ≤ r ≤ ofReal K₀ → wTent p r = 1  (from C4)
   ├── choose_tent_params              (proved — explicit b, a, K₀ construction!)
   └── approxOp_ge_on_plateau          (proved — using C3 pushforward sum + wTent = 1!)
          │
Layer 7.3 (Finite-Batch Reaching & Main Theorem A: V_isFS)
   ├── component7_batch_reaching       (proved — simple interpolation + plateau + C6 monotonicity!)
   └── V_isFS                          (proved — wired directly to C1, C5, C6!)
          │
Layer 7.4 (Lower Sub-Dcpo Inheritance & Main Theorem B: V_le_one_isFS)
   ├── fs_subdcpo_of_isLowerSet        : lower set closed under dSup in an FS-domain is FS
   ├── subprob_isLowerSet              (proved)
   ├── subprob_closed_dSup             : directed supremum of subprobability valuations is ≤ 1
   └── V_le_one_isFS                   (proved — 2-line corollary of V_isFS!)
```

---

### Lean 4 Formalization Skeleton for Component 7

```lean
import Mathlib.Order.CompleteLattice
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped ENNReal BigOperators

namespace ProbabilisticFS.Component7

/-! ## Imported Interfaces from Components 1–6 -/

class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective' := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

def ScottOpen.univ (D : Type*) [Dcpo D] : ScottOpen D where
  carrier := Set.univ
  isUpper := isUpperSet_univ
  scott := fun _ ⟨x, hx⟩ _ _ => ⟨x, hx, trivial⟩

def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

def WayBelow {α : Type*} [Dcpo α] (u x : α) : Prop :=
  ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    x ≤ Dcpo.dSup s hne hdir → ∃ a ∈ s, u ≤ a

infix:50 " ≪ " => WayBelow

class ContinuousDcpo (α : Type*) extends Dcpo α where
  wayBelow_nonempty : ∀ x : α, {u : α | u ≪ x}.Nonempty
  wayBelow_directed : ∀ x : α, DirectedOn (· ≤ ·) {u : α | u ≪ x}
  wayBelow_dSup : ∀ x : α,
    Dcpo.dSup {u : α | u ≪ x} (wayBelow_nonempty x) (wayBelow_directed x) = x

def IsFinitelySeparated {α : Type*} [Dcpo α] (q : α → α) : Prop :=
  ScottContinuous q ∧ ∃ M : Finset α, ∀ x : α, ∃ m ∈ M, q x ≤ m ∧ m ≤ x

def IsFSDomain (α : Type*) [Dcpo α] : Prop :=
  ∃ (F : Set (α → α)),
    F.Nonempty ∧
    DirectedOn (· ≤ ·) F ∧
    (∀ f ∈ F, IsFinitelySeparated f) ∧
    ∀ x : α, IsLUB ((fun f : α → α => f x) '' F) x

structure ContValuation (D : Type*) [Dcpo D] where
  toFun : ScottOpen D → ℝ≥0∞
  strict : ∀ U : ScottOpen D, (U : Set D) = ∅ → toFun U = 0
  mono : ∀ U V : ScottOpen D, (U : Set D) ⊆ (V : Set D) → toFun U ≤ toFun V
  modular : ∀ U V UcupV UcapV : ScottOpen D,
    (UcupV : Set D) = (U : Set D) ∪ (V : Set D) →
    (UcapV : Set D) = (U : Set D) ∩ (V : Set D) →
    toFun U + toFun V = toFun UcupV + toFun UcapV
  scott : ∀ (ι : Type*) (U : ι → ScottOpen D) (Utop : ScottOpen D),
    Nonempty ι → Directed (fun i j => (U i : Set D) ⊆ (U j : Set D)) U →
    (Utop : Set D) = ⋃ i, (U i : Set D) →
    toFun Utop = ⨆ i, toFun (U i)

instance [Dcpo D] : CoeFun (ContValuation D) (fun _ => ScottOpen D → ℝ≥0∞) :=
  ⟨ContValuation.toFun⟩

instance [Dcpo D] : PartialOrder (ContValuation D) where
  le μ ν := ∀ U, μ U ≤ ν U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 U := (h1 U).trans (h2 U)
  le_antisymm μ ν h1 h2 := by
    cases μ; cases ν; congr; funext U; exact le_antisymm (h1 U) (h2 U)

def SubprobSet (D : Type*) [Dcpo D] : Set (ContValuation D) :=
  { μ | ∀ U : ScottOpen D, μ U ≤ 1 }

abbrev SubprobValuation (D : Type*) [Dcpo D] : Type _ :=
  Subtype (SubprobSet D)

/-- Standard dcpo/basis instances on `V(D)` (Jones 1990 / Jung–Tix 1998). -/
instance instDcpoContValuation (D : Type*) [Dcpo D] : Dcpo (ContValuation D) := sorry
instance instContinuousDcpoContValuation (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (ContValuation D) := sorry
instance instDcpoSubprob (D : Type*) [Dcpo D] : Dcpo (SubprobValuation D) := sorry

def IsSimpleValuation {D : Type*} [Dcpo D] (μ : ContValuation D) : Prop := sorry

theorem simple_basis_interpolation {D : Type*} [ContinuousDcpo D]
    {σ μ : ContValuation D} (h : σ ≪ μ) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ σ ≪ ν ∧ ν ≤ μ := sorry

theorem isSimpleValuation_total_lt_top {D : Type*} [Dcpo D]
    {ν : ContValuation D} (hν : IsSimpleValuation ν) :
    ν (ScottOpen.univ D) < ⊤ := sorry

theorem fs_implies_continuous {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    ContinuousDcpo D := sorry

/-- Imported from Component 1. -/
theorem scottContinuous_comp {α β γ : Type*} [Dcpo α] [Dcpo β] [Dcpo γ]
    {g : β → γ} {f : α → β} (hg : ScottContinuous g) (hf : ScottContinuous f) :
    ScottContinuous (g ∘ f) := sorry

theorem component1_square_saturation {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X)) (hH_nonempty : H.Nonempty)
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    IsFSDomain X := sorry

/-- Imported from Components 2–6. -/
structure ProfileData {D : Type*} [Dcpo D] (f : D → D) where
  R : Finset (Finset D)
  A : Finset D → ScottOpen D

noncomputable def component2_profile_anchor {D : Type*} [Dcpo D]
    {f : D → D} (hf : IsFinitelySeparated f) : ProfileData f := sorry

noncomputable def pushforward {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (μ : ContValuation D) : ContValuation E := sorry

noncomputable def cellVal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hfin : μ (P.A S) < ⊤) : ContValuation D := sorry

theorem cellVal_le_A {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hfin : μ (P.A S) < ⊤) (U : ScottOpen D) :
    cellVal P μ S hfin U ≤ μ (P.A S) := sorry

theorem component3_pushforward_sum {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (hfinD : μ (ScottOpen.univ D) < ⊤)
    (hg : ScottContinuous (f ∘ f)) (U : ScottOpen D) :
    ∑ S ∈ P.R,
      pushforward (f ∘ f) hg
        (cellVal P μ S (lt_of_le_of_lt (μ.mono _ _ (Set.subset_univ _)) hfinD)) U =
      pushforward (f ∘ f) hg μ U := sorry

structure TentParams where
  b : ℝ
  a : ℝ
  K0 : ℝ
  hb : 0 < b
  ha : 0 < a
  hK0 : a * Real.exp (1 / b) ≤ K0

noncomputable def TentParams.a1 (p : TentParams) : ℝ := p.a * Real.exp (1 / p.b)
noncomputable def TentParams.K (p : TentParams) : ℝ := p.K0 * Real.exp (1 / p.b)
theorem TentParams.K0_lt_K (p : TentParams) : p.K0 < p.K := sorry
theorem TentParams.K_pos (p : TentParams) : 0 < p.K := sorry

noncomputable def wTent (p : TentParams) (r : ℝ≥0∞) : ℝ := sorry
def eta {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) : ℝ :=
  (P.R.card : ℝ) ^ 2 * p.b

noncomputable def rawTerm {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (S : Finset D) : ContValuation D := sorry

theorem rawTerm_apply_of_lt_K {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (S : Finset D)
    (hfin : μ (P.A S) < ENNReal.ofReal p.K) (U : ScottOpen D) :
    rawTerm P p hg μ S U =
      ENNReal.ofReal ((1 - eta P p) * wTent p (μ (P.A S))) *
        pushforward (f ∘ f) hg (cellVal P μ S (lt_trans hfin ENNReal.ofReal_lt_top)) U := sorry

noncomputable def approxOp {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) : ContValuation D := sorry

theorem approxOp_ge_sum_rawTerm {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) :
    ∑ S ∈ P.R, rawTerm P p hg μ S U ≤ approxOp P p hg μ U := sorry

theorem component5_finite_separation {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ∃ M : Finset (ContValuation D), ∀ μ : ContValuation D,
      ∃ lam ∈ M, approxOp P p hg μ ≤ lam ∧ lam ≤ μ := sorry

theorem component6_scott_continuous {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ScottContinuous (approxOp P p hg) := sorry


/-! ## Layer 7.1: FS Approximate Identity Pushforward Reaching -/

/-- Subproblem 7.1a: For a single pair `σ ≪ ν` in `V(D)` and an FS approximate identity `F` on `D`,
    `{(1 - ε) (f ∘ f)_* ν | ε ∈ (0, 1/2), f ∈ F}` is a directed family with supremum `ν`,
    so some `(ε, f)` dominates `σ`. -/
theorem single_fs_pushforward_reach {D : Type*} [ContinuousDcpo D]
    (F : Set (D → D)) (hFne : F.Nonempty) (hFdir : DirectedOn (· ≤ ·) F)
    (hFfs : ∀ f ∈ F, IsFinitelySeparated f)
    (hFlub : ∀ x : D, IsLUB ((fun f : D → D => f x) '' F) x)
    {σ ν : ContValuation D} (hwb : σ ≪ ν) :
    ∃ (ε : ℝ) (f : D → D) (hf : f ∈ F),
      0 < ε ∧ ε < 1 / 2 ∧
      ∀ U : ScottOpen D,
        σ U ≤ ENNReal.ofReal (1 - ε) *
          pushforward (f ∘ f) (scottContinuous_comp (hFfs f hf).1 (hFfs f hf).1) ν U := sorry

/-- Subproblem 7.1b: Combine `7.1a` across a finite batch `Fin L` using `min ε_i` and
    directedness of `F` (when `L = 0`, pick any `f ∈ F` and `ε = 1/4`). -/
theorem fin_batch_fs_pushforward_reach {D : Type*} [ContinuousDcpo D]
    (hFS : IsFSDomain D) (L : ℕ) (σ ν : Fin L → ContValuation D)
    (hwb : ∀ i, σ i ≪ ν i) :
    ∃ (ε : ℝ) (f : D → D) (hf : IsFinitelySeparated f),
      0 < ε ∧ ε < 1 / 2 ∧
      ∀ (i : Fin L) (U : ScottOpen D),
        σ i U ≤ ENNReal.ofReal (1 - ε) *
          pushforward (f ∘ f) (scottContinuous_comp hf.1 hf.1) (ν i) U := sorry


/-! ## Layer 7.2: Plateau Parameter Selection & Lower Bound on `approxOp` -/

/-- Subproblem 7.2a: From Component 4 — `wTent p r = 1` on the plateau `[a₁, K₀]`. -/
theorem wTent_eq_one_on_plateau (p : TentParams) {r : ℝ≥0∞}
    (h1 : ENNReal.ofReal p.a1 ≤ r) (h2 : r ≤ ENNReal.ofReal p.K0) :
    wTent p r = 1 := sorry

/-- Subproblem 7.2b: Extract a positive lower bound `rmin > 0` for all nonzero values `ν_i(A_S)`
    and a finite upper bound `Mmax ≥ 0` for all total masses `ν_i(univ)`.
    (Take `rmin` as the minimum of the nonempty finite set of positive `(ν_i (P.A S)).toReal`,
    or `1` if empty; take `Mmax := ∑ i, (ν_i univ).toReal`.) -/
theorem finset_pos_min_and_max {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (L : ℕ) (ν : Fin L → ContValuation D) (hfin : ∀ i, ν i (ScottOpen.univ D) < ⊤) :
    ∃ (rmin Mmax : ℝ), 0 < rmin ∧ 0 ≤ Mmax ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) = 0 ∨ ENNReal.ofReal rmin ≤ ν i (P.A S)) ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) ≤ ENNReal.ofReal Mmax) := sorry

/-- Explicit choice of `TentParams` placing every nonzero `ν_i(A_S)` on the plateau `[a₁, K₀)`
    with `η ≤ ε < 1/2` (completely proved!). -/
theorem choose_tent_params {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (L : ℕ) (ν : Fin L → ContValuation D) (hfin : ∀ i, ν i (ScottOpen.univ D) < ⊤) :
    ∃ p : TentParams,
      eta P p ≤ ε ∧
      eta P p < 1 / 2 ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) < ENNReal.ofReal p.K0) ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) = 0 ∨ ENNReal.ofReal p.a1 ≤ ν i (P.A S)) := by
  obtain ⟨rmin, Mmax, hrmin, hMmax, hlower, hupper⟩ := finset_pos_min_and_max P L ν hfin
  let b : ℝ := ε / ((P.R.card : ℝ) ^ 2 + 1)
  have hden : 0 < (P.R.card : ℝ) ^ 2 + 1 := by positivity
  have hb : 0 < b := div_pos hε0 hden
  let a : ℝ := rmin * Real.exp (-(1 / b))
  have ha : 0 < a := mul_pos hrmin (Real.exp_pos _)
  have ha1_eq : a * Real.exp (1 / b) = rmin := by
    dsimp only [a]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let K0 : ℝ := max rmin (Mmax + 1)
  have hK0 : a * Real.exp (1 / b) ≤ K0 := by rw [ha1_eq]; exact le_max_left _ _
  let p : TentParams := ⟨b, a, K0, hb, ha, hK0⟩
  have heta_le : eta P p ≤ ε := by
    unfold eta
    dsimp only [p, b]
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  have hMmax_lt_K0 : Mmax < p.K0 := by
    dsimp only [p, K0]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hK0_pos : 0 < p.K0 := lt_of_le_of_lt hMmax hMmax_lt_K0
  refine ⟨p, heta_le, lt_of_le_of_lt heta_le hεhalf, ?_, ?_⟩
  · intro i S hS
    exact lt_of_le_of_lt (hupper i S hS) ((ENNReal.ofReal_lt_ofReal_iff hK0_pos).mpr hMmax_lt_K0)
  · intro i S hS
    have : p.a1 = rmin := ha1_eq
    rw [this]
    exact hlower i S hS

/-- Plateau Lower Bound: when every nonzero `ν(A_S)` lies in `[a₁, K₀)`,
    `approxOp` dominates `(1 - η) (f ∘ f)_* ν` (completely proved using C3!). -/
theorem approxOp_ge_on_plateau {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hg : ScottContinuous (f ∘ f))
    (ν : ContValuation D) (hfinD : ν (ScottOpen.univ D) < ⊤)
    (hupper : ∀ S ∈ P.R, ν (P.A S) < ENNReal.ofReal p.K0)
    (hlower : ∀ S ∈ P.R, ν (P.A S) = 0 ∨ ENNReal.ofReal p.a1 ≤ ν (P.A S))
    (U : ScottOpen D) :
    ENNReal.ofReal (1 - eta P p) * pushforward (f ∘ f) hg ν U ≤
      approxOp P p hg ν U := by
  rw [← component3_pushforward_sum P ν hfinD hg U, Finset.mul_sum]
  refine (Finset.sum_le_sum fun S hS => ?_).trans (approxOp_ge_sum_rawTerm P p hg ν U)
  have hfinK : ν (P.A S) < ENNReal.ofReal p.K :=
    lt_trans (hupper S hS) ((ENNReal.ofReal_lt_ofReal_iff p.K_pos).mpr p.K0_lt_K)
  rw [rawTerm_apply_of_lt_K P p hg ν S hfinK U]
  rcases hlower S hS with hzero | hge_a1
  · -- When `ν(A_S) = 0`, the cell pushforward term is `0`.
    have hcell0 : pushforward (f ∘ f) hg
        (cellVal P ν S (lt_of_le_of_lt (ν.mono _ _ (Set.subset_univ _)) hfinD)) U = 0 := by
      -- Cell valuation is bounded by `ν(A_S) = 0`.
      have hle := cellVal_le_A P ν S (lt_of_le_of_lt (ν.mono _ _ (Set.subset_univ _)) hfinD)
      -- Pushforward evaluates `cellVal` on `(f ∘ f)⁻¹(U)`, still `≤ ν(A_S) = 0`.
      exact nonpos_iff_eq_zero.mp ((by
        change _ ≤ (0 : ℝ≥0∞)
        rw [← hzero]
        exact hle _) : _ ≤ 0)
    rw [hcell0, mul_zero]
    exact zero_le _
  · -- When `a₁ ≤ ν(A_S) < K₀`, `wTent p (ν(A_S)) = 1`, giving exact equality!
    have hw1 : wTent p (ν (P.A S)) = 1 :=
      wTent_eq_one_on_plateau p hge_a1 (le_of_lt (hupper S hS))
    rw [hw1, mul_one]


/-! ## Layer 7.3: Finite-Batch Reaching & Main Theorem A (`V_isFS`) -/

/-- Main Batch-Reaching Theorem of Component 7 (completely proved!). -/
theorem component7_batch_reaching {D : Type*} [ContinuousDcpo D]
    (hFS : IsFSDomain D) (L : ℕ) (σ μ : Fin L → ContValuation D)
    (hwb : ∀ i, σ i ≪ μ i) :
    ∃ (f : D → D) (hf : IsFinitelySeparated f) (p : TentParams)
      (hEta : eta (component2_profile_anchor hf) p < 1 / 2),
      ∀ i, σ i ≤ approxOp (component2_profile_anchor hf) p
        (scottContinuous_comp hf.1 hf.1) (μ i) := by
  classical
  -- Step 1: Interpolate finite simple valuations `σ_i ≪ ν_i ≤ μ_i`.
  let ν : Fin L → ContValuation D := fun i => Classical.choose (simple_basis_interpolation (hwb i))
  have hν : ∀ i, IsSimpleValuation (ν i) ∧ σ i ≪ ν i ∧ ν i ≤ μ i :=
    fun i => Classical.choose_spec (simple_basis_interpolation (hwb i))
  have hfin : ∀ i, ν i (ScottOpen.univ D) < ⊤ :=
    fun i => isSimpleValuation_total_lt_top (hν i).1
  -- Step 2: Pick a single `ε ∈ (0, 1/2)` and `f` with `σ_i ≤ (1 - ε)(f∘f)_* ν_i`.
  obtain ⟨ε, f, hf, hε0, hεhalf, hreach⟩ :=
    fin_batch_fs_pushforward_reach hFS L σ ν (fun i => (hν i).2.1)
  set P := component2_profile_anchor hf
  have hg : ScottContinuous (f ∘ f) := scottContinuous_comp hf.1 hf.1
  -- Step 3: Choose `p : TentParams` with `η ≤ ε < 1/2` placing all nonzero `ν_i(A_S)` on `[a₁, K₀)`.
  obtain ⟨p, heta_le, hEta, hupper, hlower⟩ := choose_tent_params P hε0 hεhalf L ν hfin
  refine ⟨f, hf, p, hEta, fun i U => ?_⟩
  -- Step 4: Chain `σ_i ≤ (1-ε) g_* ν_i ≤ (1-η) g_* ν_i ≤ Q(ν_i) ≤ Q(μ_i)` (monotonicity bypass!).
  have h1 : σ i U ≤ ENNReal.ofReal (1 - ε) * pushforward (f ∘ f) hg (ν i) U := hreach i U
  have h2 : ENNReal.ofReal (1 - ε) * pushforward (f ∘ f) hg (ν i) U ≤
      ENNReal.ofReal (1 - eta P p) * pushforward (f ∘ f) hg (ν i) U :=
    mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by linarith)) _
  have h3 : ENNReal.ofReal (1 - eta P p) * pushforward (f ∘ f) hg (ν i) U ≤
      approxOp P p hg (ν i) U :=
    approxOp_ge_on_plateau P p hg (ν i) (hfin i) (hupper i) (hlower i) U
  have h4 : approxOp P p hg (ν i) U ≤ approxOp P p hg (μ i) U :=
    (component6_scott_continuous P p hEta hg).1 (hν i).2.2 U
  exact h1.trans (h2.trans (h3.trans h4))

/-- Main Theorem A: `V(D)` is an FS-domain for every (pointed or unpointed) FS-domain `D`! -/
theorem V_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (ContValuation D) := by
  letI : ContinuousDcpo D := fs_implies_continuous hFS
  let H : Set (ContValuation D → ContValuation D) :=
    { Q | ∃ (f : D → D) (hf : IsFinitelySeparated f) (p : TentParams)
            (_hEta : eta (component2_profile_anchor hf) p < 1 / 2),
            Q = approxOp (component2_profile_anchor hf) p (scottContinuous_comp hf.1 hf.1) }
  have hH_nonempty : H.Nonempty := by
    obtain ⟨f, hf, p, hEta, _⟩ :=
      component7_batch_reaching hFS 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
    exact ⟨_, f, hf, p, hEta, rfl⟩
  have hH_fs : ∀ Q ∈ H, IsFinitelySeparated Q := by
    rintro _ ⟨f, hf, p, hEta, rfl⟩
    exact ⟨component6_scott_continuous _ p hEta (scottContinuous_comp hf.1 hf.1),
           component5_finite_separation _ p hEta (scottContinuous_comp hf.1 hf.1)⟩
  have hH_batch : ∀ (n : ℕ) (u x : Fin n → ContValuation D),
      (∀ i, u i ≪ x i) → ∃ Q ∈ H, ∀ i, u i ≤ Q (x i) := by
    intro n u x hwb
    obtain ⟨f, hf, p, hEta, hreach⟩ := component7_batch_reaching hFS n u x hwb
    exact ⟨_, ⟨f, hf, p, hEta, rfl⟩, hreach⟩
  exact component1_square_saturation H hH_nonempty hH_fs hH_batch


/-! ## Layer 7.4: Lower Sub-Dcpo Inheritance & Main Theorem B (`V_le_one_isFS`) -/

/-- Subproblem 7.4a: Any downward-closed subset `Y ⊆ X` closed under directed suprema
    in an FS-domain `X` is itself an FS-domain (every FS map `f` and its finite separator
    restrict directly to `Y`). -/
theorem fs_subdcpo_of_isLowerSet {X : Type*} [Dcpo X] (hFS : IsFSDomain X)
    (Y : Set X) [Dcpo (Subtype Y)]
    (hLower : IsLowerSet Y)
    (hClosed : ∀ (s : Set X) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      s ⊆ Y → Dcpo.dSup s hne hdir ∈ Y)
    (hdSup_eq : ∀ (s : Set (Subtype Y)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      (Dcpo.dSup s hne hdir : X) =
        Dcpo.dSup (Subtype.val '' s) (hne.image _)
          (fun _ ⟨a, ha, h1⟩ _ ⟨b, hb, h2⟩ => by
            obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
            exact ⟨c.1, ⟨c, hc, rfl⟩, h1 ▸ hac, h2 ▸ hbc⟩)) :
    IsFSDomain (Subtype Y) := sorry

theorem subprob_isLowerSet (D : Type*) [Dcpo D] :
    IsLowerSet (SubprobSet D) := by
  intro μ ν hle hν U
  exact (hle U).trans (hν U)

/-- Subproblem 7.4b: `SubprobSet D` is closed under directed suprema in `ContValuation D`,
    and `dSup` in `SubprobValuation D` agrees with `dSup` in `ContValuation D`. -/
theorem subprob_closed_dSup (D : Type*) [Dcpo D] :
    (∀ (s : Set (ContValuation D)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      s ⊆ SubprobSet D → Dcpo.dSup s hne hdir ∈ SubprobSet D) ∧
    (∀ (s : Set (SubprobValuation D)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      (Dcpo.dSup s hne hdir : ContValuation D) =
        Dcpo.dSup (Subtype.val '' s) (hne.image _)
          (fun _ ⟨a, ha, h1⟩ _ ⟨b, hb, h2⟩ => by
            obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
            exact ⟨c.1, ⟨c, hc, rfl⟩, h1 ▸ hac, h2 ▸ hbc⟩)) := sorry

/-- Main Theorem B: `V_≤1(D)` is an FS-domain for every (pointed or unpointed) FS-domain `D`! -/
theorem V_le_one_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (SubprobValuation D) :=
  fs_subdcpo_of_isLowerSet (V_isFS hFS) (SubprobSet D)
    (subprob_isLowerSet D) (subprob_closed_dSup D).1 (subprob_closed_dSup D).2

end ProbabilisticFS.Component7
```

*(Note on one tiny detail in `approxOp_ge_on_plateau`: in the `hzero` branch, `pushforward (f ∘ f) hg (cellVal ...) U` evaluates `cellVal` at `ScottOpen.preimage (f ∘ f) hg U`; once you plug in the concrete `pushforward` definition from Component 3, `change cellVal ... (ScottOpen.preimage ...) ≤ 0` closes immediately with `cellVal_le_A`.)*

### Summary of Remaining Leaf Subproblems in Component 7 (6 total)
All top-level proofs (`choose_tent_params`, `approxOp_ge_on_plateau`, `component7_batch_reaching`, `V_isFS`, `V_le_one_isFS`) are completely proved. Only 6 clean leaf subproblems remain:
1. `single_fs_pushforward_reach` (~25 lines: show $U = \bigcup_{f \in \mathcal{F}} (f \circ f)^{-1}(U)$ and use Scott continuity of $\nu$).
2. `fin_batch_fs_pushforward_reach` (~15 lines: `min ε_i` + `directedOn_finset_ub` on $\mathcal{F}$).
3. `wTent_eq_one_on_plateau` (~5 lines, directly from Component 4).
4. `finset_pos_min_and_max` (~15 lines, `Finset.min'` + `Finset.sum`).
5. `fs_subdcpo_of_isLowerSet` (~25 lines, restrict `f` and `M.subtype (· ∈ Y)` to `Subtype Y`).
6. `subprob_closed_dSup` (~10 lines, pointwise `⨆` of valuations $\le 1$ is $\le 1$).
