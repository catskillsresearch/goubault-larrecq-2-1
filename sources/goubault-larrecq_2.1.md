# A few open problems in the theory of continuous valuations

**Jean Goubault-Larrecq**  
Université Paris-Saclay, CNRS, ENS Paris-Saclay,  
Laboratoire Méthodes Formelles, 91190 Gif-sur-Yvette, France  
`jgl@lmf.cnrs.fr`

Let $\overline{\mathbb{R}}_+$ be $\mathbb{R}_+ \cup \{\infty\}$, with $\infty$ largest. A *continuous valuation* on a topological space $X$ is a function $\nu$ from the lattice $\mathcal{O}X$ of open subsets of $X$ to $\overline{\mathbb{R}}_+$ that is *strict* ($\nu(\emptyset) = 0$), *Scott-continuous* ($\nu$ is monotonic and for every directed family $(U_i)_{i \in I}$ of open subsets of $X$, $\nu(\bigcup_{i \in I} U_i) = \sup_{i \in I} \nu(U_i)$) and *modular* (for all $U, V \in \mathcal{O}X$, $\nu(U) + \nu(V) = \nu(U \cup V) + \nu(U \cap V)$).

Continuous valuations are close cousins of measures, which were made popular in the semantics of programming languages by Claire Jones [1, 2]. Let $\mathbf{V}X$ denote the set of all continuous valuations on $X$, with the *stochastic ordering*: $\mu \leq \nu$ if and only if $\mu(U) \leq \nu(U)$ for every $U \in \mathcal{O}X$. With this ordering, $\mathbf{V}X$ is a directed-complete partial order (*a dcpo*), meaning that all directed families have a supremum. Equating every dcpo $X$ with the topological space obtained by equipping it with its Scott topology, this turns $\mathbf{V}$ into an endofunctor on the Cartesian-closed category $\mathbf{Dcpo}$ of all dcpos and Scott-continuous maps between them, whose action on morphisms is given by $\mathbf{V}f(\nu)(V) \stackrel{\text{def}}{=} \nu(f^{-1}(V))$ for every Scott-continuous map $f : X \to Y$ and every $V \in \mathcal{O}Y$. There are analogous endofunctors $\mathbf{V}_1$ of *probability* valuations ($\nu(X) = 1$) and of *subprobability* valuations ($\nu(X) \leq 1$).

It is often desirable to work in full Cartesian-closed subcategories of $\mathbf{Dcpo}$ with nicer properties, ideally of continuous dcpos. A standard use case is giving semantics of higher-order probabilistic programming languages, where the Cartesian-closed structure serves to interpret the higher-order part and $\mathbf{V}_{\leq 1}$ interprets domains of (sub)probabilistic choice.

Many candidate categories are excluded: $\mathbf{V}$ does not define an endofunctor on the full subcategories of continuous lattices, of bc-domains for example, while the category of continuous dcpos is not Cartesian-closed. The status of two candidates remains open: the category $\mathbf{FS}$ of *FS-domains* [3], and the category $\mathbf{RB}$ of *RB-domains*, a.k.a. *retracts of bifinite domains* [4]. $\mathbf{RB}$ is a full subcategory of $\mathbf{FS}$, but it is not known whether $\mathbf{RB} = \mathbf{FS}$ or not; this is mentioned in another paper in this volume.

The following questions, already asked by Achim Jung and Regina Tix [5] are therefore natural.

**Problem 2.1.** Does $\mathbf{V}$ define an endofunctor on $\mathbf{FS}$? What about $\mathbf{V}_{\leq 1}$, $\mathbf{V}_1$?

### References

[1] Claire Jones and Gordon Plotkin. A probabilistic powerdomain of evaluations. In *Proceedings of the 4th Annual Symposium on Logic in Computer Science*, pages 186–195. IEEE Computer Society Press, 1989.

[2] Claire Jones. *Probabilistic Non-Determinism*. PhD thesis, University of Edinburgh, 1990. Technical Report ECS-LFCS-90-105.

[3] Achim Jung. The classification of continuous domains. In *Proceedings of the Fifth Annual IEEE Symposium on Logic in Computer Science*, pages 35–40. IEEE Computer Society Press, 1990.

[4] Samson Abramsky and Achim Jung. Domain theory. In S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum, editors, *Handbook of Logic in Computer Science*, volume 3, pages 1–168. Oxford University Press, 1994.

[5] Achim Jung and Regina Tix. The troublesome probabilistic powerdomain. In A. Edalat, A. Jung, K. Keimel, and M. Kwiatkowska, editors, *Proc. 3rd Workshop on Computation and Approximation*, volume 13 of *Electronic Lecture Notes in Computer Science*, Amsterdam, The Netherlands, The Netherlands, 1998. Elsevier Science Publishers B. V. 23pp.
