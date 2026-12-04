# Jung–Tix 1998 — The troublesome probabilistic powerdomain (full extract)

Source: `sources/jung-tix-1998.pdf` (Achim Jung & Regina Tix).

Extracted with `pdftotext -layout`.

Theorem 8 cites Jones [12] for continuity of the probabilistic powerdomain with simple valuations as a basis — same blocking lemma as Jones Thm 5.2 / Cor 5.4. Useful for the Splitting Lemma formulation (Lemma 7) and FS/RB discussion.

    The Troublesome Probabilistic Powerdomain
                       Achim Jung                Regina Tix


Cite as:
A. Jung and R. Tix. The troublesome probabilistic powerdomain. In A. Edalat,
A. Jung, K. Keimel, and M. Kwiatkowska, editors, Proceedings of the Third Work-
shop on Computation and Approximation, volume 13 of Electronic Notes in The-
oretical Computer Science. Elsevier Science Publishers B.V., 1998. 23 pages.

                                      Abstract
         In [12] it is shown that the probabilistic powerdomain of a continuous
     domain is again continuous. The category of continuous domains, however,
     is not cartesian closed, and one has to look at subcategories such as RB,
     the retracts of bifinite domains. [8] offers a proof that the probabilistic
     powerdomain construction can be restricted to RB.
         In this paper, we give a counterexample to Graham’s proof and describe
     our own attempts at proving a closure result for the probabilistic power-
     domain construction. We have positive results for finite trees and finite
     reversed trees. These illustrate the difficulties we face, rather than being a
     satisfying answer to the question of whether the probabilistic powerdomain
     and function spaces can be reconciled.
         We are more successful with coherent or Lawson-compact domains.
     These form a category with many pleasing properties but they fall short
     of supporting function spaces.
         Along the way, we give a new proof of Jones’ Splitting Lemma.


1    Introduction
This paper attempts to highlight one of the unresolved issues in the theory of
the probabilistic powerdomain. Briefly, the question is whether the probabilistic
powerdomain construction can be defined on a universe of semantic domains
which is closed under the usual constructions. What we find, in particular, is that
the probabilistic powerdomain construction is in conflict with function spaces.
    The probabilistic powerdomain was first defined by Saheb-Djahromi in 1980,
[26]. It has since been studied extensively by Plotkin, Graham, Jones, Kirch,
Heckmann and the second author, [25, 8, 13, 12, 21, 9, 10, 28]. Originally, the
probabilistic powerdomain was introduced as a tool in denotational semantics

                                           1
but, more recently, Edalat demonstrated its usefulness in more mainstream math-
ematics, most notably in the theory of integration, [2, 4, 3].
    From a structural point of view, the probabilistic powerdomain construction
leads to domains with complex internal structure. Topologically, it produces
continuous rather than algebraic domains because of its connection with real
numbers. Order-theoretically, it seems to destroy all lattice-like structure (see
Example 14 below). The first phenomenon is not particularly worrying because
continuous domains have been studied alongside algebraic ones since the very
beginning of domain theory, [27, 7, 1]; the second is not new either as the Plotkin
powerdomain construction, [24], has a similar effect.
    Considering the use of domains in semantics, one would hope for a “universe”
of domains which allows one to perform all kinds of constructions easily and with-
out restrictions. Furthermore, one would like these constructions to have good
(i.e. meaningful) categorical properties and simple concrete definitions. One way
to go about creating such a semantic universe is to concentrate on the categorical
properties of the constructions. This is the route taken by axiomatic domain
theory, [6, 5]. The more traditional way is to define constructions concretely and
then prove the categorical properties. The latter approach frequently requires
additional assumptions about the spaces employed.
    Let us illustrate these two alternatives with the probabilistic powerdomain
construction. While it is true that the probabilistic powerdomain can be defined
for arbitrary dcpo’s (all topological spaces, in fact) and will always yield another
dcpo, it has been shown to satisfy the axioms for a commutative monad only
on the much smaller category CONT of continuous domains. If one wants to
insist on the categorical properties for all dcpo’s one must work with an abstract
definition of a probabilistic powerdomain (for example, as a free probabilistic
algebra), and one loses useful tools and intuitions from measure and integration
theory.
    On the other hand, the concrete approach is not without difficulties either. In
fact, the work reported in this paper leads us to believe that some problems may
be insurmountable. These difficulties stem from the fact that CONT as a whole
is not closed under the function space construction. In order to accommodate
function spaces it is necessary to confine oneself to one of the closed subcategories
of CONT. These have been completely classified, [15, 1], and the candidate cat-
egories in the present setting are RB (also known as RSFP) and FS. The more
lattice-like categories such as continuous Scott-domains are unsuitable because
the probabilistic powerdomain, like the Plotkin powerdomain, destroys existing
suprema. It was claimed in [25, 8] that the probabilistic powerdomain construc-
tion applied to an RB-domain yields another RB-domain. The proof offered is
not valid, unfortunately, and whether the statement holds or not is an open ques-
tion. We explore this problem in some detail in Section 3, concentrating on the
probabilistic powerdomain of finite posets. Even in this very restricted setting
the problem seems extremely difficult. Our positive results concern trees and re-

                                         2
versed trees but there does not seem to be an easy way to generalize the methods
to all finite posets.
    In the last section we explore a more lenient notion of “closed” category,
encouraged by our work on relational rather than functional semantics, [16]. We
are able to establish that the probabilistic powerdomain construction behaves well
on Lawson-compact domains. The proof is a bit technical but not too difficult.
A more structural proof, preferably applicable to all coherent spaces, would be
desirable.


2     Background
We assume familiarity with the theory of continuous domains as laid out in [1]
or [23].
    The definition of the probabilistic powerdomain employs the unit interval
I = [0, 1] ⊆ R. We will frequently refer to the order of approximation I on I,
which is characterized simply by a I b iff a = 0 or a < b.

Definition 1 Let (X, τ ) be a topological space. A valuation on X is a function
µ : τ → [0, 1] ⊆ R with the properties

    1. µ(∅) = 0;

    2. µ(O) + µ(U ) = µ(O ∪ U ) + µ(O ∩ U ), O, U ∈ τ ;

    3. O ⊆ U =⇒ µ(O) ≤ µ(U ).

In deviation from general practice we will also require a valuation to be Scott-
continuous with respect to the Scott-topologies on I and the complete lattice (τ, ⊆).
   The set of all (continuous) valuations on (X, τ ) is called the probabilistic
powerdomain of X. We denote it by PX. On PX one considers the pointwise
ordering between valuations

                    µ ≤ µ0     if   µ(O) ≤ µ0 (O) for all O ∈ τ .

    Valuations have a long history in measure and lattice theory, see [22] and
the references given there. As a construction in denotational semantics, the
probabilistic powerdomain was first defined by Saheb-Djahromi in [26], with the
additional restriction µ(X) = 1. The definition we have chosen is the one of [12].
It was later shown by Kirch, [21], that one can extend the range of valuations to
R0,+ or even R0,+ ∪ {∞}, retaining the core properties. This extension has the
advantage that we can freely add valuations

                             (µ + µ0 )(O) = µ(O) + µ0 (O)


                                           3
and multiply by non-negative scalars

                              (r · µ)(O) = r · µ(O) .

PX then becomes an ordered cone. For more details see [28]. For technical reasons
we will stick with Jones’ definition, i.e. we will limit the range of a valuation to
the unit interval.
   As every dcpo D is also a topological space when equipped with the Scott-
topology σ(D), we can define the probabilistic powerdomain on all dcpo’s. Be-
cause addition is a Scott-continuous operation on (R, ≤) it follows that PX is
again a dcpo if X = (D, σ(D)). Furthermore, if f : D → E is a Scott-continuous
map between dcpo’s then so is Pf : PD → PE, where

                      Pf (µ)(O) = µ(f −1 (O)),    O ∈ σ(E) .

It follows that P is indeed a functor on the category DCPO.
    Very little is known about the properties of this functor in general. How-
ever, if we restrict its domain of definition to CONT, the category of continuous
domains, then the situation is much better. That is because for continuous do-
mains we can make use of so-called simple valuations. In the remainder of this
section we develop the theory of simple valuations in as far as it is relevant for
the purposes of this paper.

Definition 2 A valuation is called simple if it takes on only finitely many dif-
ferent values.

   Alternatively, simple valuations can be characterised with the help of point
valuations, as follows.

Proposition 3 Let (X, τ ) be a topological space and x ∈ X. Then the following
defines a valuation ηx on X
                                    
                                      1, if x ∈ O;
                           ηx (O) =
                                      0, otherwise.

   We call ηx the point valuation centered at x.

Proposition 4 ([28]) On a sober space X, a valuation µ is simple     Pif and only
if it is expressible as a linear combination of point evaluations µ = m∈M rm ηm ,
where M is a finite subset of X.
                                P
    For
     P a simple valuation µ =      m∈M rm ηm the measure of an open set O is
just m∈O rm . On a finite poset D equipped with it Scott-topology σ(D), every
valuation is simple since there are only finitely many open sets. If we allow


                                         4
zero weights then we can write every valuation as a linear combination of point
evaluations                          X
                                 µ=      rx ηx
                                         x∈D

with the index set being all points of D. In this case, we can give the following
simple formula for the weights

                             rx = µ(↑x) − µ(↑x \ {x}) .                         (1)

   The key result for studying the probabilistic powerdomain construction on
continuous domains is the so-called Splitting Lemma:
                                                 P                 P
Lemma 5 ([12]) For two simple valuations µ = m∈M rm ηm and ν = n∈N rn ηn
on a continuous domain the following are equivalent
  1. µ ≤ ν.

  2. There exist non-negative real numbers (tm,n )m∈M,n∈N such that
                    X
       • ∀m ∈ M.       tm,n = rm ,
                     n∈N
                     X
        • ∀n ∈ N.          tm,n ≤ rn ,
                    m∈M
        • ∀m ∈ M, n ∈ N. If tm,n 6= 0 then m ≤ n.

    Throughout this paper, we will call the tm,n appearing in this characterisation
the transport numbers. Although the proof of the Splitting Lemma in [12] is very
pretty one may wonder whether there exists a more direct argument. We therefore
include the following.
Proof. We show (1) =⇒ (2), which is the difficult direction. Let us call a
family of non-negative real numbers (tm,n )m∈M,n∈N a semi-splitting if the following
is true:                       P
                     ∀m ∈ M.P n∈N tm,n ≤ rm
                     ∀n ∈ N.    m∈M tm,n ≤ rn
                     ∀m ∈ M, n ∈ N. tm,n 6= 0 =⇒ m ≤ n.
This, of course, is just a slight weakening of the conditions in the statement of
the lemma.
    The set of all semi-splittings is a subset of some Rk (where k = |N | · |M |),
which is non-empty (because the null vector belongs to it), closed (because it
is defined through inequalities), and bounded (because each tm,n is less than or
equal to rn and rm ). Therefore this set is compact in the usual metric topology
on Rk .                                                P
    For a given semi-splitting (tm,n )m∈M,n∈N we call ( n∈N tm,n )m∈M the rs-vector
(as in row summation). The goal is to show that there exists a semi-splitting

                                          5
whose rs-vector equals (rm )m∈M . Such a semi-splitting would satisfy the condi-
tions in (2).
    Since the set of all semi-splittings is compact, and since the passage from
semi-splittings to their rs-vectors is continuous, there exists a semi-splitting with
maximal rs-vector, where “maximal” is taken with respect to the coordinatewise
order on Rk . We will show that such a semi-splitting is indeed a splitting as
required.
    Assume, for the sake of contradiction, that (tm,n )m∈M,n∈N P   is a semi-splitting
with maximal rs-vector and that there exists m0 ∈ M with n∈N tm0 ,n < rm0 .
Define subsets M 0 ⊆ M , N 0 ⊆ N inductively by:
  1. m0 ∈ M 0
  2. m ∈ M 0 , m ≤ n ∈ N =⇒ n ∈ N 0
  3. n ∈ N 0 , n ≥ m ∈ M, tm,n > 0 =⇒ m ∈ M 0
Since M and N are finite sets, these subsets are well-defined. Further, let M 00 =
↑M 0 ∩ M and O be an open set containing ↑M 0 = ↑M 00 , which does not contain
any element from either M \ M 00 or N \ N 0 . We calculate:
        P       P               P       P
          n∈N 0   m∈M tm,n = Pn∈N 0 Pm∈M 0 tm,n       Rule 3
                           = Pn∈N 0 Pm∈M 00 tm,n M 0 ⊆ M 00 ⊆ M
                           = Pm∈M 00 n∈N 0 tm,n
                           < Pm∈M 00 rm               since m0 ∈ M 00
                           = (Pm∈M rm ηm )(O) since O ∩ M = M 00
                           ≤ (P n∈N rn ηn )(O)        Assumption
                           =      n∈N 0 rn            since O ∩ N = N 0
Comparing the first and the last term in    P this chain of inequalities, we observe
that there must exist some n̂ ∈ N 0 with m∈M tm,n̂ < rn̂ . Since n̂ belongs to the
inductively defined set N 0 , there is a finite chain m0 ≤ no ≥ m1 ≤ n1 ≥ . . . ≤
nl = n̂, pictorially:
                      n0         n1            n2                  nl




                m0         m1         m2                     ml

On all dotted edges, the transport number tmi+1 ,ni is strictly positive. Therefore,
the following number is also strictly positive:
                                                        X                  X
     = min {tmi+1 ,ni | i = 0, . . . , l − 1} ∪ {rn̂ −   tm,n̂ } ∪ {rm0 −   tm0 ,n }
                                                    m∈M                 n∈N


                                           6
We define a new semi-splitting by setting
                   
                    tm,n +  (m, n) = (mi , ni ), i = 0, . . . , l;
           t̃m,n =   tm,n −  (m, n) = (mi+1 , ni ), i = 0, . . . , l − 1;
                     tm,n      otherwise
                   

Pictorially:
                      n0          n1             n2                   nl

                             ǫ           ǫ                      ǫ
                +ǫ



                m0          m1          m2                     ml
                                                                          P
This adjustment does not change the value of the    P row   summations       m∈M tm,ni
              . , l − 1, and the column
for i = 0, . .P                  P      summations n∈N tmi ,n for i = 1, . . . , l. The
values for m∈M tm,nl and n∈N tm0 ,n increase by  each but this is all right
because of the second and the third term in the definition of . Now observe that
we have created a semi-splitting (t̃m,n ) whose rs-vector is strictly larger than that
of (tm,n ). This contradicts the assumed maximality of the rs-vector for (tm,n ) and
the lemma is proven.
    Later on we will be concerned with valuations on a fixed finite domain. For
this case we can formulate the Splitting Lemma even more nicely.P Recall that
every valuation on a finite domain can be written in the form x∈D rx ηx with
rx ∈ [0, 1]. The following is then obvious:

Lemma 6 (Elementary Steps) Let D be a finite domain. Consider the fol-
lowing relations between valuations on D.
      P               P
   1.   x∈D rx ηx ≤1     x∈D sx ηx if there exists x0 ∈ D with rx0 ≤ sx0 , and for all
      x ∈ D \ {x0 }, rx = sx .
      P                 P
   2.   x∈D rx ηx ≤2       x∈D sx ηx if there exist x0 < x1 , where x1 is an upper
      neighbour of x0 , such that rx1 ≤ sx1 and rx0 + rx1 = sx0 + sx1 , and for all
      x ∈ D \ {x0 , x1 }, rx = sx .
The order between valuations on D is the transitive hull of ≤1 ∪ ≤2 .

    In other words, a step of type 1 consists of increasing the mass at some point
of D, and a step of type 2 consists of shifting some mass from a point to one of
its upper neighbours. The lemma states that any two valuations on D, which are
comparable, can be connected by a finite sequence of elementary steps.
    Carefully exploiting the information contained in the Splitting Lemma, one
can also give a characterisation of the order of approximation:

                                             7
                                                P             P
Lemma 7 ([12]) For two simple valuations µ = m∈M rm ηm and ν = n∈N rn ηn
on a continuous domain the following are equivalent

    1. µ  ν.

    2. There exist non-negative real numbers (tm,n )m∈M,n∈N such that
                      X
         • ∀m ∈ M.       tm,n = rm ,
                      n∈N
                     X
         • ∀n ∈ N.          tm,n I rn ,
                     m∈M

         • ∀m ∈ M, n ∈ N. If tm,n 6= 0 then m  n.

    This is instrumental in proving the following:

Theorem 8 ([12]) The probabilistic powerdomain of a continuous domain is
again continuous. A basis is given by the set of simple valuations.


3     The probabilistic powerdomain on cartesian
      closed categories
The interpretation of functional types requires a function space construction in
the semantic universe. Since CONT is well pointed there is no choice in the
definition of a function space; it has to be the set of all continuous functions
ordered pointwise. Unfortunately, this dcpo is not continuous in general, see [1,
Chapter 4] for a full discussion of this phenomenon. The way out is to consider
continuous domains with additional properties and, indeed, there are a number
of possible definitions. Broadly, these fall into two categories, the lattice-like
domains, where one assumes the existence of certain least upper bounds, and
the compact domains, which are defined with reference to finite posets. Claire
Jones demonstrated that lattice-like structure is destroyed by the probabilistic
powerdomain construction in even the simplest cases, so we concentrate attention
on the second kind.

3.1     Trees and RB-domains
Let us first look at retracts of bifinite domains, or RB-domains. We will mostly
work with the following simple internal characterisation of these spaces, [14, The-
orem 4.1].

Definition 9 A dcpo D is called an RB-domain if there exists a directed family
(fi )i∈I of Scott-continuous functions from D to itself with the following properties.


                                           8
       W↑
  1.     i∈I fi = idD ;

  2. The image of each fi is finite.
Functions with these properties are called deflations. The full subcategory of
CONT consisting of RB-domains is denoted by RB.

Example 10 Consider the unit interval I = [0, 1] with its usual order. We can
define functions fn : I → I with the desired properties by setting
                                     max {m ∈ N | m I n · x}
                          fn (x) =                            ,
                                               n
in other words, fn (x) is the largest multiple of n1 approximating x. (Recall that
r I s if and only if r = 0 or r < s.)

   The function space of two RB-domains is again an object in RB and there
are a number of other pleasing closure properties of this category. The question
then is whether the probabilistic powerdomain construction can be restricted (or,
rather, co-restricted) to RB. This was claimed in [25, 12]. [8] offers a proof but
unfortunately it is not valid, and the question in fact remains open.
   The problem can easily be reduced to finite posets as follows.

Lemma 11 If it is true that the probabilistic powerdomain of every finite poset is
an RB-domain then RB is closed under the probabilistic powerdomain construc-
tion.
Proof. Let D be a retract of the bifinite domain E = bilim(Ei ) where all Ei are
finite posets. The probabilistic powerdomain functor is locally continuous, hence
PD is a retract of PE = bilim(PEi ). By assumption, all PEi are RB-domains. It
was shown in [14, Theorem 4.6] that RB is closed under the formation of bilimits
(non-trivial) and retracts (trivial), hence PD belongs to RB.
   In order to get the desired closure result one might first try to post-compose
valuations directly with the deflations fn : I → I from Example 10. This, how-
ever, would destroy modularity.
   Since by the previous lemma we can restrict ourselves to finite posets,
                                                                        P we can
exploit the fact that every valuation on a finite poset D is of thePform d∈D rd ηd ,
with rd ∈ I, ηd the point valuation centered at d ∈ D, and d∈D rd ≤ 1. In
a second attempt we can then apply the deflations fn to weights rather than
valuations:                             X              X
                  Gn : PD → PD, Gn (         rd ηd ) =   fn (rd )ηd .          (2)
                                            d∈D        d∈D

     This idea is the starting point for the “proof” contained in [8].
                                                                    W ↑While it is true
that each Gn is below idPD and has finite image, and also that n∈N Gn = idPD ,
it is unfortunately not the case that they are monotone:

                                             9
Example 12 Consider the two-element chain ⊥ ≤ > and let 0 <  < n1 < 2.
Then 2η⊥ < η⊥ + η> but the images are in reversed order, n1 η⊥ > 0.

    What is happening here is that the Gn deal with elementary steps of type 1
but not with those of type 2. Our positive result regarding RB concerns finite
trees only; we have not been able to extend it to more general posets.

Theorem 13 The probabilistic powerdomain of a finite tree belongs to RB.
Proof. Every open set in a finite tree is a unique disjoint union of principal
filters (i.e. sets of the form ↑x). We define a deflation on valuations by describing
its action on the values for principal filters:

                    Fn : PD → PD,      Fn (µ)(↑x) = fn (µ(↑x)) ,

where the fn are the deflations on I from
                                      Pk Example 10. For an arbitrary open set
O = ↑y1 ∪ . . . ∪ ↑yk set Fn (µ)(O) = i=1 fn (µ(↑yi )). We need to show that the
resulting function Fn is a deflation on PD. To this end, we first need to establish
that Fn (µ) is again a valuation on D. Consider first whether Fn (µ) is compatible
with the relationships between principal filters: if ↑x ⊆ ↑y then µ(↑x) ≤ µ(↑y)
and we have Fn (µ)(↑x) ≤ Fn (µ)(↑y) because the fn are monotone.
   Next let O be an arbitrary open subset contained in ↑x. Because we are
                                                     P union ↑y1 ∪ . . . ∪ ↑yk . We
working on a finite tree, O can be written as a disjoint
need Fn (µ)(O) ≤ Fn (µ)(↑x) which is equivalent to ki=1 fn (µ(↑yi )) ≤ fn (µ(↑x)).
This relation is a consequence of the super-additivity of the deflations fn :

                            fn (x) + fn (y) ≤ fn (x + y)

and the fact that µ itself is a valuation. Now we can apply 1 and recover the
point masses. This shows that Fn (µ) is indeed a valuation.
    So we see that the weight at each node x, calculated as Fn (µ)(↑x)−Fn (µ)(↑x\
{x}), is non-negative. Hence Fn (µ) is a valuation.
    Monotonicity and continuity of Fn as an operation from PD to PD follow
from the monotonicity and continuity of fn .
    Clearly, Fn has finite image because only multiples of n1 occur as values for
Fn (µ)(O).
    Applying Fn to the valuation ( n1 −)η⊥ +2η> on the two-element chain (where
     1
 < 2n ) we get n1 η⊥ . From this we see that the mass assigned to individual points
can be increased by the deflation.
    An alternative method of proof for the preceding theorem is to establish that
the probabilistic powerdomain of a finite tree is a continuous bounded-complete
domain [1, Definition 4.1.1], and to rely on the fact that bc-domains belong
to RB. We will not pursue this any further, because the situation for trees is
indeed very special in this respect. Already the simplest poset, which is not a
tree, has a probabilistic powerdomain which is not bounded-complete:

                                         10
Example 14 ([12]) Consider the poset
                                              c



                                 a                 b

and the valuations 21 ηa and 12 ηb . They have two distinct minimal upper bounds:
1
  η + 21 ηb and 12 ηc .
2 a


3.2    Reversed trees and FS-domains
A category related to RB was introduced in [15]. It is also cartesian closed and
in fact maximal with this property among the full subcategories of CONT.

Definition 15 A dcpo D is called an FS-domain if there exists a directed family
(fi )i∈I of Scott-continuous functions from D to itself with the following properties.
    1. ↑i∈I fi = idD ;
        W

  2. Every fi is finitely separated from idD in the sense that there exists a finite
     set Mi ⊆ D with the property ∀x ∈ D∃m ∈ Mi . fi (x) ≤ m ≤ x.
The full subcategory of CONT consisting of FS-domains is denoted by FS.

    It is immediate from the definition that every RB-domain belongs to FS as
well. Whether this inclusion is proper is not known.
    We will need the extra freedom that finitely separated functions over those
with finite image allow. To this end we consider the following maps on the unit
interval (rather than the deflations fn from Example 10):
                  f : I → I,    f (x) = max {0, x − },     >0.


                      1                                 y=x

                                                        y = fǫ (x)




                             ǫ                      1

                                         11
We shall need some special properties of these functions in our calculations below.

Lemma 16 The functions f are monotone, Scott-continuous, Hausdorff-contin-
uous, and convex. They satisfy the following laws:

                      a≤b       =⇒       a − f (a) ≤ b − f (b)                     (3)

           a ≤ b, δ ≥ 0    =⇒      f (b) − f (a) ≤ f (b + δ) − f (a + δ)         (4)
Each f is finitely separated from the identity on I. Their supremum equals idI .
Proof. Convexity of functions is equivalent to convexity of the hyper-graph.
This is obvious in this case, as are monotonicity and continuity. The two inequal-
ities are more interesting:
     The first law is proven by a case analysis. If b ≥ a ≥  then f (a) = a −  and
f (b) = b −  and both sides of the inequality equal . If a <  ≤ b then f (a) = 0
and f (b) = b − . We get a − f (a) = a <  = b − f (b). Finally, if a ≤ b ≤ 
then both f (a) and f (b) equal zero.
     The second law is a consequence of convexity. By the convexity property we
have
                    b−a          δ                     b−a               δ
 f (a + δ) = f ( b+δ−a · a + b+δ−a · (b + δ)) ≤     b+δ−a
                                                            · f (a) + b+δ−a · f (b + δ)
                     δ          b−a                     δ               b−a
     f (b) = f ( b+δ−a · a + b+δ−a · (b + δ)) ≤     b+δ−a
                                                            · f (a) + b+δ−a · f (b + δ))

Adding the two inequalities we get

                       f (a + δ) + f (b) ≤ f (a) + f (b + δ)

from which the desired inequality follows by re-arrangement.
   As a separating subset for f one can choose all multiples of  in I. It is clear
that in the limit we get back idI .
    No deflation on I except the constant zero function is convex because convex-
ity implies Hausdorff-continuity.
    At this point we must confess that we do not have an analogue of Lemma 11
for FS-domains. Whether the following results about finite posets will ever be
useful is therefore not at all clear. They do, however, illustrate the technical
difficulties one faces when trying to establish a general result about the structure
of the probabilistic powerdomain construction.

Theorem 17 The probabilistic powerdomain of a finite reversed tree is an FS-
domain.
Proof. Since we are working with a reversed tree, every element, except the
top element, has a unique ancestor. Denote the ancestor of x by px. We will need
this (partial) function only to denote open sets of the form ↑px. Setting ↑px = ∅
for x = >, the top element, allows us to use a more uniform formalism below.

                                          12
In particular, the translation from values forP
                                              principal filters to point evaluations
takes the following form. Assume that µ = x∈D rx ηx and O ∈ σ(D). Then
                              X        X                   
                     µ(O) =       rx =      µ(↑x) − µ(↑px) .                     (5)
                               x∈O         x∈O

Using the functions f : I → I from above we define a mapping F on PD as
follows. For principal filters we set

                          F (µ)(↑x) = f (µ(↑x)),      x∈D.                    (6)

For general open sets O we use the translation from measures for filters to weights
on points (Equation 1):
                                X                             
                 F (µ)(O) =          F (µ)(↑x) − F (µ)(↑px)
                                     x∈O
                                 X                        
                               =   f (µ(↑x)) − f (µ(↑px)) .                   (7)
                                     x∈O

The resulting function F (µ) is again a valuation, because f is monotone and
so with µ(↑x) ≥ µ(↑px) = µ(↑x \ {x}) we also have F (µ)(↑x) = f (µ(↑x)) ≥
f (µ(↑px)) = F (µ)(↑px), that is, the resulting weights are all non-negative.
    The crucial part of the proof is in showing that the F are monotone. For
this we need to employ Lemma 6. Assume, therefore, that µ is related to µ0 by
an elementary step of type 1, that is, the point mass at some x0 ∈ D is smaller
for µ than it is for µ0 but all other weights are the same. We need to show that
F (µ)(O) ≤ F (µ0 )(O) for all open set O. We will use the definition of F (µ)(O)
as given in equation 7. To this end we distinguish three kinds of points in D:
    Class I consists of those x ∈ D for which x 6≤ x0 . Here we have no change in
the measure of principal filters:

                f (µ(↑x)) − f (µ(↑px)) = f (µ0 (↑x)) − f (µ0 (↑px))

    Class II consists of just x0 . Here we have µ(↑x0 ) ≤ µ0 (↑x0 ) and µ(↑px0 ) =
 0
µ (↑px0 ). Hence

              f (µ(↑x0 )) − f (µ(↑px0 )) ≤ f (µ0 (↑x0 )) − f (µ0 (↑px0 ))

   Class III contains all elements strictly below x0 . This is the trickiest part
because both ↑x and ↑px are affected by the change at x0 . It is here that we
make use of the convexity of f through rule 4, instantiated as

       a := µ(↑px) b := µ(↑x) δ := µ0 (↑x) − µ(↑x) = µ0 (↑px) − µ(↑px)


                                            13
We get
                 f (µ(↑x)) − f (µ(↑px)) ≤ f (µ0 (↑x)) − f (µ0 (↑px))
which is the inequality we need. Summing up gives monotonicity for F because
every x ∈ O belongs to precisely one of the three classes.
    Assume now that µ and µ0 are related by an elementary step of type 2, that
is, there exists x0 ∈ D such that some mass has been shifted from x0 to px0 in
the passage from µ to µ0 . In order to evaluate equation 7 we again distinguish a
number of cases.

                            I   :=   {x ∈ D | x 6≤ px0 }
                           II   :=   {x ∈ D | x 6≤ x0 , x < px0 }
                          III   :=   {x0 , px0 }
                          IV    :=   {x ∈ D | x < x0 }


There is no change in passing from µ to µ0 for elements of class I and IV. The effect
for elements of class II is the same as that for those of class III in the previous
paragraph. The two elements in class III need to be considered together.
  f (µ(↑x0 )) − f (µ(↑px0 )) + f (µ(↑px0 )) − f (µ(↑ppx0 )) =
                     = f (µ(↑x0 )) − f (µ(↑ppx0 ))
                     = f (µ0 (↑x0 )) − f (µ0 (↑ppx0 ))
                     = f (µ0 (↑x0 )) − f (µ0 (↑px0 )) + f (µ0 (↑px0 )) − f (µ0 (↑ppx0 ))

Summing up over all x gives the desired inequality.
   Scott-continuity of the F follows from the Scott-continuity of the f .
   We next show that F (µ) ≤ µ holds. To this end we show that the weight at
each point of D is decreased. We use equation 3 from Lemma 16, instantiated
with b = µ(↑x) and a = µ(↑px):

                      f (µ(↑x)) − f (µ(↑px)) ≤ µ(↑x) − µ(↑px)

    We also need to check that F is finitely separated from the identity on PD.
For this we use Graham’s non-monotone (!) functions Gn (Equation 2) with n ∈ N
                      
chosen so that n1 < |D| holds. We prove that for every µ ∈ PD, F (µ) ≤ G (µ) ≤ µ
holds. Since Gn produces only finitely many different valuations, this will show
finite separation for F .
    For F (µ) ≤ G (µ) let O be an open subset of D. We distinguish two cases:
                                  P ↑X ⊆ O with µ(↑x) ≥  or not. In the first
either there exists a principal filter
case, F (µ)(O) = f (µ(↑x)) + y∈O,y6≥x f (µ(↑x)) − f (µ(↑px)) ≤ µ(↑x) −  +
P
   y∈O,y6≥x µ(↑x) − µ(↑px) where we have used the definition of f and the fact
that F reduces the weight at every point. Since Gn can reduce the weight at
each point by at most n1 < |D|
                                , we have F (µ) ≤ G (µ).

                                             14
   In the second case, F (µ)(O) = 0 and the desired relationship also holds.
   The inequality GnW≤ idPD is trivial.
   Finally, we want ↑>0 F = idPD . This is obvious from the way the F are
constructed.
    In the proof we have pointed out why it is necessary to have convex approx-
imating functions f on I. There are no convex deflations on I except for the
constant zero map and, indeed, we do not know whether the probabilistic pow-
erdomain of a finite reversed tree belongs to RB or not. These spaces, therefore,
provide a whole family of domains who may serve as examples that FS is strictly
larger than RB. The only other example is due to Jimmie Lawson; it is described
in [1, p. 60].


4    A positive result for compact domains
If we relax the requirement for function spaces in our universe of semantic do-
mains then we get new possibilities. Foremost, there is Jones’ result that the
probabilistic powerdomain construction maps continuous domains to continuous
domains. Topologically, continuous domains are still quite general spaces and it
makes sense to impose further conditions. One of the best known in this con-
text is coherence, introduced in [11]. See [1, Section 7.2.4] for an introduction
and [23, 18, 19] for some of the many pleasing properties of coherent domains.
Recently, it was also shown that these spaces arise quite naturally in a logical
approach to denotational semantics, [16, 17].
    In combination with a continuous dcpo structure, coherence can be charac-
terized by Lawson-compactness. We will work with the following criterion for
Lawson-compactness whose prove is similar to that of Lemma 4.18 in [14]:

Lemma 18 A continuous domain D with bottom element is Lawson-compact, if
and only if, for every situation x  x0 , y  y 0 there exist finitely many points
a1 , . . . , an in ub{x, y} such that ub{x0 , y 0 } ⊆ ↑{a1 , . . . , an }.

Theorem 19 Let D be a Lawson-compact, continuous domain with bottom ele-
ment. Then the probabilistic powerdomain is also Lawson-compact.
Proof. We use the characterisation given in Lemma 18 in a slightly sharpened
form by assuming that the two strongly related points are actually taken from a
basis. So let µ  µ0 and ν  ν 0 be simple valuations with support M, M 0 , N ,
and N 0 , respectively. We look for finitely many (simple) valuations χ above µ
and ν, such that every valuation κ above µ0 and ν 0 is above some χ. We may,
without loss of generality, assume that κ, too, is simple. In the calculations to
follow it may be helpful to refer to the following picture:



                                       15
                                                    k


                                  tm′ ,k

                      m′                                                       n′
                                     tm,k               tx,k


                   tm,m′                                x = s(k)

                                            tm,x

                        m                                                      n

    All χ will have the same support X, which we now define. For each pair of
subsets A0 ⊆ M 0 , B 0 ⊆ N 0 let XA0 ,B 0 be a finite set of upper bounds for ↓A0 ∩ M ,
↓B 0 ∩ N which covers ub(A0 ∪ B 0 ). The existence of these sets is guaranteed by
the Lawson-compactness of D (Lemma 18). Let X be the union of all XA0 ,B 0 .
    In a first step we will, for a given simple valuation κ above µ0 and ν 0 , define
a simple valuation χ which is below κ, above µ and ν, and which has its support
in X.
    Let such a κ be given. We denote its support by K. The transport numbers,
whose existence is guaranteed by the Splitting Lemma, are denoted by tm0 ,k etc.
From the construction of X it then follows that there exists a (not necessarily
injective) mapping s from K to X with the properties

   1. s(k) ≤ k,

   2. m  m0 ≤ k =⇒ m ≤ s(k),

   3. n  n0 ≤ k =⇒ n ≤ s(k).

Our definition of χ and the corresponding transport numbers are derived from
particular transport numbers tm,k and tn,k . We calculate these from the transport
numbers corresponding to µ  µ0 ≤ κ as follows:
                         X tm0 ,k                              X tn0 ,k
              tm,k :=                   tm,m0   and tn,k :=                     tn,n0 .
                        m0 ∈M 0
                                  rm0                          n0 ∈N 0
                                                                         rn0




                                                   16
These are valid transport numbers for µ ≤ κ and ν ≤ κ, respectively, since
                        X                    X X tm0 ,k
                              tm,k =                                  tm,m0
                        k∈K                  k∈K m0 ∈M 0
                                                                rm0
                                              X X tm0 ,k
                                       =                   tm,m0
                                                      rm0
                                             m0 ∈M 0 k∈K
                                          X tm,m0 X
                                       =                    tm0 ,k
                                          0
                                         m ∈M  0
                                                  rm0
                                                       k∈K
                                          X tm,m0
                                       =               rm0
                                         m0 ∈M 0
                                                  rm0
                                          X
                                       =         tm,m0 = rm
                                             m0 ∈M 0

and
                        X                X X tm0 ,k
                              tm,k =                         tm,m0
                       m∈M                      0
                                         m∈M m ∈M     0
                                                         rm0
                                          X X tm0 ,k
                                       =                     tm,m0
                                          0   0
                                         m ∈M m∈M
                                                         rm0
                                          X tm0 ,k
                                       ≤                rm0 ≤ rk
                                          0
                                         m ∈M 0
                                                 r m0


Now we set                    X                                        X
                   tm,x :=            tm,k    and tn,x :=                      tn,k .
                              k∈K                                      k∈K
                             s(k)=x                                   s(k)=x

This definition is necessary because s might not be injective. But s is still a
function, so we retain the properties
                             X                  X
                       rm =     tm,x and rn =      tn,x .
                              x∈X                                x∈X

Next we set                                  X                              
                                                                X
                        ts(k),k := max                 tm,k ,         tn,k
                                              m∈M               n∈N

and for all other x ∈ X we let tx,k := 0. Finally, we can define the weights for χ:
                                        X
                                  rx :=     tx,k .
                                               k∈K

Let us now check that χ is indeed above µ and ν and below κ. For this we employ
the Splitting Lemma in the reverse direction. We begin with µ ≤ χ: We have

                                               17
                             P
already noted that rm =       x∈X tm,x . For the inequality we calculate
                             X                     X X
                                    tm,x =                            tm,k
                             m∈M                   m∈M        k∈K
                                                             s(k)=x
                                                     X X
                                              =                       tm,k
                                                       k∈K   m∈M
                                                   s(k)=x
                                                     X
                                              ≤              tx,k = rx
                                                       k∈K
                                                   s(k)=x

The third condition also holds because if tm,x is non-vanishing, then by definition
at least one tm,k with x = s(k) is non-zero. Since we defined tm,k as the sum
P         tm0 ,k                        tm0 ,k
  m0 ∈M 0 rm0 tm,m0 , at least one term rm0 tm,m0 is different from zero. This implies
that m  m0 ≤ k holds for this point m0 ∈ M 0 and then (2) above yields m ≤ x.
    Let us now go through the same three steps to show χ ≤ κ. The first condition
holds by definition of the weights of χ. For the second we calculate
                         X
                             tx,k = ts(k),k
                       x∈X
                                        X                      P
                                   =          tn,k       (or        m∈M tm,k )
                                        n∈N
                                   ≤ rk
The third condition was explicitly enforced.
    So far, so good. But we get too many valuations χ this way, depending on
how the weight is distributed in the κ’s. We will now show that it is in fact
possible to restrict the weights for the valuations χ.
                                0              0
                                                              P
     P the relations µ  µ and ν  ν we know that
    From                                                         m∈M tm,m0 < rm0
and n∈N tn,n0 < rn0 , respectively. As there are just |M 0 | + |N 0 |-many of these
differences we may take their minimum ε1 and set
                                           ε1
                             ε :=                      .
                                   max{|M |, |N |} + 1
Consider new valuations µ̄, ν̄ with weights
                         r̄m := rm + ε and r̄n := rn + ε .
We define transport numbers from µ0 to µ̄ and from ν 0 to ν̄ by setting
                                  tm,m0                                 tn,n0
                      t̄m,m0 :=         r̄m       and t̄n,n0 :=               r̄n .
                                   rm                                    rn
Then µ̄ is still way-below µ0 (and also ν̄  ν 0 ):
                      X                X tm,m0         rm
                             t̄m,m0 =            r̄m =    r̄m = r̄m
                     m0 ∈M 0          m0 ∈M 0
                                              rm       rm

                                                  18
and
                      X                X tm,m0
                            t̄m,m0 =               r̄m
                      m∈M              m∈M
                                              rm
                                       X tm,m0
                                  =                (rm + ε)
                                       m∈M
                                              rm
                                       X                 X tm,m0
                                  =          tm,m0 + ε
                                       m∈M               m∈M
                                                               rm
                                       X
                                  ≤          tm,m0 + ε|M |
                                       m∈M
                                       X
                                  <          tm,m0 + ε1 ≤ rm0
                                       m∈M

For an upper bound κ of µ0 and ν 0 we perform the construction as before, but in
                                                                          ε
the end we let the weight at each x ∈ X be r̃x := brx cε̃ , where ε̃ := |X|  and brcε̃
is the largest multiple of ε̃ below or equal to r. Because of this alteration, the
valuation χ̃ may no longer be above µ̄ or ν̄, but it will still be above µ and ν. For
this we argue from the definition. Let O be a Scott-open set in D which contains
at least one element of M (otherwise µ(O) = 0). Then

                      µ(O) ≤ µ̄(O) − ε ≤ χ(O) − ε ≤ χ̃(O) .

There are only finitely many χ̃ if we restrict the maximal weight at each x ∈ X
to be less than or equal to max{µ(D), ν(D)} + ε1 . This completes the proof.
    As a concluding remark we observe that this proof is valid independent of
whether the total mass of valuations is restricted to be 1, to be less than or equal
to 1, or whether it is allowed to be any number from the positive extended reals.


5     Open problems
It is annoying and almost embarrassing that we still don’t know whether function
spaces and the probabilistic powerdomain can be reconciled in a category of
continuous domains. The question has the irritating feature that it is easier to
come up with a “natural proof” than it is to find the right counterexample. We
have gone through this iteration a number of times ourselves and our insight into
the problem has not improved much. Theorems 13 and 17 demonstrate that even
for well-structured posets the formal argument is quite involved.
     If we were to suggest further work on the problem then we would probably
recommend to start with parallel-serial posets. This, however, cannot be the
whole story because we have a proof (not included in this paper) that every
poset of height 2 leads to a probabilistic powerdomain which is FS, and not every
such poset is parallel-serial.

                                         19
    More interesting than a further partial result for finite posets would be an
analogue of Lemma 11 for FS-domains, that is, to show that if the probabilistic
powerdomain of every finite poset is FS then every FS-domain has an FS prob-
abilistic powerdomain. Such a proof would almost certainly shed light on other
unresolved issues regarding the category FS.
    As indicated at the end of Section 3, the results in this paper provide new
examples of domains which are demonstrably FS but which are not known to be
in RB. It would be very nice if we could make further progress on the question
whether these two categories are different or not.
    With respect to the last section it would be quite interesting to see whether a
closure result holds for all coherent spaces, not just the coherent domains. A proof
would have to work quite differently (for example, the topology on PX would not
be the Scott-topology in general) and would most likely be more structural than
the one offered here.


Acknowledgements
A number of people have been subjected to our (mostly flawed) attempts to prove
a general closure theorem for the probabilistic powerdomain construction, and we
gratefully acknowledge the patience and encouragement of the research teams in
Darmstadt and Birmingham.
    We would also like to thank two anonymous referees for their comments and
Mathias Kegelmann for very careful reading and many suggestions for improve-
ment.
    The result in Section 4 was obtained while the first author visited the Isaac
Newton Institute in Cambridge.


References
 [1] S. Abramsky and A. Jung. Domain theory. In S. Abramsky, D. M. Gabbay,
     and T. S. E. Maibaum, editors, Semantic Structures, volume 3 of Handbook
     of Logic in Computer Science, pages 1–168. Clarendon Press, 1994.
 [2] A. Edalat. Dynamical systems, measures and fractals via domain theory:
     extended abstract. In G. Burn, S. Gay, and M. Ryan, editors, Theory and
     Formal Methods 1993, Workshops in Computing, pages 82–99. Springer Ver-
     lag, 1993.
 [3] A. Edalat. Domain theory and integration. Theoretical Computer Science,
     151:163–193, 1995.
 [4] A. Edalat. Dynamical systems, measures and fractals via domain theory.
     Information and Computation, 120(1):32–48, 1995.

                                        20
 [5] M. P. Fiore. Axiomatic Domain Theory in Categories of Partial Maps. PhD
     thesis, University of Edinburgh, 1994. To be published by Cambridge Uni-
     versity Press in the Distinguished Dissertations Series.

 [6] M. P. Fiore, A. Jung, E. Moggi, P. O’Hearn, J. Riecke, G. Rosolini, and
     I. Stark. Domains and denotational semantics: History, accomplishments
     and open problems. Technical Report CSR-96-2, School of Computer Sci-
     ence, The University of Birmingham, 1996. 30pp., available from http:-
     //www.cs.bham.ac.uk.

 [7] G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S.
     Scott. A Compendium of Continuous Lattices. Springer Verlag, 1980.

 [8] S. Graham. Closure properties of a probabilistic powerdomain construction.
     In M. Main, A. Melton, M. Mislove, and D. Schmidt, editors, Mathematical
     Foundations of Programming Language Semantics, volume 298 of Lecture
     Notes in Computer Science, pages 213–233. Springer Verlag, 1988.

 [9] R. Heckmann. Probabilistic power domains, information systems, and lo-
     cales. In S. Brookes, M. Main, A. Melton, M. Mislove, and D. Schmidt,
     editors, Mathematical Foundations of Programming Semantics VIII, volume
     802 of Lecture Notes in Computer Science, pages 410–437. Springer Verlag,
     1994.

[10] R. Heckmann. Spaces of valuations. In S. Andima, R. C. Flagg, G. Itzkowitz,
     P. Misra, Y. Kong, and R. Kopperman, editors, Papers on General Topology
     and Applications: Eleventh Summer Conference at the University of South-
     ern Maine, volume 806 of Annals of the New York Academy of Sciences,
     pages 174–200, 1996.

[11] K. H. Hofmann and M. Mislove. Local compactness and continuous lattices.
     In B. Banaschewski and R.-E. Hoffmann, editors, Continuous Lattices, Pro-
     ceedings Bremen 1979, volume 871 of Lecture Notes in Mathematics, pages
     209–248. Springer Verlag, 1981.

[12] C. Jones. Probabilistic Non-Determinism. PhD thesis, University of Edin-
     burgh, Edinburgh, 1990. Also published as Technical Report No. CST-63-90.

[13] C. Jones and G. Plotkin. A probabilistic powerdomain of evaluations. In
     Proceedings of the 4th Annual Symposium on Logic in Computer Science,
     pages 186–195. IEEE Computer Society Press, 1989.

[14] A. Jung. Cartesian Closed Categories of Domains, volume 66 of CWI Tracts.
     Centrum voor Wiskunde en Informatica, Amsterdam, 1989. 107 pp.



                                      21
[15] A. Jung. The classification of continuous domains. In Proceedings, Fifth
     Annual IEEE Symposium on Logic in Computer Science, pages 35–40. IEEE
     Computer Society Press, 1990.

[16] A. Jung, M. Kegelmann, and M. A. Moshier. Multi lingual sequent calculus
     and coherent spaces. In S. Brookes and M. Mislove, editors, 13th Conference
     on Mathematical Foundations of Programming Semantics, volume 6 of Elec-
     tronic Notes in Theoretical Computer Science. Elsevier Science Publishers
     B.V., 1997. 18 pages.

[17] A. Jung, M. Kegelmann, and M. A. Moshier. Multi lingual sequent calcu-
     lus and coherent spaces. Technical Report CSR-97-9, School of Computer
     Science, The University of Birmingham, 1997. 41 pages, (submitted for
     publication).

[18] A. Jung and Ph. Sünderhauf. On the duality of compact vs. open. In
     S. Andima, R. C. Flagg, G. Itzkowitz, P. Misra, Y. Kong, and R. Kopperman,
     editors, Papers on General Topology and Applications: Eleventh Summer
     Conference at the University of Southern Maine, volume 806 of Annals of
     the New York Academy of Sciences, pages 214–230, 1996.

[19] A. Jung and Ph. Sünderhauf. Uniform approximation of topological spaces.
     Topology and its Applications, 83(1):23–38, 1998.

[20] A. Jung and R. Tix. The troublesome probabilistic powerdomain. In
     A. Edalat, A. Jung, K. Keimel, and M. Kwiatkowska, editors, Proceedings
     of the Third Workshop on Computation and Approximation, volume 13 of
     Electronic Notes in Theoretical Computer Science. Elsevier Science Publish-
     ers B.V., 1998. 23 pages.

[21] O. Kirch. Bereiche und Bewertungen. Master’s thesis, Technische Hochschule
     Darmstadt, June 1993. 77pp.

[22] J. D. Lawson. Valuations on continuous lattices. In Rudolf-Eberhard Hoff-
     mann, editor, Continuous Lattices and Related Topics, volume 27 of Mathe-
     matik Arbeitspapiere, pages 204–225. Universität Bremen, 1982.

[23] J. D. Lawson. The versatile continuous order. In M. Main, A. Melton,
     M. Mislove, and D. Schmidt, editors, Mathematical Foundations of Pro-
     gramming Language Semantics, volume 298 of Lecture Notes in Computer
     Science, pages 134–160. Springer Verlag, 1988.

[24] G. D. Plotkin. A powerdomain construction. SIAM Journal on Computing,
     5:452–487, 1976.



                                      22
[25] G. D. Plotkin. Probabilistic powerdomains. In Proceedings CAAP, pages
     271–287, 1982.

[26] N. Saheb-Djahromi. CPO’s of measures for nondeterminism. Theoretical
     Computer Science, 12:19–37, 1980.

[27] D. S. Scott. Continuous lattices. In E. Lawvere, editor, Toposes, Algebraic
     Geometry and Logic, volume 274 of Lecture Notes in Mathematics, pages
     97–136. Springer Verlag, 1972.

[28] R. Tix. Stetige Bewertungen auf topologischen Räumen. Master’s thesis,
     Technische Hochschule Darmstadt, June 1995. 51pp.

   Achim Jung                           Regina Tix
   School of Computer Science           Fachbereich Mathematik
   The University of Birmingham         Technische Universität Darmstadt
   Edgbaston                            D–64289 Darmstadt
   Birmingham, B15 2TT                  Germany
   England                              tix@mathematik.tu-darmstadt.de
   A.Jung@cs.bham.ac.uk




                                      23

