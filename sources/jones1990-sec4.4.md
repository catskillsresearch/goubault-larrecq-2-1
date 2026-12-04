# Jones 1990 — §4.4 Technical Lemmas (extract)

Source: `sources/jones1990.pdf` (Claire Jones, *Probabilistic Non-Determinism*, ECS-LFCS-90-105).

Extracted with `pdftotext -layout`. DVI→PDF glyph loss is severe (`μ`→``, `≪`→``, `η`→``, etc.).
**Prefer a fancier math-aware re-extract** for formalization.

Relevant for: Splitting Lemma 4.10, Lemma 4.8 (upper-set weight test), Lemma 4.11 (`(1-ε)δ_a ≪ δ_b`),
and the “simple ≪ directed approximation” used in Cor. 5.4.

4.4 Technical Lemmas
This section contains some lemmas which give the conditions under which one
evaluation is below another. The general idea is that for nite linear combinations
of point evaluations, the de nition of v which involves checking the value of the
evaluations on every open set, should be simpli able to something involving only
a nite number of checks.
    The rst lemmas are simply derived from considering minimal and maximal
open sets containing or not containing a particular set of points. For any ipo the
maximal open set not containing x is Ox = fy j y 6v xg. There is no minimal open
set containing a point x, as the set Ax = fy j x v yg, which is the intersection of
all open sets containing x is not generally open. However we can get around this
by considering inf f(O) j O open, Ax  Og.
    We have seen (Section 4.1) that a v b i a v b and clearly r v s i r  s.
We give a lemma which shows that in the case of linear combinations of point
evaluations, these are essentially the only ways in which we can have  v  . More
precisely we show that given two nite linear combinations of point evaluations, if
one is below the other then we can express them as more complicated combinations
(i.e. by splitting up say ra into (r q)a + qa) such that every term in the smaller
evaluation has a corresponding term in the larger and these pairs are of the form
ra and sb where r  s and a v b.
   Finally we give some conditions for    . For these lemmas we need to
assume the ipo is continuous.

Lemma 4.6 For any evaluation of the form Pb2B rbb where B is nite,
                                         X
                                    v         rb  b
                                         b2B

                                         79


---

i 8K  B such that K is upward closed in B (i.e. if c 2 K and c v b and b 2 B
then b 2 K )
                              \           X
                          (       Ob)  rb:
                                      b2(B nK )                b2K

Proof Note that Tb2(BnK) Ob is the maximal open set containing all x 2 K , but
no x 2 (B n K ). Then it is clear that
                               X                \                    X
                                     rbb (              Ob ) =          rb
                              b2B           b2(B nK )             b2K
hence the rst equation implies the second. To see the converse, let O be any open
set and de ne K = fb j b 2 O \ B g, hence K is clearly upward closed in B . Now
trivially O  Tb2(BnK) Ob , hence
                                      \           X
                           (O )  (      Ob )  rb
                                               b2(B nK )              b2K
and the lemma is proven.


Corollary 4.7 For two linear combinations of point evaluations
                                      X                  X
                                              rb  b v         scc
                                      b2B                c2C
i 8K  C with K upward closed,
                                        X                  X
                                                   rb           sc:
                                      8c2(BnK )
                                         b6vc
                                                           c2K

Proof This is proved from Lemma 4.6 by showing that
                             X                 \                      X
                         (         rbb)(            Oc ) =                   rb
                             b2B         b2(B nK )               8c2(BnK )
                                                                    b6vc
but this is easy since b 2 Tb2(BnK) Oc i 8c 2 (B n K ), b 2 Oc, i.e. b 6v c.

   For the next lemmas we shall be using sets of the form Sni=1 Axi , where Ax =
fy j x v yg as before. Clearly Ax is upper closed for any x and so is a union of
such sets.
                                                   80


---

   Note that we can extend any continuous evaluation  to upper closed sets by
de ning for A upper closed
                        (A) = inf f(O) j A  O; O openg
this is an extension since if A is open then clearly (A) is the inf of the set above.
Also the extension is monotonic since if A  B then (A) is the inf over a set of
values containing those for (B ).
    We also note that for any upper closed set A,
                               \
                           A = fO j A  O; O openg
that A  TAO O is obvious. For the converse, suppose that x is not in A, then
since A is upper closed, x# \ A = ; so A  Ox, hence since x 62 Ox, x 62 TAO O,
so T O = A.
    AO

    Finally we note that if  happens to be a linear combination of point evalu-
ations, say  = Pb2B rbb (B a nite set as usual), then (A) = Pb2A\B rb, since
 rstly, if A  O, then (O)  Pb2A\B rb , and secondly the set Tb2BnA Ob is open
and A v Tb2BnA Ob, and so (O)  (Tb2BnA Ob ) = Pb2A\B rb.
    In the next lemma (Lemma 4.8) we are really checking the value of  on
in nitely many open sets by conditions on (A). If the underlying space is !-
continuous, then A is a countable intersection of open sets (see Sections 2.1.3 and
3.2) so we are only checking the value on countably many sets and if  happens
to be a measure, the value of (A) is also the measure of A.
Lemma 4.8
                                       X
                                             rbb v 
                                       b2B
i 8K  B with K upward closed in B ,
                                 X                 [
                                       rb   (          Ab ) :
                                 b2K               b2K

                                              81


---

Proof Note that Sb2K Ab is contained in any open set that contains K , and since
K is upward closed in B , it does not contain any x 2 (B n K ).
    To prove the if case, recall from above that if  v  then (Tni=1 Axi ) 
 (Tni=1 Axi ). So Pb2B rbb v  implies that Pb2K rb  (Sb2K Ab).
   Now we assume the second equation holds for any K satisfying the conditions
above. Let O be any open set and set K = fb j b 2 B \ Og, clearly K is
upward closed in B . Then O  Sb2K Ab so (O)  (Sb2K Ab). But clearly
(Pb2B rbb)(O) = Pb2K rb hence from the second equation (Pb2B rbb)(O)  (O).


Corollary 4.9
                                X                 X
                                      rb  b v          scc
                                b2B               c2C
i 8K  B with K upward closed in B ,
                                X                 X
                                      rb                 sc:
                               b2K             c2C s.t.
                                               9b2K;bvc

Proof This corollary is trivial from lemma 4.8 and the fact that c 2 Sb2K Ab
implies 9b such that c 2 Ab i.e. b v c.

   We will next prove a theorem which says that when one linear combination of
point evaluations is below another, say
                               X          X
                                   rb b v scc ;
                               b2 B               c2C
then we can split up each rbb into several parts, each of the form
                                     X
                                        tb;cb ;
                                      c;bvc
(i.e. ranging over all c s.t. b v c) and then re-assemble the whole sum into parts
of form
                                       X
                                           tb;cb
                                       b;bvc

                                             82


---

so each part is less than scc. This lemma could use either Corollary 4.7 or
Corollary 4.9, but the latter is a more natural choice.

Theorem 4.10 (Splitting Lemma) For two linear combinations of point eval-
uations if
                                X                 X
                                      rb  b v          scc
                                b2B               c2C
then 9tb;c such that
                                      X
                                            tb;c = rb
                                      c2C
                                      X
                                            tb;c  sc
                                      b2B
and tb;c 6= 0 implies b v c.

Proof The proof uses a directed version of the Max- ow, Min-cut theorem, as in
[7] (also [12]). This theorem states that the maximal ow through a directed graph
where edges each have a capacity (a real number) and there are two distinguished
nodes (the source and the sink) is equal to the value of the minimal cut. Here a
cut is simply a set of nodes including the source but not the sink. The value of a
cut is the sum of the capacities of all the edges going from a node in the cut to
one outside it. A ow is de ned in the obvious way, being a set of directed ows
along each edge such that the ow into any node is equal to the ow out except at
the source or sink and its value is the ow out from the source (or into the sink).
    We construct a graph with a line of nodes for each b 2 B connected by an
edge of capacity rb to the source, a similar set for c 2 C connected to the sink and
the nodes b and c connected by a line with \large" capacity (say 1) if b v c. It
is clear that a ow through the network represents a way of splitting the rbs, the
  ow along a node connecting b to c gives the value of tb;c. If there exists a ow
which has value rb along each edge connecting source to b, for all b, then this ow
will give values of tb;c which satisfy the conditions of the theorem and this ow
will clearly have maximal value.
                                             83


---

    So it remains to show that the value of any cut is greater than the value of
such a ow (i.e. P rb). Let T be any cut. If T is such that for some b and
c, b v c and b is in the cut and c is not in the cut, then the value of T will
include the capacity of the edge joining b and c and will therefore be large. So
suppose T is a cut which does not have any such pairs b and c. Let K be the
set of b 2 T . Now the value of the cut T is Pc2T sc + Pb62T rb. Consider the set
K 0 = fc j c 2 C; 9b 2 K " s.t. b v cg. If c is in K 0, then there exists some b
in K " with b v c, where K " is the upward closure on K in B , hence if c is in
K 0 there is some b in K with b v c, Then by the condition that T does not cut
any lines of capacity 1, c is in T , i.e. K 0  T . But then by Corollary 4.9 above
P 0 s  P r , hence we have P s  P 0 s  P r  P r .
  c2 K c       b2K" b                      c2T c      c2K c      b2K" b       b2T b
                                              P
So the value of the cut T is greater than b2B rb, i.e. there is a ow with value
P r.
  b2 B b


   This application of the Max- ow, Min-cut theorem was inspired by a similar
application of the theorem in [7] to prove Hall's Theorem.
   We now look at the well-below operation. We shall rst note that the basic
result that if a  b then (1 )a  b is the best that can be obtained. If we
omit the 1  multiplier we get a counterexample by considering the directed set
(1 ):b over 1 >  > 0 which has lub b , then clearly a cannot be below any of
these terms since a(P ) = 1.

Lemma 4.11 In a continuous space and for any 1 >  > 0
                                 (1 ):a  b
i ab

Proof We rst note that (1 )a v b implies a v b for any 1 >  > 0, since
we must have a(Ob ) = 0, i.e. a v b. We assume (1 )a  b and we want
to show a  b. Now consider any directed set X with b v F X . We know that
                                        84


---

b v F X = Fd2X d. Hence since (1 )a  b then there is some d in X such
that (1 )a v d hence a v d, so we have shown that a  b.
   To prove the converse, let X be any directed set of evaluations with  v F X .
                                                                         b
Now assuming a  b, we use the density result (Section 2.1.3) to nd x satisfying
a  x  b. Now consider Vx , b(Vx) = 1 thus there exists some  in X such
that  (Vx ) > (1 ) (since b(O)  sup2X  (O) for any open set O). But
by Corollary 4.9, (1 )a v  if  (Aa)  (1 ) where  (Aa) is given by
 (Aa) = inf f (O) j Ax  O; O openg but clearly Vx  Aa since a  x. Hence if
O contains Ax, it contains Vx, so clearly  (O)  (Vx ), hence  (Aa)  (1 ), so
a v  , hence nally a  b.

    There is an obvious generalisation to this,   b, i 9 > 0 and a  b with
 v (1 )a. One implication is obvious from the theorem, for the other we
note that if X is the directed set of points way-below b, then the set given by
f(1 ):d j  > 0; d 2 X g is also directed and has least upper bound b, then the
fact that   b gives a d and  with the desired properties.
   The next result gives an obvious condition for when one linear combination of
point evaluations is below another.

Lemma 4.12 For a continuous P and  > 0, if b0  b for all b 2 B then
                            X                   X
                                 (1 )rbb0          rbb :
                           b2B                  b2B

Proof We consider any directed set of evaluations X with
                                   X           G
                                         rbb v X
                                   b2B
and we want to prove that for some  in X ,
                               X
                                 (1 )rbb0 v 
                                 b2 B

                                           85


---

and to do this, by Lemma 4.8, we simply need to prove that for any K  B
upward closed in B
                               X          [
                        (1 ) rb   ( Ab0 )
                                          b2K               b2K
but we can show this exactly as before by nding b00 such that b0  b00  b and
 nding K such that
                              [               X
                         K ( Vb00 ) > (1 ): rb
                                  b2K                          b2K
then a joint upper bound  of K over the nitely many K 's that are upward
closed subsets of B will satisfy Pb2B (1 )rbb v  as required.

    With Lemma 4.12 and the Splitting Lemma, we can prove a directed version
of the Splitting Lemma.

Lemma 4.13 For two linear combinations of point evaluations if
                                   X                  X
                                          rb  b           scc
                                   b2 B               c2C
then 9tb;c such that
                                          X
                                                tb;c = rb
                                          c2C
                                          X
                                              tb;c < sc 1
                                        b2B
and tb;c 6= 0 implies b  c.

Proof We consider the directed set Pc2C (sc )c0 for any c0  c and  s.t.
minc2C (sc) >  > 0. It clearly has lub Pc2C scc , so we can nd c0 and  > 0 such
that
                              X          X
                                  rb b v (sc )c0
                                 b2B            c2C



   1
       We assume sc > 0 for all c 2 C

                                                 86


---

we than apply the Splitting Lemma (Lemma 4.10) to obtain tb;c such that
                                X
                                    tb;c = rb
                                      c2C
and
                                   X
                                         tb;c  (sc )
                                   b2C
and such that tb;c 6= 0 implies that b v c0. Then this tb;c will do since c0  c so
b v c0 implies b  c and
                                    X
                                       tb;c < sc
                                      b2C
as required.

   We will later use these results to help show that the set of evaluations on an
continuous ipo is a continuous ipo itself.


4.5 The Action of the Powerdomain Functor
Let X = 1 (the one point ipo). Note that the topology is simply O(X ) = fX; ;g.
It is clear that any evaluation is de ned by its value on X , i.e. any evaluation is
a:1 for some a 2 [0; 1]. It is also easy to see that a:1 v b:1 i a  b. So we
see that V (1 ) = [0; 1] with the upper-set topology, i.e. open sets are of the form
(a; 1].
    We can use the Splitting Lemma to characterise the powerdomain on a nite
ipo P . Suppose that P has n elements which we order say as p1; : : : ; pn ; then
V (P ) is the set of n-tuples of positive real numbers with sum less than 1, i.e.
(r1; : : :; rn) such that Pni=1 rn  1 and ri  0 for all 1  i  n, with the partial
order (r1; : : :; rn) v (s1; : : :; sn ) i there exists ti;j such that Pnj=1 ti;j = ri and
Pn t  s and t 6= 0 implies p v p . To see that this is indeed V (P ) we
  i=1 i;j        j      i;j                 i    j
note that any upper closed set in P is open, so every point x is the crescent
                                            87


---

Ax n Ox, so every evaluation, which gives a nitely additive function on crescents,
is determined by its value on the points of P , also every collection of values ri
with sum less that one is an evaluation since it is Pni=1 ripi and the partial order
is given by the Splitting Lemma.
    We can show that V (P ) is not consistently complete, even when P is. For this
let P have three elements, P = fa; b; a _ bg where neither a v b or b v a holds.
Clearly P is consistently complete. Consider the two measures 1=2 P (a) and
1=2 P (b). They have joint upper bounds 1=2 P (a_b) and 1=2 P (a)+1=2 P (b) but
no least upper bound, since a least upper bound must be below each of these upper
bounds, but  v 1=2 P (a)+1=2 P (b) implies (a_b) = 0 and for such a  to be an
upper bound of 1=2 P (a) and 1=2 P (b), it must be equal to 1=2 P (a)+1=2 P (b).
But clearly 1=2 P (a) + 1=2 P (b) 6v 1=2 P (a _ b), since 1=2 P (a) + 1=2 P (b) has
value 1 on the whole set and 1=2 P (a _ b) has value 1=2. Similarly V (P ) is not
generally a lattice if P is, to see this just consider the example above with an extra
element ? added.
    Consider V (P + Q). An open set in P + Q is the union of two unique open sets
in P and Q respectively, so any evaluation is de ned by the values it takes on the
open sets contained in P or Q (since from modularity (U ) = (U \P )+(U \Q)).
Also it is clear that the restriction of an evaluation on P + Q to P or Q is also an
evaluation. So

           V (P + Q) = f(; ) j  2 V (P );  2 V (Q); (P ) + (Q)  1g:
In fact this is the categorical sum in the category IpoV of V (P ) and V (Q), and
for any monad this is known to be the case.
    The de nition in Section 3.10 of the product of two evaluations de nes a morph-
ism V (P )  V (Q) ! V (P  Q) either by the fact that P;Q is a morphism (which
is because tP;Q is a morphism) or directly since if (1; 1) v (2; 2) then

                              1 1(O)  2 2(O)
                                          88


---

(by monotonicity of integration) and given Fi2I (i; i) = (;  ), i, i directed sets,
then                                  Z
               G
                  (i i)(O) = sup( x2P i(fy j (x; y) 2 Og) di )
                 i2 I                  i2 I

which by directedness of i and i equals
                              Z
                      sup sup      j (fy j (x; y) 2 Og) di :
                          i2I j 2I x2P
But then as the functions of x inside form a directed set by directed monotone
convergence,                     Z
                   R:H:S: = sup        (fy j (x; y) 2 Og) di
                                   i     x2 P

and then again by Equation 4.4
                  Z
                =     sup(i (fy j (x; y) 2 Og)) d =   (O):
                        x2P i



4.6 Concluding Remarks
So far as I know , the idea in this section of using evaluations to represent the
outcome of a probabilistic computation is original. The partial order was inspired
by Saheb-Djahromi's work (although obvious by itself). The categorical aspects
of this chapter are entirely new.
   The discussion in the previous section on the action of the powerdomain is
continued in Chapter 7, we de ne probabilistic versions of useful functions such
as projections and injections.




                                                89


---

                             Chapter 5
  Evaluations on Continuous Ipos


Computationally we expect to use only the minimal set of evaluations containing
all point evaluations, and which is closed under nite linear combinations and
increasing limits. For a continuous ipos this is just the ipo generated by limits
of linear combinations of point evaluations. In this chapter we will show that
if P is a continuous ipo, all continuous evaluations are a directed limit of linear
combinations of point evaluations. This main result will enable us to show that
V -algebras and abstract probabilistic domains are isomorphic on continuous ipos.
We will also show that this makes all continuous evaluations on continuous ipos
extend to measures, so showing that the powerdomain of evaluations is identical
to the ones of measures constructed by Saheb-Djahromi and Graham.
   For measures, the question of whether all measures can be generated from
point measures has been examined before, Djahromi (in [35]) shows this can be
done for !-algebraic ipos and Graham [14] shows it for RSFP domains.




                                        90

