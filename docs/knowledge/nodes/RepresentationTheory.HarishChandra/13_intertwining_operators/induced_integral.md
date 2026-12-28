---
id: unitary_shimura.induced_integral
title: Induction of an intertwining integral from a Levi subgroup
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_integrals
- harish_chandra.induction_exact
- harish_chandra.normalized_stages
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.InducedIntegral
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.induced
  - Langlands.RealCoveringGroups.StandardIntegral.adjacent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Induction of an intertwining integral from a Levi subgroup

**Notation.** Let $`Q=LU`$ be a real parabolic and let $`P,P'`$ be
two parabolics contained in $`Q`$ with the same Levi $`M\subset L`$.
Write $`B=P\cap L`$, $`B'=P'\cap L`$. Suppose that $`A`$ realizes the
[[node:unitary_shimura.parabolic_integrals|standard integral]] from
$`B`$ to $`B'`$ in $`L`$, with measure $`\mu`$ on $`L`$. Write $`F,J`$ for the
two scalar section evaluations on $`L`$ and $`F',J'`$ for those on $`G`$.
Write $`p,q`$ for evaluation at the identity in the outer induction,
transported by the [[node:harish_chandra.normalized_stages|two
isomorphisms of induction in stages]].

**Theorem.** Assume that the inclusion $`j\colon L\to G`$ is measurable
for $`\mu`$ and that $`y\mapsto F'_v(yx,\xi)`$ is measurable for the image
measure for every $`x,v,\xi`$. Suppose that for each $`x\in G`$ there exist
$`l\in L`$, a compact action $`k`$, and $`c\in\mathbb C`$ such that

$$
 F'_v(j(y)x,\xi)=c F_{p(kv)}(yl,\xi),\qquad
 J'_w(x,\xi)=c J_{q(kw)}(l,\xi)
$$

for all $`y,v,w,\xi`$. Then any morphism $`T`$ with $`qT=Ap`$ realizes the
standard integral for $`j_*\mu`$. Such a morphism exists for the
normalized algebraic inductions with a common outer parameter.

**Proof.** The scalar formula for $`F'`$ reduces absolute convergence
to that in $`L`$. Its integral is
$`cJ_{A p(kv)}(l,\xi)=cJ_{q(kTv)}(l,\xi)=J'_{Tv}(x,\xi)`$.
For existence, compose the inverse of the first isomorphism of induction
in stages with the [[node:harish_chandra.induction_exact|induced
morphism]] of $`A`$ and then with the second isomorphism. Evaluation
of the induced morphism gives $`qT=Ap`$. $`\square`$

**Remark.** When $`P`$ and $`P'`$ are adjacent, choose the intermediate
Levi for their common wall. The inner integral then has relative rank
one. In the usual section realization the two displayed formulas follow
by writing $`x=u j(l)k`$ and using the common outer character on $`Q`$.
