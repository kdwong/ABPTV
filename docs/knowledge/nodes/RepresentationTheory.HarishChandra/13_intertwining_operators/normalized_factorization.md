---
id: unitary_shimura.normalized_factorization
title: Normalized composition and cancellation of adjacent reflections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_factorization
- unitary_shimura.parabolic_strings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizedFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.cocycle
  - Langlands.RealCoveringGroups.StandardIntegral.normalized_word
  - Langlands.RealCoveringGroups.StandardIntegral.normalized_of_integrals
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized composition and cancellation of adjacent reflections

**Theorem.** For every chamber $`p`$, write $`C_p(u)`$ for the set of walls
separating $`p`$ from $`u`$. Let $`R_{v,u}\colon V_u\to V_v`$ be operators with
$`R_{u,u}=1`$ and

$$
 R_{v,p}=R_{v,u}R_{u,p}\qquad(C_p(u)\subseteq C_p(v)).
$$

For each adjacent pair $`u,v`$ assume $`R_{v,u}R_{u,v}=1_{V_v}`$. Assume also
that adjacent chambers have comparable wall sets relative to each $`p`$.
If a gallery of adjacent chambers joins $`q`$ to $`v`$, then for every $`p`$
one has $`R_{v,p}=R_{v,q}R_{q,p}`$.

**Proof.** For an adjacent step $`u,v`$ the asserted formula follows from the
interval identity if $`C_p(u)\subseteq C_p(v)`$. In the other case the interval
identity gives $`R_{u,p}=R_{u,v}R_{v,p}`$. Compose on the left by $`R_{v,u}`$.
Thus each step can be appended to a product starting at an arbitrary
chamber. Apply this assertion successively with initial chambers $`p`$ and
$`q`$, starting from $`R_{q,q}=1`$. $`\square`$

**Corollary.** For a Weyl group and a fixed initial datum, take
$`C_1(u)=\mathcal I(u)`$ as in
[[node:unitary_shimura.standard_factorization|the reduced expression theorem]].
Assume the interval identity for this initial datum and cancellation for
all adjacent pairs. Then the ordered product for any word equals the operator
of its Weyl product, with the inducing data transformed at each step.

**Proof.** Left multiplication by a simple reflection adds or removes one
inversion. In the decreasing case, apply the increasing case to the reverse
edge, using the fact that the reflection has order two. The one-step
argument above extends the assertion from a suffix of a word to the word.
For operators given by scalar multiples of the integrals on increasing
intervals, the interval identity follows by the product formula and
multiplicativity of the scalars. $`\square`$

These hypotheses apply to compatible normalizations where the identities
are defined. At a pole one must work with meromorphic identities and
specialize only when the appropriate operators are regular.
