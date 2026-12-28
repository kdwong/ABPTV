---
id: harish_chandra.parabolic_transport
title: Transport of normalized induction and the parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.half_trace_change
- harish_chandra.induction_change
- harish_chandra.normalized_induction
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicTransport
  declarations:
  - Langlands.HarishChandra.Parabolic.transport_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transport of normalized induction and the parameter

Let $`P,P'`$ be parabolic splittings in two Harish-Chandra pairs.
Suppose an isomorphism $`c`$ from the second pair to the first sends
the second parabolic onto the first by a Lie isomorphism $`u`$ and
identifies the compact Levi groups by $`b:H'\xrightarrow{\sim}H`$.
Let $`r,r'`$ denote the Levi projections, and assume $`ru=fr'`$ for
an injective Lie map $`f`$ of Levi algebras. Suppose $`\nu'=\nu f`$.
Let $`a:E\to E'`$ be a linear isomorphism satisfying

$$
 a\tau(bh)=\tau'(h)a,\qquad a\thinspace d(fX)=d'(X)a
$$

for all $`h\in H'`$ and Levi Lie elements $`X`$.

**Theorem.** There is an isomorphism
$`I_P(E,\nu)^c\xrightarrow{\sim}I_{P'}(E',\nu')`$
whose evaluation on the right is $`a`$ times evaluation on the left.

**Proof.** Injectivity gives $`u^{-1}(\ker r)=\ker r'`$. By
[[node:harish_chandra.half_trace_change|invariance of half traces]],
the two normalized inducing actions are intertwined by $`a`$ on the
Lie generators. This also holds on the compact generators by
hypothesis and therefore on all products. Apply
[[node:harish_chandra.induction_change|transport of pair induction]].
$`\square`$

For conjugation by a Weyl representative this formula requires
transport of both the Levi representation and its parameter.
