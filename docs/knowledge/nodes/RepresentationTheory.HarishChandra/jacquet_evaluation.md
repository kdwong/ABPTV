---
id: harish_chandra.jacquet_evaluation
title: Dual evaluation and the first quotient of an actual induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_estimate
- harish_chandra.comparison_induction
- harish_chandra.evaluation_surjective
- harish_chandra.dual_evaluation
- harish_chandra.parabolic_characters
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEvaluation
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.evaluation_onto
  - Langlands.HarishChandra.Parabolic.Splitting.dual_quotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Dual evaluation and the first quotient of an actual induction

**Proposition.** Let $`P`$ have a Levi splitting satisfying the compact
intersection and the infinitesimal Iwasawa decomposition conditions.
Assume reductivity of the two Lie algebras and the two compact Lie
algebras. Let the character $`\nu`$ be invariant under the compact Levi
and zero on its Lie algebra. Evaluation at the identity on
$`I_P(E,\nu)`$ is surjective. If $`E`$ is admissible, there is a surjective
parabolic morphism

$$
\delta:I_P(E,\nu)^\vee\longrightarrow E^\vee\otimes
\mathbb C_{\rho_P-\nu}
$$

whose translates separate points. Any exponent estimate
[[node:harish_chandra.jacquet_estimate|excluding a ray]] on the kernel
of evaluation in $`I_P(E^\vee,-\nu)`$ holds also on $`\ker\delta`$.

**Proof.** The half trace is invariant and vanishes on the compact
intersection. Apply [[node:harish_chandra.evaluation_surjective|surjectivity of evaluation]].
Transfer evaluation under the contragredient isomorphism for normalized
induction. The translates separate by Frobenius reciprocity.
The identification carries one evaluation kernel onto the other,
so transport the estimate by the preceding lemma. $`\square`$
