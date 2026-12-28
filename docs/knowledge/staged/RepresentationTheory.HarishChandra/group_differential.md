---
id: harish_chandra.group_differential
title: Differentiation of a morphism of affine groups
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.tangent_functions
- harish_chandra.invariant_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupDifferential
  declarations:
  - Langlands.HarishChandra.Orbit.groupDifferential
  - Langlands.HarishChandra.Orbit.differential_range
---

# Differentiation of a morphism of affine groups

**Proposition.** Let $`j:H\to K`$ be a homomorphism of complex
affine groups with pullback $`q`$. There is a unique Lie
homomorphism $`dj:\mathrm{Lie}H\to\mathrm{Lie}K`$
such that $`(dj\thinspace X)(f)(1)=X(qf)(1)`$ for all $`X,f`$.
If $`q`$ is surjective, the image consists exactly of those
$`Y`$ whose values at the identity annihilate $`\ker q`$.

**Proof.** Composition with $`q`$ preserves the Leibniz rule at
the identity. Uniqueness of left invariant extension gives a
linear map. Applying the formula to left translates gives
$`q((dj\thinspace X)f)=X(qf)`$ as an identity of regular functions.
Taking commutators proves the Lie identity. When $`q`$ is
surjective, a functional annihilating its kernel descends to
the quotient. Lifting the two factors in a product shows
that the descended functional satisfies the Leibniz rule.
The converse follows at once from the evaluation identity.
$`\square`$
