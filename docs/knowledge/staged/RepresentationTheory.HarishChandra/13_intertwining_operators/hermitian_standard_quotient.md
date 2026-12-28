---
id: unitary_shimura.hermitian_standard_quotient
title: Invariant Hermitian form on the Langlands quotient
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_long_operator
- unitary_shimura.split_cartan
- harish_chandra.hermitian_inducing_symmetry
- harish_chandra.hermitian_head
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HermitianStandardQuotient
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.hermitian_standard_quotient
---

# Invariant Hermitian form on the Langlands quotient

**Theorem.** Assume the hypotheses of the standard long operator theorem for the complexified Lie algebra of a real group. Assume also that the compact real forms and the Levi inclusion are compatible with the real Lie algebras and that the compact directions are real. Suppose a compact representative reverses the grading, fixes the isomorphism class of the inducing module, and carries $`\nu`$ to $`-\overline{\nu}`$ on the real Levi. Write $`I=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$. Then the head $`J`$ of $`I`$ is irreducible, and $`O`$ realizes the Hermitian dual of $`I`$ by a pairing $`D`$. There are nonzero morphisms $`T:I\to O`$. For every such $`T`$, the form $`B(v,w)=(D(Tv))(w)`$ has a nonzero diagonal value. Normalizing this value to one gives an invariant Hermitian form $`H`$ with radical $`\ker T`$. Every invariant sesquilinear form is a multiple of $`H`$. The form descends uniquely to a nondegenerate invariant Hermitian form on $`J`$, and $`J`$ is unitarizable if and only if $`H`$ is positive semidefinite.

**Proof.** The compact directions span by injectivity of the compact Lie inclusion and the spanning hypothesis for the split Cartan. The grading is real by the real split coordinates. The Weyl symmetry criterion therefore identifies the opposite induction with the Hermitian dual. Apply the standard long operator theorem and the proposition on the normalized long form on the head, using $`\ker T=\mathrm{rad}(I)`$ and the one-dimensionality of the space of morphisms. $`\square`$
