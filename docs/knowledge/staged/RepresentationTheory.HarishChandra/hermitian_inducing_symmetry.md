---
id: harish_chandra.hermitian_inducing_symmetry
title: The Weyl symmetry criterion for opposite Hermitian duality
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.opposite_hermitian_duality
- harish_chandra.unitary_hermitian_duality
- harish_chandra.real_parabolic_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianInducingSymmetry
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.hermitian_of_symmetry
---

# The Weyl symmetry criterion for opposite Hermitian duality

**Theorem.** Suppose the compact real form acts on the underlying real Lie algebra and has a family of real compact directions spanning its complex Lie algebra. Assume that the inducing compact real form is Zariski dense and maps into it. Let $`A,B`$ be opposite parabolics with real grading and real Levi inclusion, under the reductivity hypotheses for normalized induction. Assume that the compact Levi is the full stabilizer of the grading. Let $`E`$ be an irreducible unitarizable Harish-Chandra module of the Levi. If a compact representative reverses the grading, fixes the isomorphism class of $`E`$ and carries $`\nu`$ to $`-\overline\nu`$ on the real Levi, then $`I_B(E,\nu)`$ is in Hermitian duality with $`I_A(E,\nu)`$.

**Proof.** A positive invariant form on $`E`$ gives Hermitian self-duality. The real parabolic sum, compatibility with real projection and reality of the half-trace follow from the real grading. Apply the theorem on opposite Hermitian duality. $`\square`$
