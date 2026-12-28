---
id: harish_chandra.comparison_induction
title: Scalar comparison for the two normalized inductions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.canonical_dual
- harish_chandra.long_comparison
- harish_chandra.intertwiner_transport
- harish_chandra.parabolic_characters
- harish_chandra.compact_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.dual_equiv
  - Langlands.HarishChandra.Parabolic.compare_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar comparison for the two normalized inductions

**Lemma.** Let the compact Levi embedding and the parabolic splitting satisfy the algebraic Iwasawa conditions. Assume the ambient Lie algebra, the compact Lie algebras and the Levi algebra are reductive. Let $`E`$ be an admissible algebraic Levi module and $`\nu`$ a Lie algebra character invariant under the compact Levi and vanishing on its Lie algebra. Then

$$
I_B(E^\vee,-\nu)\simeq I_B(E,\nu)^\vee.
$$

**Proof.** Choose the linear projections given by the splitting. The adjoint traces vanish by reductivity. Invariance of the normalizing trace and its vanishing on the compact intersection give the hypotheses of [[node:harish_chandra.canonical_dual|normalized induction duality]]. $`\square`$

**Theorem.** For two such splittings $`A,B`$ with this common Levi let $`X=I_A(E,\nu)`$ and $`Y=I_B(E,\nu)`$. Suppose $`T:X\to Y`$ has greatest proper kernel and no proper submodule of $`X`$ maps nontrivially to $`T(X)`$. Assume a homomorphism on $`I_B(E^\vee,-\nu)`$ with greatest proper kernel is given. Then every nonzero submodule of $`Y`$ contains $`T(X)`$ and every homomorphism $`X\to Y`$ is a unique scalar multiple of $`T`$.

**Proof.** The compact evaluation theorem gives admissibility of both $`X`$ and $`Y`$. Transport the second kernel by the preceding isomorphism. Its annihilator is the least nonzero submodule of $`Y`$ and equals the simple image of $`T`$. Now apply [[node:harish_chandra.long_comparison|scalar comparison]]. In the opposite case the two head assertions are those for the positive inducing data $`(A,E,\nu)`$ and $`(B,E^\vee,-\nu)`$. $`\square`$
