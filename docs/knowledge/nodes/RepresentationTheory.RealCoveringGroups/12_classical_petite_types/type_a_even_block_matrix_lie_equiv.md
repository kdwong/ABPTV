---
id: unitary_shimura.type_a_even_block_matrix_lie_equiv
title: Matrix realization of the even orthogonal block equivalence
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_block_borel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicCoordinates
  declarations:
  - Langlands.RealCoveringGroups.exists_orthogonalIsotropicEvenBlockMatrixLieEquiv
verification:
  alignment: pending
---

# Matrix realization of the even orthogonal block equivalence

**Proposition.** Let $`C`$ be the paired isotropic change of basis in
even dimension. The Lie equivalence $`F`$ identifying the real coordinate
block centralizer after complexification with its monomial description
and carrying imaginary plane generators to the paired diagonal can be
chosen to satisfy $`AC=CF(A)`$ for every complex skew matrix $`A`$.

**Proof.** The Gram matrix of the columns of $`C`$ is the paired form.
Consequently $`A\mapsto C^{-1}AC`$ is a Lie equivalence from the skew
matrices for the standard form to the skew matrices for the paired
form. The block centralizer and the plane generators are carried to
the indicated subalgebra and diagonal by the block-sign and plane
identities for this very change of basis. Multiplication on the
left by $`C`$ gives the required matrix equation. $`\square`$
