---
id: classical_and_exceptional_groups.symplectic_scheme_points
title: Matrix points of the symplectic scheme and its block open
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.bilinear_stabilizer_scheme
- classical_and_exceptional_groups.symplectic_affine_chart
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemePoints
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticMatrixPointEquiv
  - Langlands.ClassicalAndExceptionalGroups.symplecticMatrixPointEquiv_precomp
  - Langlands.ClassicalAndExceptionalGroups.symplecticMatrixPointEquiv_mem_blockOpen_iff
verification:
  alignment: pending
---

# Matrix points of the symplectic scheme and its block open

**Proposition.** Let $`R`$ be a commutative ring and $`r\geq0`$. For each
commutative $`R`$-algebra $`A`$, evaluation of the universal matrix
identifies the group $`\mathrm{Sp}_{2r,R}(A)`$ with the group of
symplectic matrices of size $`2r`$ over $`A`$. For every homomorphism
$`f:A\to B`$ of $`R`$-algebras, the induced map on points applies $`f`$ to
each matrix entry. For a field $`A`$, the image
of an $`A`$-valued point belongs to the block open if and only if the
upper-left block of its matrix is invertible.

**Proof.** The point map of the
[[node:classical_and_exceptional_groups.bilinear_stabilizer_scheme|bilinear stabilizer]]
is evaluation on the entries of the universal matrix. Reindexing
those entries by the two blocks gives a multiplicative map to the
symplectic matrices. The coordinate algebra homomorphism of a point
is determined by these entries, since the determinant inverse is
determined by the entries. Evaluation at any symplectic matrix
defines a point because the matrix satisfies the stabilizer equation
and its determinant is a unit. The map is therefore bijective.

For a field $`A`$, the image of the unique point of
$`\mathrm{Spec}\thinspace A`$ belongs to the distinguished open if and
only if the defining function evaluates to a nonzero element of
$`A`$. This value is the determinant of the upper-left block.
$`\square`$
