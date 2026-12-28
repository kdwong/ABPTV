---
id: classical_and_exceptional_groups.type_b_matrix_cartan
title: The diagonal splitting Cartan in the split odd orthogonal algebra
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixCartan
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.typeB_JB_entry
  - Langlands.ClassicalAndExceptionalGroups.mem_typeB_iff_opposite_entries
  - Langlands.ClassicalAndExceptionalGroups.typeB_diagonal_mem
  - Langlands.ClassicalAndExceptionalGroups.typeB_diagonal_eq
  - Langlands.ClassicalAndExceptionalGroups.isCartanSubalgebra_typeBDiagonalCartan
  - Langlands.ClassicalAndExceptionalGroups.typeBMatrixRootVector_mem
  - Langlands.ClassicalAndExceptionalGroups.typeBMatrixRootVector_apply
  - Langlands.ClassicalAndExceptionalGroups.lie_typeBMatrixRootVector
  - Langlands.ClassicalAndExceptionalGroups.typeB_eq_sum_rootVectors
  - Langlands.ClassicalAndExceptionalGroups.isTriangularizable_typeBDiagonalCartan
verification:
  alignment: pending
---

# The diagonal splitting Cartan in the split odd orthogonal algebra

**Proposition.** Let $`V`$ be a real vector space with a basis consisting of
a distinguished vector $`v_0`$ and hyperbolic pairs $`(v_i,v_{-i})`$. Let the
symmetric form have value $`2`$ on $`(v_0,v_0)`$ and value $`1`$ on each pair
$`(v_i,v_{-i})`$, with all other entries zero. The diagonal matrices with
entries $`0,h_i,-h_i`$ form a splitting Cartan subalgebra of the Lie
algebra of skew-adjoint endomorphisms.

**Proof.** Write $`p\mapsto p^*`$ for the involution of the basis indices
interchanging each hyperbolic pair and fixing $`0`$, and put $`s_0=2`$ and
$`s_p=1`$ otherwise. The skew-adjoint equation at a matrix entry is
$`X_{q^*p^*}s_q=-s_pX_{pq}`$. On diagonal matrices this gives the displayed
entries. The diagonal subalgebra is abelian. Its diagonal functionals
separate the coordinates, so a matrix whose brackets with it are diagonal
is diagonal. It is therefore self-normalizing.

The matrices $`E_{pq}-(s_p/s_q)E_{q^*p^*}`$ are skew-adjoint. Every
skew-adjoint matrix is one half of the sum of these matrices weighted by
its entries $`X_{pq}`$. Each of the displayed matrices has adjoint weight
equal to the difference of the diagonal functionals at $`p`$ and $`q`$.
Thus every element of the diagonal Cartan acts diagonalizably on the Lie
algebra. $`\square`$
