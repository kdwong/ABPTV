---
id: unitary_shimura.symplectic_matrix_cartan
title: The splitting Cartan of the symplectic matrix algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.RootData
uses:
- unitary_shimura.symplectic_compact_cartan
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.symplectic_center
- unitary_shimura.orthogonal_product_split_diagonal
- unitary_shimura.symplectic_orthogonal_complex_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCompactImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixGraph
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalMatrixGraph
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalCompactImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalGraphCartan
  declarations:
  - Langlands.RealCoveringGroups.symplecticDiagonalCartan
  - Langlands.RealCoveringGroups.isCartanSubalgebra_symplecticDiagonalCartan
  - Langlands.RealCoveringGroups.isTriangularizable_symplecticDiagonalCartan
  - Langlands.RealCoveringGroups.exists_typeCLieEquiv_matching_originalCartan
  - Langlands.RealCoveringGroups.eq_one_or_neg_one_of_commutes_symplecticLie
  - Langlands.RealCoveringGroups.symplecticMatrix_transpose_mul_eq_one_of_conjugation_transpose
  - Langlands.RealCoveringGroups.symplecticMatrixHom_orthogonal_of_fixed_projection
  - Langlands.RealCoveringGroups.symplecticMatrixHom_conjugation_eq_adjoint
  - Langlands.RealCoveringGroups.exists_symplecticMatrixGraph_of_lieEquiv
  - Langlands.RealCoveringGroups.exists_typeCSymplecticGraph_on_originalIdentityComponent
  - Langlands.RealCoveringGroups.symplecticGraph_image_fixed_eq_compact
  - Langlands.RealCoveringGroups.typeCOriginalSymplecticGraph_image_fixed_eq_compact
  - Langlands.RealCoveringGroups.symplecticGraph_comap_diagonal_eq_comap_expCentralizer
  - Langlands.RealCoveringGroups.typeCOriginalSymplecticGraph_comap_cartan_and_diagonal_le_range
verification:
  alignment: pending
---

# The splitting Cartan of the symplectic matrix algebra

**Proposition.** Let $I$ be a finite set. The subalgebra of diagonal
matrices in $\mathfrak{sp}(\mathbb R^I\oplus\mathbb R^I)$, for the
standard alternating form, is a splitting Cartan subalgebra.

**Proof.** The diagonal symplectic matrices have entries $v_i$ in the
first block and $-v_i$ in the second, where $v$ ranges over
$\mathbb R^I$. They form an abelian subalgebra. For every pair of distinct
positions $p,q$, some such diagonal matrix $H$ satisfies
$H_{pp}\ne H_{qq}$. If $X$ normalizes the subalgebra, then the
$(p,q)$ entry of $[H,X]$ is zero. This entry equals
$(H_{pp}-H_{qq})X_{pq}$, so $X_{pq}=0$. Thus the diagonal subalgebra
is self-normalizing and is a Cartan subalgebra.

For each $H$ in the subalgebra, the adjoint action of $H$ on the full
matrix algebra has the matrix units as eigenvectors with eigenvalues
$H_{pp}-H_{qq}$. Its restriction to the invariant symplectic Lie
subalgebra is diagonalizable over $\mathbb R$. Hence the Cartan
subalgebra is splitting. $\square$

**Proposition.** Suppose the real Lie algebra of an original split
linear group is isomorphic to the standard symplectic Lie algebra.
Let its prescribed splitting Cartan be negated by the differential
of the prescribed Cartan involution. There is a Lie isomorphism
carrying that Cartan onto the diagonal symplectic Cartan and
intertwining the differential of the involution with negative
transpose.

**Proof.** The block form of the infinitesimal symplectic matrices
shows that negative transpose preserves the Lie algebra. It gives
an involutive Lie automorphism and negates the diagonal Cartan.
The defining representation realizes this involution by negative
transpose, so its derived Cartan form is positive definite. Apply
the simultaneous Cartan comparison to the prescribed Lie
isomorphism and the two splitting Cartans. $\square$

**Proposition.** A real symplectic matrix centralizing the symplectic
Lie algebra is the identity or its negative. If conjugation by a real
symplectic matrix $U$ commutes with negative transpose on the Lie
algebra, then $U$ preserves the Euclidean form.

**Proof.** A matrix centralizing the Lie algebra commutes with the
symmetric upper block nilpotents and with the lower block nilpotent
whose nonzero block is the identity. It commutes with their sums with
the identity, so the symplectic center calculation applies. In the
second assertion, the conjugation identity implies that
$U^{\mathsf T}U$ centralizes the Lie algebra. This is a symplectic
matrix, and a diagonal entry is a sum of squares. Thus the sign is
positive. $\square$

**Proposition.** The Lie isomorphism of the preceding Cartan
comparison is realized on a finite central graph cover of the
original real identity component. The matrix homomorphism on the
graph realizes the corresponding exponentials. Above the fixed
subgroup of the original Cartan involution its matrices are
orthogonal as well as symplectic.

**Proof.** Identify the Lie algebra of the real identity component
with that of the full real group by the differential of the open
inclusion. Integrate the graph of the matrix Lie homomorphism into
the product with the group of invertible matrices. The original
projection is a covering homomorphism, and the matrix projection
preserves the alternating form. The adjoint action of a kernel
element on the graph Lie algebra is trivial by injectivity of the
original projection differential. Its matrix therefore centralizes
the symplectic Lie algebra. Projection on the matrix factor embeds
the kernel into the two scalar matrices. The differential relation
and naturality of the exponential give the exponential formula.
Over a fixed point of the original involution, covariance of the
adjoint action makes matrix conjugation commute with negative
transpose. The preceding proposition gives orthogonality. $\square$

**Proposition.** Let $p$ and $F$ be the projections of the preceding
graph to the original real identity component and the symplectic
matrix group. Let $K_0$ be the subgroup of fixed points of the original
Cartan involution in the real identity component. Then $F(p^{-1}(K_0))$
is the orthogonal symplectic subgroup.

**Proof.** The preceding proposition gives orthogonality of the image.
Conversely, let $g$ be orthogonal and symplectic. Choose a skew-symmetric
symplectic logarithm $Z$ of $g$ by
[[node:unitary_shimura.symplectic_orthogonal_complex_action]]. Let $X$
be its inverse image under the prescribed Lie isomorphism. Since
$-Z^{\mathsf T}=Z$, the comparison of involutions shows that $X$ is
fixed by the differential of the original involution. Naturality of
the exponential gives $\exp X\in K_0$. The lift of this exponential
on the graph has matrix projection $\exp Z=g$. $\square$

**Proposition.** Let $A$ be the subgroup of real points of the
prescribed split torus, and let $A_C$ be the diagonal subgroup of the
standard symplectic matrix group. On the graph, the inverse images
of $A$ and $A_C$ coincide, and the matrix projection contains $A_C$.

**Proof.** Differentiation of both graph projections identifies the
adjoint action of $p(x)$ with conjugation by $F(x)$ under the
prescribed Lie isomorphism, for each point $x$ of the graph. Thus
$p(x)$ fixes the split Lie Cartan pointwise exactly when $F(x)$
centralizes the diagonal symplectic Lie Cartan. Naturality of the
exponential and differentiation at zero identify the pointwise
adjoint stabilizer with the centralizer of the Cartan exponentials.
On the original group this centralizer is $A$. On the matrix group
the centralizer of the diagonal Lie Cartan is $A_C$.
Every element of $A_C$ is a compact diagonal sign matrix times the
exponential of a diagonal Lie element. The compact image theorem
gives a lift of the sign matrix. The graph exponential gives a lift
of the exponential. Their product is a lift of the given element.
$\square$

