---
id: unitary_shimura.type_d_original_cartan
title: The original split Cartan in even orthogonal coordinates
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixCartan
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixRootSystem
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalPairedCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalGraphCompactImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalProjectedRootRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalQuarterReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.mem_typeD_iff_opposite_entries
  - Langlands.ClassicalAndExceptionalGroups.typeD_diagonal_mem
  - Langlands.ClassicalAndExceptionalGroups.typeD_diagonal_eq
  - Langlands.ClassicalAndExceptionalGroups.isCartanSubalgebra_typeDDiagonalCartan
  - Langlands.ClassicalAndExceptionalGroups.typeDMatrixRootVector_mem
  - Langlands.ClassicalAndExceptionalGroups.lie_typeDMatrixRootVector
  - Langlands.ClassicalAndExceptionalGroups.typeD_eq_sum_rootVectors
  - Langlands.ClassicalAndExceptionalGroups.isTriangularizable_typeDDiagonalCartan
  - Langlands.ClassicalAndExceptionalGroups.typeDMatrixInvolution_apply_diagonal
  - Langlands.ClassicalAndExceptionalGroups.range_root_typeDDiagonalCartan
  - Langlands.RealCoveringGroups.typeDEquivSo'_diagonalCartan
  - Langlands.RealCoveringGroups.orthogonalMatrix_toBlocks₁₁_det_pos_of_connected
  - Langlands.RealCoveringGroups.orthogonalGraph_image_fixed_eq_compactProduct
  - Langlands.RealCoveringGroups.typeD_pairedRootWeights_iff
  - Langlands.RealCoveringGroups.exists_rootSetD_of_typeD_pairedRootWeights
  - Langlands.RealCoveringGroups.typeD_projectedCurves_and_reference_planes
  - Langlands.RealCoveringGroups.exists_typeD_liftedQuarter_reflection_of_exponential
  - Langlands.RealCoveringGroups.exists_typeD_base_with_signed_reflections
verification:
  alignment: pending
---

# The original split Cartan in even orthogonal coordinates

**Definition.** For a finite set $`I`$, index the hyperbolic basis by
$`I\sqcup I`$ and denote the exchange of the two copies by
$`i\mapsto\bar i`$. Let $`J_D`$ be the matrix with entries one at
$`(i,\bar i)`$ and zero elsewhere. The split even orthogonal Lie
algebra consists of the matrices $`X`$ satisfying
$`X^{\mathsf T}J_D+J_DX=0`$.

**Proposition.** The diagonal matrices with entries $`(h,-h)`$,
where $`h\in\mathbb R^I`$, are a splitting Cartan subalgebra.
Relative to the coordinate functionals of $`h`$, the roots are
$`\varepsilon_i\pm\varepsilon_j`$ and their negatives for
$`i\ne j`$. The matrix involution given by exchanging the two
copies of $`I`$ restricts to negative transpose.

**Proof.** The skew-adjoint equation is
$`X_{\bar j,\bar i}=-X_{ij}`$. It gives the stated diagonal
subalgebra. Two distinct positions have distinct coordinate
functionals on the subalgebra. If $`X`$ normalizes it, the
$`(i,j)`$ entry of $`[H,X]`$ is zero for every diagonal $`H`$ and
$`i\ne j`$. Choosing $`H`$ with $`H_{ii}\ne H_{jj}`$ shows that $`X`$
is diagonal. The diagonal subalgebra is abelian, so it is
Cartan.

The paired matrix units $`E_{ij}-E_{\bar j,\bar i}`$ span the
skew-adjoint space, since projecting a matrix to its
skew-adjoint part sends every ordinary matrix unit to one
half of the corresponding paired unit. Each paired unit
is a simultaneous eigenvector with weight the difference
of the diagonal coordinates in positions $`i,j`$. This gives
the splitting property. The weight is nonzero precisely
for $`i\ne j`$, and the paired unit vanishes for $`i=\bar j`$.
The remaining differences are exactly the asserted roots.
The entry relation also gives
$`X_{\bar i,\bar j}=-X_{ji}`$, so exchange of the hyperbolic
coordinates agrees with negative transpose. $`\square`$

**Corollary.** If the original Lie algebra is isomorphic to this
split even orthogonal algebra, the isomorphism can be chosen
to match the prescribed splitting Cartan and Cartan involution.

**Proof.** The involution is negative transpose in a faithful
matrix realization and negates the diagonal Cartan. Apply the
simultaneous Cartan comparison to the two splitting Cartans
and their Cartan involutions. $`\square`$

**Lemma.** Let a continuous matrix homomorphism from a connected
group preserve the split signature form. The determinant of
its upper-left block is positive everywhere.

**Proof.** Write $`P`$ for the upper-left block and $`R`$ for the
lower-left block of the matrix. Preservation of the form gives
$`P^{\mathsf T}P=1+R^{\mathsf T}R`$, so $`P`$ is injective and has
nonzero determinant. The determinant is continuous and takes
value one at the identity. Its sign is therefore positive
throughout the group. $`\square`$

**Proposition.** On the connected even orthogonal graph, the
inverse image of the fixed subgroup of the original Cartan
involution maps onto the block product of the two special
orthogonal groups.

**Proof.** At a point above the fixed subgroup, conjugation
on the orthogonal Lie algebra commutes with transpose. Thus
the Euclidean Gram matrix commutes with the full orthogonal
Lie algebra and is scalar. Its nonnegative diagonal and
determinant one force it to be the identity. Preserving both
forms gives block diagonal matrices. The upper-left
determinant is positive and both block determinants have
absolute value one. Since their product is one, both are one.
Conversely, each block-diagonal skew generator lifts to a
generator fixed by the original involution. Its exponential
lies in the fixed inverse image and maps to the given matrix
exponential. These exponentials generate the connected
compact matrix product. $`\square`$

**Proposition.** In rank at least four, the type $`D`$ matrix
comparison gives both assertions of [Lemma 10.9](https://doi.org/10.1090/S0894-0347-06-00530-3) on the original
compact subgroup, with the prescribed quarter turns representing
the corresponding Weyl reflections.

**Proof.** On the finite central graph, the two inverse images
of the original split Cartan and the corresponding matrix
Cartan coincide under the split-Cartan comparison. On the
inverse image of the original compact subgroup, the two
projections are local diffeomorphisms onto their images.
Lift each normalized generator to the graph and exponentiate.
The projected matrix curve is a paired plane rotation with
either orientation. Both relative signs occur on a fixed plane,
using the difference and the sum of the same two coordinate
functionals. Thus the curve family satisfies the hypotheses
of the compact matrix classification.

The ordered simple roots are the consecutive differences
and the sum of the last two coordinates. These have the type
$`D`$ Cartan matrix and determine the identification of the
matrix Weyl group with the Weyl group of the original Cartan.
At every prescribed quarter turn, the rank-one exponential
acts on the Cartan by its coroot reflection. Consequently the
same identification carries each prescribed normalizer class
to the corresponding reflection. The comparisons of spherical
multiplicities along the two compact projections give the
classification on the original compact identity component.
The compact component comparison and twisting by the character
extension give the assertions for the full compact subgroup and
the given pseudospherical character. $`\square`$

The following proofs are preserved in the earlier Lean edition.

- [`OrthogonalGraphCompactComparison.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OrthogonalGraphCompactComparison.lean#L33)
- [`TypeDOriginalFullPetite.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDOriginalFullPetite.lean#L45)
- [`TypeDOriginalFullSphericalPetite.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDOriginalFullSphericalPetite.lean#L46)
- [`TypeDOriginalMatrixGraph.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDOriginalMatrixGraph.lean#L53)
- [`TypeDOriginalSphericalGraph.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDOriginalSphericalGraph.lean#L57)
- [`TypeDOriginalTableFour.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDOriginalTableFour.lean#L88)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_d_original_cartan.md) includes supplementary proofs for this entry.
