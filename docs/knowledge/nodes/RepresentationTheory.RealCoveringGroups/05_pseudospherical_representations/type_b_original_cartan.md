---
id: unitary_shimura.type_b_original_cartan
title: Type B of the original splitting Cartan
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- classical_and_exceptional_groups.type_b_matrix_involution
- classical_and_exceptional_groups.type_b_matrix_root_system
- root_data.lie_equiv_cartan_roots
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.orthogonal_product_split_diagonal
- unitary_shimura.orthogonal_rank_one_rotations
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalPairedCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalMatrixRealization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactProjection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRootWeights
  declarations:
  - Langlands.RealCoveringGroups.exists_hasCartanType_B_of_original_orthogonal_lieEquiv
  - Langlands.RealCoveringGroups.exists_typeBLieEquiv_matching_originalCartan
  - Langlands.RealCoveringGroups.exists_typeBPairedLieEquiv_matching_originalCartan
  - Langlands.RealCoveringGroups.exists_typeBMatrixHom_on_originalIdentityComponent
  - Langlands.RealCoveringGroups.typeBMatrixHom_on_originalIdentityComponent_inverseTranspose
  - Langlands.RealCoveringGroups.exists_typeBCompactProductCover_on_originalIdentityComponent
  - Langlands.RealCoveringGroups.typeB_pairedRootWeights_iff
  - Langlands.RealCoveringGroups.exists_rootSetB_of_typeB_pairedRootWeights
verification:
  alignment: pending
---

# Type B of the original splitting Cartan

**Proposition.** Let $G$ be a smooth affine geometrically connected real
algebraic group with an algebraic involution whose associated real form
of $G(\mathbb C)$ is compact. Suppose that the real Lie algebra of $G$ has
nondegenerate Killing form and is isomorphic to the split odd orthogonal
Lie algebra of rank $r\geq1$. Every splitting Cartan subalgebra of the
real Lie algebra on which the differential of the given involution acts
by minus the identity has root system of Cartan type $B_r$.

**Proof.** The
[[node:classical_and_exceptional_groups.type_b_matrix_involution|matrix involution]]
negates the diagonal splitting Cartan of the orthogonal algebra. Its
realization by negative transpose in a faithful matrix representation
gives positivity of the associated Cartan form on the derived algebra.
The compact-real-form hypothesis on $G$ gives a faithful realization of
the given group involution by inverse transpose. The compatible Cartan
conjugacy in the
[[node:unitary_shimura.linear_pseudospherical_criteria|comparison of the original Cartans]]
therefore corrects the Lie isomorphism to carry the diagonal Cartan
onto the given splitting Cartan and intertwine the given involutions. This isomorphism induces an equivalence
of the root pairings. Transport the base of
[[node:classical_and_exceptional_groups.type_b_matrix_root_system|type $B_r$]]
through this equivalence. $\square$

**Proposition.** Under the hypotheses above, let $mathfrak a$ be the
given splitting Cartan subalgebra and let $mathfrak a_0$ be the diagonal
Cartan of the split odd orthogonal Lie algebra. Write $H_0(y)$ for the
diagonal matrix with entries $0$ on the unpaired line and $y_j,-y_j$ on
each hyperbolic pair. There are a Lie isomorphism $d$ to the odd
orthogonal Lie algebra in signature coordinates, a linear coordinate
isomorphism $x:mathfrak a\to\mathbb R^r$, and a bijection $u$ of
the roots of $mathfrak a$ with those of $mathfrak a_0$. Under $d$ the
given Cartan involution acts by negative transpose and each $H$ in
$mathfrak a$ has paired off-diagonal entries $x_j(H)$. For every root
$alpha$ and every $H$ in $mathfrak a$, one has
$$
\alpha(H)=(u\alpha)\bigl(H_0(-x(H))\bigr).
$$

**Proof.** Let $e$ be the compatible Lie isomorphism from the
hyperbolic model to the original Lie algebra. Define $x(H)$ to be the
negative of the diagonal coordinates of $e^{-1}(H)$. Compose $e^{-1}$
with the change to signature coordinates. The
[[node:unitary_shimura.orthogonal_product_split_diagonal|paired-coordinate identities]]
give the Cartan and involution formulas. The inverse of the root
bijection induced by $e$ gives $u$. If $v$ is a nonzero vector in the
root space of $u\alpha$, then $e(v)$ lies in the root space of $alpha$.
Applying $e$ to the bracket of $H_0(-x(H))$ with $v$ and comparing with
the bracket of $H$ with $e(v)$ gives the asserted equality. $\square$

**Corollary.** In the basis of $\mathfrak a^*$ dual to the coordinate
basis of $x$, the roots of $\mathfrak a$ are exactly the signed
coordinate functionals and the signed sums of two distinct coordinate
functionals.

**Proof.** The diagonal Cartan of the split odd orthogonal Lie
algebra has these two families of roots. The bijection $u$ and
the displayed equality negate all the coefficients in the two
families. Both families are stable under negation. Surjectivity
of $u$ gives every functional in the two families. $\square$

**Corollary.** If $r\geq1$, the original real identity component admits
a smooth determinant-one homomorphism preserving the form of signature
$(r+1,r)$ whose differential is $d$ composed with the differential
of the inclusion into the original real points.

**Proof.** The real identity component is open and connected, and its
inclusion induces a Lie isomorphism. Compose this Lie isomorphism with
the paired-coordinate comparison. The odd-dimensional kernel result
then gives the matrix homomorphism on the real identity component.
$\square$

The Cartan involution restricts to the identity component. Its
negative-transpose identity on the differential gives the
[[node:unitary_shimura.orthogonal_rank_one_rotations|inverse-transpose identity]]
for the resulting group homomorphism. In particular, every point of the
identity component fixed by the involution maps to a matrix preserving
the Euclidean form.

**Proposition.** The original compact identity component admits a
surjective local diffeomorphism with central kernel onto
$operatorname{SO}(r+1)\times\operatorname{SO}(r)$ for the same
matrix realization. Its block matrix is the restriction of the
realization to the original compact identity component.

**Proof.** The inclusion of the compact identity component into the
original compact subgroup induces an isomorphism of Lie algebras.
The compact differential into the original real group is injective
and has image the fixed Lie algebra of the involution. Each block
diagonal matrix whose blocks are skew-symmetric is skew adjoint for
the indefinite form and is fixed by negative transpose. Its inverse
image under the given Lie isomorphism therefore lies in that compact
differential image. The matrix homomorphism on the compact identity
component preserves both the Euclidean and indefinite forms. The
compact covering comparison now gives the asserted block projection,
its surjectivity, and its central kernel. $\square$
