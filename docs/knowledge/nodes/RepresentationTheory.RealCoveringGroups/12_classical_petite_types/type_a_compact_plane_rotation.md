---
id: unitary_shimura.type_a_compact_plane_rotation
title: Coordinate-plane rotations in the standard type A matrix group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_rotation_lift
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.type_a_compact_weyl
- unitary_shimura.exterior_tensor_rotation_level
- unitary_shimura.exterior_tensor_smooth
- unitary_shimura.special_orthogonal_cayley_chart
- unitary_shimura.special_linear_cofactor_chart
- unitary_shimura.type_a_diagonal_lie_cartan
- unitary_shimura.normalized_root_rotation_sign
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorNormalizedRotations
  declarations:
  - Langlands.RealCoveringGroups.typeACofactor_planeRotation_matrixExp
  - Langlands.RealCoveringGroups.typeASpecialLinearPlaneInclusion
  - Langlands.RealCoveringGroups.typeACompactPlaneRotation
  - Langlands.RealCoveringGroups.typeACompactPlaneRotation_projects
  - Langlands.RealCoveringGroups.typeACompactPlaneRotation_matrix
  - Langlands.RealCoveringGroups.exists_typeACompactNormalizer_quarter
  - Langlands.RealCoveringGroups.exists_typeACompactNormalizer_normalizedQuarter
  - Langlands.RealCoveringGroups.typeACompactPlaneRotation_coordinate_weights
  - Langlands.RealCoveringGroups.typeACompactPlaneRotation_weights
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_exteriorTensor_typeAPlaneRotations
  - Langlands.RealCoveringGroups.normalizedRootRotation_eq_typeACompactPlaneRotation
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_exteriorTensor_typeANormalizedRotations
  - Langlands.RealCoveringGroups.exists_smooth_level_two_typeACompactExteriorTensorOrbit
  - Langlands.RealCoveringGroups.contMDiff_typeACompactPlaneRotation_cayley
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyLieEquiv_so_plane
  - Langlands.RealCoveringGroups.exists_smooth_level_two_compactExteriorTensorOrbit_cayley
  - Langlands.RealCoveringGroups.contMDiff_typeASpecialLinearPlaneInclusion_cofactor
  - Langlands.RealCoveringGroups.contMDiff_specialOrthogonalToSpecialLinear_cofactor
  - Langlands.RealCoveringGroups.exists_typeACofactorPlaneRotation_from_differential
  - Langlands.RealCoveringGroups.typeACofactorPlaneDifferential_matrix
  - Langlands.RealCoveringGroups.exists_typeACofactorRankOneMatrixFamily
  - Langlands.RealCoveringGroups.typeACofactor_normalizedRotation_eq_or_reverse
  - Langlands.RealCoveringGroups.exists_typeACofactor_normalizedRootHom_and_rotation
  - Langlands.RealCoveringGroups.exists_smooth_level_two_typeAExteriorOrbit_normalized
verification:
  alignment: pending
---

# Coordinate-plane rotations in the standard type A matrix group

**Proposition.** Let $p,q$ be distinct coordinate indices in $\mathbb R^n$.
The standard rank-one rotation with parameter $t$, acting on the
coordinates $p,q$ and acting as the identity on all other coordinates,
lies in $\operatorname{SO}(n)$. Its image in
$\operatorname{SL}(n,\mathbb R)$ equals the image of the rank-one
rotation under the special linear inclusion for this plane. On
$\mathbb C^n$ the rotation has a common eigenbasis with characters
$e^{it}$, $e^{-it}$, and $1$ on the remaining basis vectors.

**Proof.** In the order $p,q$, the rank-one block has rows
$(\cos t,\sin t)$ and $(-\sin t,\cos t)$. It is orthogonal and has
determinant one. Extending by the identity on the complement and
reordering the coordinates preserves both properties. The special
linear inclusion is the same operation on the underlying matrix.
The two complex vectors $e_p+i e_q$ and $e_p-i e_q$ are independent
and have respective eigenvalues $\cos t+i\sin t$ and
$\cos t-i\sin t$. The remaining coordinate vectors complete
them to a basis and are fixed. The two displayed eigenvectors may
be indexed by $p$ and $q$, respectively. Euler's formula gives the stated
characters. $\square$

**Corollary.** At $t=\pi/2$ the plane rotation belongs to the compact
normalizer of the diagonal Cartan. Its Weyl image is the transposition
of $p$ and $q$.

**Proof.** The quarter rotation sends $e_p$ to $-e_q$ and $e_q$ to
$e_p$. It fixes every remaining coordinate vector. Thus it is a
determinant-one signed permutation matrix with underlying permutation
$(p\ q)$, and the compact normalizer description gives the result.
$\square$

**Corollary.** In a compact atlas in which the plane rotations and the
exterior tensor square representation are smooth, the representation
has level at most two along this family of rotations.

**Proof.** The characters of the defining action satisfy the
[[node:unitary_shimura.exterior_tensor_rotation_level|plane-rotation weight hypothesis]].
The level comparison applies to their actual tangent vectors. $\square$

**Proposition.** Suppose a normalized compact root rotation for the
inclusion of the special orthogonal subgroup into the special linear
group has a normalized rank-one homomorphism that integrates to the
coordinate-plane inclusion. If both group inclusions are smooth,
the normalized compact rotation is the coordinate-plane curve above.

**Proof.** The [[node:unitary_shimura.integrated_root_rotation_periods|comparison for integrated rank-one homomorphisms]]
identifies the projected normalized curve with the image of the standard
rank-one rotation. The block identity identifies that image with the
projection of the coordinate-plane curve. Injectivity of the compact
inclusion gives equality in the compact group. If the exterior tensor square is smooth, its level
is therefore at most two for any family of such normalized rotations. $\square$

For the compact subgroup inside the special linear matrix group, the same
integration comparison identifies the projected prescribed quarter rotation
with the standard quarter rotation. Its compact Weyl image is therefore
the transposition of the two plane coordinates.

**Corollary.** Let $K=\operatorname{SO}(n)\subset\operatorname{SL}(n,\mathbb R)$.
Suppose the matrix entries on $K$ are smooth, and suppose that the
normalized root homomorphisms integrate to the smooth coordinate-plane
inclusions as above. For every exterior tensor, its $K$-orbit span is
smooth and has level at most two along the normalized compact root
rotations.

**Proof.** The pullback to $K$ through the inverse of the special
orthogonal group identification has the same coordinate matrix
entries. Smoothness and inheritance of level follow from the
[[node:unitary_shimura.exterior_tensor_smooth|orbit-span comparison]].
The image of each normalized rotation has weights $1,-1,0$ as above,
so the plane-rotation bound applies to the ambient pullback. $\square$

**Corollary.** In the Cayley atlas on $\operatorname{SO}(n)$ each
coordinate-plane rotation is smooth. Its velocity at the identity
maps to $E_{pq}-E_{qp}$ under the matrix differential, where $E_{pq}$
is the matrix unit in row $p$ and column $q$. For every exterior
tensor, its orbit span is smooth and has level at most two along
these rotations.

**Proof.** The matrix entries of the coordinate-plane rotation are
smooth, so the [[node:unitary_shimura.special_orthogonal_cayley_chart|Cayley atlas]]
gives smoothness as a curve in the compact group. Differentiating
the displayed rotation block gives the claimed matrix velocity.
The matrix coefficients of the compact group are smooth in this atlas.
The preceding exterior weight calculation and the orbit-span comparison
give the bound. $\square$

**Proposition.** The coordinate-plane inclusion
$f_{pq}\colon\operatorname{SL}(2,\mathbb R)\to\operatorname{SL}(n,\mathbb R)$
is smooth for the cofactor atlas on the target. So is the inclusion of
$\operatorname{SO}(n)$ with its Cayley atlas. If $\phi_{pq}$ is the
differential of $f_{pq}$ expressed on the matrix Lie algebra of
$\operatorname{SL}(2,\mathbb R)$, the standard plane rotation is
a smooth one-parameter subgroup whose derivative after the compact
inclusion is $\phi_{pq}(E_{12}-E_{21})$.

**Proof.** Each matrix coefficient of $f_{pq}$ is either a matrix
coefficient of the source or constant. The compact inclusion preserves
all matrix coefficients. Smoothness therefore follows from the
cofactor atlas. The standard plane rotation projects to the image of
the rank-one rotation under $f_{pq}$. Its differential is consequently
$\phi_{pq}(E_{12}-E_{21})$ by the chain rule. $\square$

In the trace-zero matrix realization of the tangent Lie algebra, the
differential of $f_{pq}$ extends a $2\times 2$ trace-zero matrix by zero
on the complementary coordinates. This follows by differentiating its
matrix coefficients. The four coefficients on the chosen block are
the corresponding coefficients of the rank-one matrix tangent. Every
other coefficient of $f_{pq}$ is constant and therefore has zero
differential.

**Proposition.** Use the diagonal split Cartan and inverse-transpose
involution in the real special linear group. For every root there
is a normalized rank-one homomorphism whose compact rotation is the
standard rotation on the corresponding ordered coordinate plane. Any
normalized compact rotation for that root equals this rotation or
the rotation with the opposite parameter. Consequently exterior
tensor orbit spans have level at most two along every choice of
normalized compact root rotations.

**Proof.** A root has the form $H\mapsto H_{pp}-H_{qq}$ with
$p\ne q$. The differential of the rank-one inclusion on these
coordinates sends the standard diagonal element to $E_{pp}-E_{qq}$
and its upper root vector to $E_{pq}$. The latter lies in the
stated root space. Extension by zero commutes with negative
transpose. The standard compact rotation supplies the compact
preimage of its infinitesimal generator, so the block differential
is normalized.

For an arbitrary normalized homomorphism for the same root, write
$E,F,H$ for the matrices of its upper, lower and diagonal
generators. The weight condition evaluated at $E_{pp}-E_{qq}$
gives $[E_{pp}-E_{qq},E]=2E$. Compatibility with the involution
gives $F=E^{\mathsf T}$. The rank-one relations and the nonzero
homomorphism condition therefore give
$E-F=\pm(E_{pq}-E_{qp})$ by the
[[node:unitary_shimura.type_a_diagonal_lie_cartan|diagonal calculation]].
Uniqueness of a smooth one-parameter subgroup with prescribed
tangent proves the claim about the rotations. Reversal negates
the tangent, which preserves the absolute values of the eigenvalues
tested in the level condition. The standard plane-rotation bound
therefore applies. $\square$
