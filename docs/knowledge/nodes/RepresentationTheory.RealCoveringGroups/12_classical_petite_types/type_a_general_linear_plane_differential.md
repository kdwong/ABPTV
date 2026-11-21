---
id: unitary_shimura.type_a_general_linear_plane_differential
title: The rank-one plane inclusion in the real general linear group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_compact_plane_rotation
- unitary_shimura.type_a_orthogonal_cayley_lie_group
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearPlaneDifferential
  declarations:
  - Langlands.RealCoveringGroups.typeAGeneralLinearPlaneInclusion
  - Langlands.RealCoveringGroups.exists_typeAGeneralLinearPlaneDifferential
verification:
  alignment: pending
---

# The rank-one plane inclusion in the real general linear group

**Proposition.** Let $J$ be a finite set with a specified ordered
coordinate plane. Embed $\operatorname{SL}(2,\mathbb R)$ into
$\operatorname{GL}(\mathbb R^J)$ by its action on this plane and the
identity on its complement. The embedding is smooth. In the matrix
coordinates of the tangent Lie algebras, its differential extends
a rank-one Lie algebra matrix by zero on the complementary
coordinates. The coordinate-plane rotation in the full orthogonal
subgroup is the normalized compact rotation for this differential.

**Proof.** Factor the embedding through the special linear group.
The plane inclusion is smooth in the cofactor atlas and its
differential in cofactor Lie algebra coordinates is the rank-one
matrix extended by zero. The inclusion into the matrix units is
smooth since evaluation in the full matrix algebra is smooth in
the cofactor atlas. Differentiating that evaluation identifies the
inclusion differential in units coordinates with the matrix in
cofactor Lie algebra coordinates. The chain rule gives the asserted
block. The compact plane rotation agrees pointwise, after inclusion
in the general linear group, with the image of the rank-one compact
rotation. Its derivative at the identity is therefore the image
of the standard compact generator. $\square$
