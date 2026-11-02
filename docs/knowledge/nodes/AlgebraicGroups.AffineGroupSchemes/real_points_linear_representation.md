---
id: affine_group_schemes.real_points_linear_representation
title: Faithful continuous matrix representations of real points
kind: theorem
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- linear_algebraic_groups.embedding_theorem
- affine_group_schemes.general_linear_group_scheme
- affine_group_schemes.real_points_topology
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
  declarations:
  - Langlands.AlgebraicGeometry.generalLinearRealPointHom
  - Langlands.AlgebraicGeometry.injective_generalLinearRealPointHom
  - Langlands.AlgebraicGeometry.continuous_generalLinearRealPointHom
  - Langlands.AlgebraicGeometry.exists_faithful_continuous_matrixRepresentation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Standard algebraic background for the integration paragraph following (4.3), p. 710
---

# Faithful continuous matrix representations of real points

Let $\mathbf G$ be an affine group scheme of finite type over $\mathbb R$.
Equip its original group of real points $G=\mathbf G(\mathbb R)$ with
the topology defined by evaluation of global regular functions.

**Theorem.** There exist a nonnegative integer $n$ and a continuous
injective group homomorphism $R:G\to\operatorname{GL}_n(\mathbb R)$.
More precisely, any closed immersion of real group schemes
$\mathbf G\to\operatorname{GL}_n$ induces such a homomorphism on the
original real-point groups, with the standard matrix topology on the target.

**Proof.** The algebraic embedding theorem gives the required closed
immersion. Its map on real points preserves multiplication by functoriality
of the group of points, and is injective because a closed immersion is a
monomorphism. Each matrix entry is the evaluation of the corresponding
pulled-back coordinate function, and is therefore continuous. The matrix
entries of the inverse are continuous because the homomorphism preserves
inversion and inversion is continuous on the original real-point group.
The topology on the matrix unit group is induced by its value and inverse,
so the homomorphism is continuous. $\square$

**Source in ABPTV.** This supplies standard algebraic background for the
integration paragraph following (4.3), p. 710, of
[ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3). It is not a separately
numbered ABPTV assertion.
