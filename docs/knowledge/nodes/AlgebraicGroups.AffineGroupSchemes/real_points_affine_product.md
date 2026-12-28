---
id: affine_group_schemes.real_points_affine_product
title: Real points of an affine product
kind: theorem
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.real_points_topology
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.RealPointsProduct
  declarations:
  - Langlands.AlgebraicGeometry.continuous_realPoints_iff_of_isPullback
verification:
  alignment: pending
---

# Real points of an affine product

**Proposition.** Let $`G,H`$ be affine real group schemes, and let
$`P=G\times_{\mathbb R}H`$ with its two projections. Give the groups of
real points the topology defined by evaluation of global regular
functions. A map from a topological space into $`P(\mathbb R)`$ is
continuous if and only if both its compositions with the projections
are continuous.

**Proof.** The projections are continuous because evaluation after a
scheme morphism is evaluation of the pullback. Conversely, suppose both
compositions are continuous. The functions on $`P`$ whose evaluations
along the given map are continuous form a subring of $`\mathbb R[P]`$.
It contains the images of $`\mathbb R[G]`$ and $`\mathbb R[H]`$ under the
two pullbacks. These images generate the coordinate ring of the affine
product, so all evaluations along the given map are continuous.
$`\square`$
