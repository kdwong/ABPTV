---
id: affine_group_schemes.real_points_closed_immersion
title: Closed immersions on actual real points
kind: theorem
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.real_points_topology
- affine_group_schemes.closed_normal_subgroups
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Are the point sets and topologies the existing ones, without a separately
    supplied Euclidean realization?
  verdict: Use actual real points of affine real group schemes and their regular-function
    topology. The closed immersion need not preserve group operations for the topological
    assertion.
tags:
- real-points
- closed-immersions
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
  declarations:
  - Langlands.AlgebraicGeometry.realPoints_mem_range_iff_vanish
  - Langlands.AlgebraicGeometry.isClosed_range_realPoints_closedImmersion
  - Langlands.AlgebraicGeometry.isEmbedding_realPoints_closedImmersion
  - Langlands.AlgebraicGeometry.isClosedEmbedding_realPoints_closedImmersion
  - Langlands.AlgebraicGeometry.isClosed_subgroupSchemeRealPoints
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701, and Definition 4.1, pp. 709-710
---

# Closed immersions on actual real points

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701, and [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710. This is standard algebraic background for the passage from algebraic subgroups to closed subgroups of real points used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $`X`$ and $`Y`$ be group schemes over $`\mathbb R`$ with $`Y`$ affine, and let
$`i:X\to Y`$ be a closed immersion over $`\mathbb R`$. Equip their actual
real-point sets with the
[[node:affine_group_schemes.real_points_topology|regular-function topology]].
The morphism $`i`$ need not preserve the group operations.
Its source $`X`$ is affine because $`i`$ is a closed immersion into $`Y`$.

**Theorem.** The map $`i(\mathbb R):X(\mathbb R)\to Y(\mathbb R)`$ is a
closed embedding. Its image consists exactly of the points on which every
element of $`\ker(i^*)`$ vanishes, where

$$
i^*:\Gamma(Y,\mathcal O_Y)\longrightarrow\Gamma(X,\mathcal O_X)
$$

is pullback on global regular functions.
In particular, the actual point subgroup of every
[[node:affine_group_schemes.closed_normal_subgroups|closed subgroup scheme]]
of an affine real group scheme is closed in its real-point group.

**Proof.** A closed immersion into an affine scheme has affine source and
induces a surjective map on global sections. An algebra homomorphism from
$`\Gamma(Y,\mathcal O_Y)`$ to $`\mathbb R`$ factors through that surjection
if and only if it vanishes on its kernel. The affine spectrum equivalence
identifies precisely these factorizations with real points of $`X`$.
Consequently the image is the common zero locus of the stated kernel and
is closed, since evaluation of each regular function is continuous.
Surjectivity of $`i^*`$ also shows that every regular-function evaluation
on $`X(\mathbb R)`$ is pulled back from one on $`Y(\mathbb R)`$, so the
topology on $`X(\mathbb R)`$ is the induced topology. The affine
equivalence gives injectivity, proving the closed-embedding assertion.
$`\square`$
