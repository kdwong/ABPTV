---
id: unitary_shimura.real_points_smooth_closed_embedding
title: Lie structures and closed embeddings on real points
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- affine_group_schemes.real_points_topology
- affine_group_schemes.real_points_closed_immersion
source:
  spans:
  - artifact: milne-lie-algebraic-groups-2013
    locator: Chapter III, Theorem 2.1, p. 158
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsAtlas
  declarations:
  - Langlands.RealCoveringGroups.realPoints_lieGroup
  - Langlands.RealCoveringGroups.contMDiff_realPointsMap
  - Langlands.RealCoveringGroups.realPointsMap_smoothClosedEmbedding
---

# Lie structures and closed embeddings on real points

**Proposition.** Let $`\mathbf H`$ be a smooth affine algebraic group over $`\mathbb R`$. Its real points $`H=\mathbf H(\mathbb R)`$, with the topology induced by evaluation of all global regular functions, have their canonical finite-dimensional real Lie group structure without boundary. A homomorphism of smooth affine real algebraic groups induces a smooth homomorphism on real points. If the homomorphism is a closed immersion, the induced homomorphism is a smooth closed embedding.

**Proof.** At the identity of $`H`$, a standard étale presentation of a smooth affine neighbourhood and the real analytic implicit function theorem give an open chart in real affine space. Its coordinates are quotients of regular functions with nonvanishing denominator, and regular functions are analytic in its inverse chart. Translate this chart to every point by left multiplication. Evaluation of a regular function on a product is a finite sum of products of evaluations on the two factors, by comultiplication on the coordinate algebra. Evaluation after inversion is evaluation of the pullback regular function. These identities and the chart formulas prove analyticity of the transitions, multiplication, and inversion. Evaluation of a regular function after an algebraic homomorphism is evaluation of its pullback, which proves smoothness of the induced homomorphism. The Lie structure is unique because a continuous homomorphism between finite-dimensional real Lie groups is smooth, applied to the identity in both directions.

Suppose that $`f\colon\mathbf H\to\mathbf J`$ is a closed immersion. The original map on real points is a closed topological embedding. Its pullback on global regular functions is surjective, since both groups are affine. If an ordinary tangent vector at the identity of $`H`$ is annihilated by the differential of $`f`$, then the chain rule shows that it annihilates every pulled-back regular function. Hence it annihilates all global regular functions on $`\mathbf H`$. The quotient formulas for the chart coordinates imply that it also annihilates every coordinate at the identity, so it is zero. Translation and the homomorphism property give injectivity of the differential at every point. The induced map is therefore a smooth closed embedding. This completes the proof. $`\square`$
