---
id: harish_chandra.differentiating_actions
title: Differentials of smooth representations
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.OpenSubgroupLieStructure
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.RepresentationExponential
  declarations:
  - Langlands.RealCoveringGroups.openSubgroupChartedSpace
  - Langlands.RealCoveringGroups.complexContinuousEndLieEquiv
  - Langlands.RealCoveringGroups.smoothRepresentationLieHom
---

# Differentials of smooth representations

The differential of a smooth representation is its tangent map at the identity, with the tangent space of the group of invertible operators identified with the algebra of endomorphisms. An open subgroup inherits its charts from the ambient group.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.linear_rank_one_integration|Integration of rank-one Lie homomorphisms into a linear Lie group]]
- [[node:unitary_shimura.smooth_cover_product_factors|Smooth product factors on a covering group]]
