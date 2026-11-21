---
id: unitary_shimura.type_a_compact_cayley_atlas
title: The Cayley atlas on the compact subgroup of the special linear group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.special_orthogonal_cayley_chart
- unitary_shimura.type_a_compact_weyl
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyAtlas
  declarations:
  - Langlands.RealCoveringGroups.specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup
  - Langlands.RealCoveringGroups.typeACompactCayleyChartedSpace
  - Langlands.RealCoveringGroups.typeACompactCayleyLieGroup
  - Langlands.RealCoveringGroups.compactSpace_typeACompactCayley
  - Langlands.RealCoveringGroups.contMDiff_typeACompactCayley_to_specialOrthogonal
  - Langlands.RealCoveringGroups.contMDiff_specialOrthogonal_to_typeACompactCayley
verification:
  alignment: pending
---

# The Cayley atlas on the compact subgroup of the special linear group

Let $J$ be a finite coordinate set and let $K$ be the subgroup of
$\operatorname{SL}(\mathbb R^J)$ consisting of orthogonal matrices.
Write $u\colon\operatorname{SO}(\mathbb R^J)\to K$ for the canonical
matrix isomorphism. Endow both groups with their matrix topologies.

**Proposition.** The group $K$ is compact. Pullback of the Cayley atlas
along $u^{-1}$ gives $K$ a Lie group structure for which $u$ and
$u^{-1}$ are smooth.

**Proof.** Both homomorphisms preserve all matrix entries. Since both
topologies are induced by the matrix entries, $u$ is a homeomorphism.
Compactness follows from compactness of $\operatorname{SO}(\mathbb R^J)$.
The pullback of the Cayley atlas along the homeomorphism makes $u^{-1}$
a bijective local diffeomorphism. Its inverse $u$ is therefore smooth.
Multiplication and inversion on $K$ are smooth by transport along this
group isomorphism. $\square$
