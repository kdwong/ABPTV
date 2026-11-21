---
id: unitary_shimura.type_a_orthogonal_cayley_lie_group
title: Lie group structure on the orthogonal Cayley atlas
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.special_orthogonal_cayley_chart
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
  declarations:
  - Langlands.RealCoveringGroups.contMDiff_into_typeAOrthogonalCayley_iff
  - Langlands.RealCoveringGroups.lieGroup_typeAOrthogonal
  - Langlands.RealCoveringGroups.contMDiff_typeASpecialOrthogonal_inclusion
verification:
  alignment: pending
---

# Lie group structure on the orthogonal Cayley atlas

**Proposition.** Give the real orthogonal matrix group the atlas obtained by translating each determinant coset to the special orthogonal group and using the Cayley atlas there. A map from a smooth real manifold into the orthogonal group is smooth if and only if its matrix coefficients are smooth. For this atlas the orthogonal group is a Lie group, and the standard inclusion of the special orthogonal group is smooth.

**Proof.** Matrix evaluation is smooth for the orthogonal atlas. Conversely, smooth matrix coefficients imply continuity into the orthogonal matrix group. Near a point of the domain the determinant coset is therefore constant. Multiplying on the left by the inverse of its chosen representative gives a map into the special orthogonal group with smooth matrix entries near the point. By the Cayley criterion at that point the translated map is smooth, and the defining pullback of the orthogonal atlas gives smoothness of the original map. Matrix multiplication and inversion on the general linear group are smooth and preserve the orthogonal subgroup. The criterion proves smoothness of both orthogonal group operations. Applying it to the inclusion of the special orthogonal group proves the final assertion. $\square$
