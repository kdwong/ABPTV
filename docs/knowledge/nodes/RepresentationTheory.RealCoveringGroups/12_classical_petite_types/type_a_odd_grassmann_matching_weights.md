---
id: unitary_shimura.type_a_odd_grassmann_matching_weights
title: Matching weights in odd orthogonal Grassmannians
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_odd_grassmann_orthogonal_types
- unitary_shimura.orthogonal_paired_compact_equivalence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddGrassmannWeightProfile
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannOrthogonalEquiv_of_matching_weights
verification:
  alignment: pending
---

# Matching weights in odd orthogonal Grassmannians

**Proposition.** Let $U$ and $V$ be smooth, finite-dimensional irreducible representations of $\operatorname O(2r+1)$ occurring in the Grassmannian functions for two coordinate blocks. Suppose that the restrictions of $U$ and $V$ to $\operatorname{SO}(2r+1)$ have the same highest weight in the ordered paired coordinates. Then $U$ and $V$ are equivalent as orthogonal representations.

**Proof.** Each restriction is irreducible. The ordered endpoints determine each rotation generator, so the two paired realizations use the same generators. The two connected representations are equivalent by the paired highest-weight comparison. The equivalence intertwines the full orthogonal group because the central element $-I$ acts trivially on each representation. $\square$
