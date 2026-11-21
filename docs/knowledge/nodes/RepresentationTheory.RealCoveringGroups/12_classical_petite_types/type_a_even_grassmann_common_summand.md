---
id: unitary_shimura.type_a_even_grassmann_common_summand
title: Comparison by a common connected summand
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_even_grassmann_restriction_cases
- unitary_shimura.type_a_even_paired_highest_weight_uniqueness
- unitary_shimura.orthogonal_fixed_reflection_extension
- unitary_shimura.orthogonal_disjoint_reflection_extension
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannCommonSummand
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannOrthogonalEquiv_of_common_summand
verification:
  alignment: pending
---

# Comparison by a common connected summand

**Proposition.** Let $V$ and $V'$ be irreducible finite-dimensional
complex representations of $\mathrm O(2r)$, with $r\geq1$, each
occurring in a canonical real Grassmannian and with smooth special
orthogonal restriction. If the two restrictions contain an isomorphic
irreducible special orthogonal summand, then $V$ and $V'$ are equivalent.

**Proof.** Fix injective intertwiners from the common connected type
into both restrictions. The two associated canonical highest weights
of that type agree, and their highest-weight vectors span the same
line. If the final coordinate vanishes, both connected inclusions
are surjective and the reflections fix the images of a common nonzero
highest-weight vector. The fixed-vector extension comparison gives
the orthogonal equivalence. Otherwise the two inclusions have
disjoint reflected images. Apply the disjoint-pair extension
comparison over the same determinant kernel. $\square$
