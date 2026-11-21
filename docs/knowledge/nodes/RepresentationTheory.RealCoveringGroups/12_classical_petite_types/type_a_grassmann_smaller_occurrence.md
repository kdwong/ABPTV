---
id: unitary_shimura.type_a_grassmann_smaller_occurrence
title: Occurrence in real Grassmannians of smaller dimension
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_paired_compact_equivalence
- unitary_shimura.type_a_orthogonal_grassmann_highest_weights
- unitary_shimura.type_a_grassmann_highest_weight_occurrence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannWeight_with_smallerOccurrence
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannWeight_with_smallerOccurrence
verification:
  alignment: pending
---

# Occurrence in real Grassmannians of smaller dimension

**Proposition.** In dimension $2r$ or $2r+1$, suppose that a
smooth irreducible special orthogonal type occurs in the functions
on the canonical real Grassmannian of $q$-planes, where $0\le q\le r$.
The type has an even dominant highest weight $m$ vanishing after
the $q$th coordinate. If $0\le q'\le r$ and $m$ vanishes after
the $q'$th coordinate, the same special orthogonal type occurs in
the smooth compact-finite functions on the Grassmannian of $q'$-planes.

**Proof.** Apply the necessary conditions to the original
intertwiner and the existence theorem to $m$ in dimension $q'$.
Both paired comparisons send the same imaginary tangents of the
ordered real coordinate-plane rotations to the diagonal generators.
Indeed, these tangents depend only on the ordered endpoints of the
planes. The connected highest-weight equivalence identifies the
new type with the original one. Compose the equivalence with the
new occurrence map. $\square$
