---
id: unitary_shimura.type_a_even_grassmann_matching_profiles
title: Orthogonal equivalence from matching even Grassmannian weight profiles
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_even_grassmann_common_summand
- unitary_shimura.type_a_even_reflected_connected_summand
- unitary_shimura.orthogonal_paired_compact_equivalence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannWeightProfile
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannOrthogonalEquiv_of_matching_profiles
verification:
  alignment: pending
---

# Orthogonal equivalence from matching even Grassmannian weight profiles

**Proposition.** Let $V$ and $V'$ be irreducible finite-dimensional
complex representations of $\mathrm O(2r)$ with smooth special
orthogonal restrictions, each occurring in a canonical real
Grassmannian. Choose canonical paired highest weights of irreducible
connected summands. If they agree in their first $r-1$ coordinates
and agree in absolute value in the final coordinate, then $V$ and
$V'$ are equivalent as orthogonal representations.

**Proof.** When the final coordinates agree, the connected
summands are equivalent by highest-weight comparison. When the
coordinates are opposite, replace the second connected summand
by its reflected image. This replaces only the final coordinate
by its negative. In either case the connected summands have
the same highest weight in compatible coordinates. Apply the
common-summand comparison. $\square$
