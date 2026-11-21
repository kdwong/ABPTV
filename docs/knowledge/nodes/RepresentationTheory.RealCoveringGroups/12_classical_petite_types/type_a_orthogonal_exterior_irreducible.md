---
id: unitary_shimura.type_a_orthogonal_exterior_irreducible
title: Irreducibility of the orthogonal exterior orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_exterior_restriction
- unitary_shimura.orthogonal_reflected_irreducibility
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorIrreducible
  declarations:
  - Langlands.RealCoveringGroups.isIrreducible_typeAOrthogonalExteriorOrbit_of_lt
  - Langlands.RealCoveringGroups.isIrreducible_typeAOrthogonalExteriorOrbit_of_reflectedConnected
verification:
  alignment: pending
---

# Irreducibility of the orthogonal exterior orbit

**Proposition.** Let $x$ be the tensor square of an exterior product of $q$ disjoint paired coordinate vectors in a real coordinate space of dimension $n$, with complex coefficients. If $2q<n$ and the special orthogonal orbit of $x$ spans an irreducible representation, then the orthogonal orbit span is irreducible. More generally, for any tensor $x$ in the exterior tensor square, if the connected orbit spans of $x$ and of its coordinate reflection are irreducible and inequivalent, then the orthogonal orbit span is irreducible.

**Proof.** Below half the dimension the orthogonal span equals the connected span. For the second assertion the orthogonal span is the sum of the two connected spans. Their intersection is zero by simplicity and inequivalence. Conjugation by the reflection preserves the special orthogonal group, so the reflection exchanges the connected spans. Apply the irreducibility criterion for exchanged summands. $\square$
