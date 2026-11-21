---
id: unitary_shimura.type_a_orthogonal_grassmann_multiplicity
title: Multiplicity one for orthogonal Grassmannian types
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_grassmann_restriction
- unitary_shimura.type_a_even_grassmann_matrix_highest_weight
- unitary_shimura.type_a_odd_grassmann_evaluation
- unitary_shimura.type_a_odd_grassmann_orthogonal_types
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannMultiplicity
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannIntertwiner_scalar
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannIntertwiner_scalar
verification:
  alignment: pending
---

# Multiplicity one for orthogonal Grassmannian types

**Proposition.** Let $V$ be a finite-dimensional irreducible complex representation of $\mathrm O(n)$ with smooth special orthogonal restriction. For the right translation representation $P_q$ on the real Grassmannian functions of degree $q$, every intertwiner from $V$ to $P_q$ is a scalar multiple of any fixed nonzero intertwiner from $V$ to $P_q$.

**Proof.** Choose an irreducible special orthogonal summand $W$ of $V$ and let $j:W\to V$ be its inclusion. In odd dimension the restriction is already irreducible. Composition with $j$ followed by restriction of the quotient functions to the special orthogonal group is injective on the orthogonal intertwining space. Indeed, restriction of the quotient functions is injective, and a map vanishing on $j(W)$ has nonzero kernel, so it is zero. In both parities, identity evaluation at a canonical paired highest-weight vector in $W$ determines the restricted intertwiner. Hence evaluation at its image under $j$ determines the original map. Since the fixed nonzero map has nonzero evaluation there, every other map is a scalar multiple. $\square$
