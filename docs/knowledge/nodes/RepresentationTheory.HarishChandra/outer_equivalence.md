---
id: harish_chandra.outer_equivalence
title: Inducing an injective inner operator on a common compact space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_induced_map
- harish_chandra.simple_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.OuterEquivalence
  declarations:
  - Langlands.HarishChandra.Parabolic.outer_equivalence
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Inducing an injective inner operator on a common compact space

**Proposition.** Suppose two inductions from the same parabolic have the same outer twist, the same compact module for the inducing data and the same admissible compact realization. An injective morphism between the two inducing modules induces an equivalence on the common outer space.

**Proof.** In the section realization the map is given by applying the inner operator pointwise. It intertwines the Lie actions by the parabolic evaluation identities. The compact translates of the outer evaluation separate vectors, so injectivity is preserved. An injective compact endomorphism of an admissible rational module is surjective, since it is bijective on each finite-dimensional isotypic component. $`\square`$
