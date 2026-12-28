---
id: harish_chandra.compact_chains
title: Finite length in the compact realization of the source
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.joint_chains
- harish_chandra.finite_generation_equiv
- harish_chandra.comparison_induction
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CompactChains
  declarations:
  - Langlands.HarishChandra.artinian_of_equiv
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.chains
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite length in the compact realization of the source

**Proposition.** Suppose $`E`$ is admissible and the normalized parabolic twist is compatible with the compact action. If the canonical inductions $`I_P(E,\nu)`$ and $`I_P(E^\vee,-\nu)`$ are finitely generated over $`U(\mathfrak g)`$, every compact realization of the first has finite length.

**Proof.** The compact evaluation comparison identifies the realization with the canonical induction. This transfers finite generation and hence the ascending chain condition. The contragredient equivalence identifies the second canonical induction with the restricted dual of the first. Apply the descending chain condition for a module with finitely generated restricted dual and transport it by the first isomorphism. An equivalence carries a strict submodule inclusion to a strict inclusion by injectivity. $`\square`$
