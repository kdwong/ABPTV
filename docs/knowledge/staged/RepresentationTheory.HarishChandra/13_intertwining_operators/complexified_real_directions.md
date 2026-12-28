---
id: unitary_shimura.complexified_real_directions
title: Real directions of the complexified pair
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_pair_real_form
- harish_chandra.real_directions_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedRealDirections
  declarations:
  - Langlands.RealCoveringGroups.ComplexifiedPair.real_directions
---

# Real directions of the complexified pair

**Proposition.** For the complexified pair of a Lie group and its compact subgroup, choose a finite real spanning family $`(Y_j)`$ of the compact Lie algebra. Then the corresponding complex directions span the compact Lie algebra of the algebraic pair, their images in the ambient Lie algebra are real, and the adjoint action of the compact real form preserves the real ambient Lie algebra.

**Proof.** The real span of the $`Y_j`$ gives the full real compact Lie algebra. Extending scalars and applying the chosen isomorphism with the compact Lie algebra of the pair gives the first assertion. Each image is $`1\otimes di(Y_j)`$ by compatibility of the embedding. The group action is the scalar extension of the real adjoint action. $`\square`$
