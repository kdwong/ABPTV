---
id: unitary_shimura.chamber_weights
title: The ordinary weight hypotheses in a Cartan chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_chamber
- harish_chandra.inner_group_centre
- harish_chandra.cartan_weight_span
- harish_chandra.minimal_weight_sign
- unitary_shimura.compatible_cartans
- unitary_shimura.chamber_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberWeights
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.central_action
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.coroots
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.weights
---

# The ordinary weight hypotheses in a Cartan chamber

**Proposition.** In a Cartan chamber the adjoint action on the
semisimple ideal fixes the enveloping centre, and the simple
complex coroots project to nonnegative combinations of simple
restricted coroots modulo the compact algebra. For a central
parabolic grading, the minimal nilradical has a finite
spanning family of simultaneous split weight vectors of
nonnegative degree.

**Proof.** Apply the theorem on the inner group and the
proposition on compatible Cartans. For the latter the
representatives and orthogonality are supplied by the
minimal wall Levis. The Cartan refinement gives a basis of
simultaneous eigenvectors of the split directions. Each such
nonzero eigenvector has nonnegative degree by the lemma
on the minimal weight sign. $`\square`$
