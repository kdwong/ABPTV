---
id: unitary_shimura.cartan_chamber
title: Cartan and Iwasawa decompositions in one orientation
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_presentation
- harish_chandra.iwasawa_grading
- harish_chandra.compact_form
- harish_chandra.compact_real_form
- harish_chandra.minimal_wall_levi
- harish_chandra.cartan_refinement
- harish_chandra.inner_group
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Cartan and Iwasawa decompositions in one orientation

**Definition.** A Cartan chamber for a standard parabolic consists
of a [[node:unitary_shimura.cartan_presentation|Cartan presentation]]
together with a function $`\rho`$ on the complexified split
coordinates and, for every simple restricted reflection, the
existence of a [[node:harish_chandra.minimal_wall_levi|minimal wall Levi]]
with this same initial half trace $`\rho`$ and the prescribed
action of the reflection. The representative condition of the
presentation already follows from the representative in each
minimal wall Levi.
