---
id: unitary_shimura.minimal_chamber_walls
title: All simple reflection identities in a Cartan chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_chamber
- harish_chandra.minimal_wall_construction
- harish_chandra.grading_stabilizer
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MinimalChamberWalls
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.minimal_walls
---

# All simple reflection identities in a Cartan chamber

**Corollary.** For every simple restricted root the parabolic geometry of a Cartan chamber gives the family of minimal inducing characters required in the reflection theorem.

**Proof.** The split elements belong to the image of the semisimple summand and therefore to the derived algebra. Apply the construction of minimal wall identities separately at every simple wall. $`\square`$
