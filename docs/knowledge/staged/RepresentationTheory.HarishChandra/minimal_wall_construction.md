---
id: harish_chandra.minimal_wall_construction
title: Minimal wall identities from the parabolic geometry
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.minimal_wall_levi
- harish_chandra.minimal_wall
- harish_chandra.wall_levi_stage
- harish_chandra.half_trace_change
- harish_chandra.minimal_transverse
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallConstruction
  declarations:
  - Langlands.HarishChandra.Parabolic.MinimalWallLevi.minimal_wall
---

# Minimal wall identities from the parabolic geometry

**Theorem.** Assume $`\mathfrak g`$ is reductive and all split elements $`Z_y`$ are derived. The geometric choices for a minimal wall Levi give all of the minimal wall identities for the simple reflection, including the full family of transverse inducing characters.

**Proof.** The source half trace kills every bracket, hence the radical by the grading hypothesis. Transport the half trace by the given isomorphism of the parabolic algebras. This proves its vanishing on the target radical and its prescribed value at the reflected split element. Use the inclusion of the split summand for the split family and take the zero base character. The wall induction theorem gives the two character factorizations. Nondegeneracy of the Killing form on the split summand and the proposition on transverse lines give the final character assertion. $`\square`$
