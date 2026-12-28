---
id: unitary_shimura.induction_at_walls
title: Normalized factors along every relative wall
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_induction
- unitary_shimura.chamber_intervals
- harish_chandra.wall_generation
- harish_chandra.wall_factor
- harish_chandra.standard_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.InductionAtWalls
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.induction_at_walls
---

# Normalized factors along every relative wall

**Theorem.** Fix the relative parabolics of an initial Cartan
chamber and an irreducible admissible inducing module. Suppose the
family of inducing characters is affine and the compact realizations
share the usual evaluation. Fix a simultaneous standard normalization
at a parameter $`o`$ in direction $`w`$. Assume that the wall
coordinates have value one at $`w`$ and that the parabolics at
each adjacent pair are obtained by induction in stages through
the corresponding wall Levi. Then every intermediate induction
at $`o`$ is a Harish-Chandra module. For every increasing adjacent
pair the normalized operator is induced from a nonzero regular
opposite line value in the wall Levi. This holds for each chosen
realization in stages of that pair.

**Proof.** The Cartan chamber gives finite generation of the first
induction and of the induction from its contragredient data. The
interval property gives an adjacent path from the first chamber
to every other chamber. Apply the finite generation theorem along
the walls and use admissibility of compact induction. At each
adjacency the normalized operator spans the line of regular
specializations. The preceding induction theorem applies to the
given realization in stages and yields the assertion. $`\square`$
