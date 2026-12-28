---
id: harish_chandra.finite_wall
title: Finite generation of the inner induction at a wall
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_stage
- harish_chandra.wall_induction
- harish_chandra.finite_inducing
- harish_chandra.finite_generation_equiv
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.FiniteWall
  declarations:
  - Langlands.HarishChandra.Parabolic.WallStage.at_finite_source
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation of the inner induction at a wall

**Proposition.** Suppose two parabolic splittings and the twists factor through a wall Levi. If the direct source in its compact realization is finitely generated under $`\mathfrak g`$ at $`x`$, then the inner source at $`L(x)`$ is finitely generated under the Lie algebra of the wall Levi. In particular the full hypothesis for constructing the adjacent operator holds.

**Proof.** Apply the factorization in stages to the compact realization of the inner induction. Evaluation for the outer parabolic is surjective, and finite generation descends to its inducing representation. Transport that conclusion by the equivalence with the inner normalized induction. $`\square`$
