---
id: harish_chandra.wall_stage
title: Geometric factorization at a wall
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_stage
- harish_chandra.grading_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallStage
  declarations:
  - Langlands.HarishChandra.Parabolic.WallStage
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Geometric factorization at a wall

**Definition.** For adjacent splittings $`U,U'`$ with the same Levi embedding and a wall form $`L`$, a factorization through a wall Levi consists of a larger Levi, an outer splitting $`A`$, two opposite inner splittings $`B,B'`$ and a grading for them. For characters $`\eta(z),\mu(t)`$ with the required compact invariance and vanishing, the triple $`(U,A,B)`$ and the triple $`(U',A,B')`$ both satisfy the parabolic induction in stages identities, with twist $`\eta(z)`$ outside and $`\mu(Lz)`$ inside. The inner line has the prescribed grading direction. This definition involves no inducing module or distinguished parameter.
