---
id: harish_chandra.wall_fixed_split
title: The compact group of a wall Levi fixes its split wall
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_levi
- harish_chandra.wall_pointwise
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallFixedSplit
  declarations:
  - Langlands.HarishChandra.Parabolic.WallLevi.fixed_wall
---

# The compact group of a wall Levi fixes its split wall

**Lemma.** Suppose $`M\subset L\subset G`$ realize a wall with parameter map $`D`$ and equation $`\alpha`$. Then $`K_L`$ fixes $`D(\ker\alpha)`$ pointwise in $`\mathfrak g`$.

**Proof.** Let $`z\in\ker\alpha`$. The fixed wall direction $`nD(z)-\alpha(z)nb`$ is precisely $`nD(z)`$. Apply the equivariant inclusion into $`\mathfrak g`$. $`\square`$
