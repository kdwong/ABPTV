---
id: harish_chandra.wall_nonzero
title: Nonvanishing of a product at the standard parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.coefficient_factor
- harish_chandra.wall_primitive
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallNonzero
  declarations:
  - Langlands.HarishChandra.IsWallProduct.nonzero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonvanishing of a product at the standard parameter

**Theorem.** Suppose two polynomial families have the same countably spanned admissible compact representation. Assume their Hom space at $`x`$ is spanned by a simultaneous intertwiner with greatest proper kernel and least nonzero image. Every product in distinct normalized wall coordinates which intertwines the two families generically is nonzero at $`x`$.

**Proof.** A zero would give a common vanishing factor by the coefficient ratio theorem. The preceding proposition precludes such a factor. The compact space is nonzero since the kernel is proper. $`\square`$
