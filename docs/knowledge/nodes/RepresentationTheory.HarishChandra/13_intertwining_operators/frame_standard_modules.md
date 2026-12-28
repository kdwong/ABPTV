---
id: unitary_shimura.frame_standard_modules
title: Standard intertwining operators for arbitrary tempered Levi modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.frame_long
- harish_chandra.wall_generation
- harish_chandra.head_galleries
- unitary_shimura.complex_walls
- unitary_shimura.chamber_intervals
- unitary_shimura.weyl_products
- unitary_shimura.weyl_chambers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.FrameStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.frame_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Standard intertwining operators for arbitrary tempered Levi modules

**Theorem.** Let $`E`$ be an irreducible admissible Levi module.
Assume the two ordinary tempered inequalities, Cartan chambers
and opposite frames of [[node:unitary_shimura.frame_long]].
Suppose we have compatible opposite splittings for the relative
chambers, affine twists containing the grading line, wall equations
extending the restricted wall forms, and the induction in stages
of [[node:harish_chandra.wall_generation]] for adjacent chambers.
Let $`P,\bar P`$ be the initial and final chambers.

There is a coherent system of standard intertwining operators
$`D_{Q|P}`$ on the algebraic compact realizations at the specified
parameter. Each increasing interval has a nonzero regular value.
Every length-additive Weyl factorization with admissible intermediate
parabolics gives the exact product of the corresponding operators.
For $`T=D_{\bar P|P}`$ the kernel contains every proper submodule and
is proper. Its image lies in every nonzero submodule of the opposite
induction and is an irreducible Harish-Chandra module. The source
is a Harish-Chandra module, all maps to the opposite are unique
scalar multiples of $`T`$, and every simple quotient map factors
through the map onto the image by a unique isomorphism.

**Proof.** Apply [[node:unitary_shimura.frame_long]] at the ends
of the chamber interval. The two finite generation statements
supply the induced wall operators by [[node:harish_chandra.wall_generation]].
Extend the wall equations by [[node:unitary_shimura.complex_walls]].
The gallery criterion [[node:unitary_shimura.chamber_intervals]]
and [[node:harish_chandra.head_galleries]] give the normalized
system and the universal property. The assertion for Weyl factors
follows from [[node:unitary_shimura.weyl_chambers]] and
[[node:unitary_shimura.weyl_products]]. $`\square`$
