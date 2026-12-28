---
id: unitary_shimura.monoform_standard_modules
title: Standard operators from monoformness of the contragredient induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.dualizing_transport
- harish_chandra.wall_generation
- harish_chandra.head_galleries
- unitary_shimura.weyl_products
- unitary_shimura.chamber_intervals
- unitary_shimura.complex_walls
- unitary_shimura.weyl_chambers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MonoformStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.monoform_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Standard operators from monoformness of the contragredient induction

**Theorem.** Assume the parabolic geometry, the algebraic dualizing
hypotheses and the chamber conditions of §24.8. Let $`E`$ be irreducible
and admissible. Suppose $`V=I_P(E,\nu)`$ and
$`D=I_P(E^\vee,-\nu)`$ are finitely generated and $`D`$ is monoform.
Then there is a simultaneous rational normalization of the standard
operators regular and nonzero on increasing chamber intervals at
the given parameter. Their products agree for every admissible
length-additive Weyl factorization. The long operator spans the
space of homomorphisms from $`V`$ to $`I_{\bar P}(E,\nu)`$ and has
greatest proper kernel and least nonzero image. Its image is an
irreducible Harish–Chandra module, canonically isomorphic to each
simple quotient with its quotient map.

**Proof.** Restricted duality and the dualizing automorphism give
a homomorphism with the asserted extremal properties by
[[node:harish_chandra.dualizing_transport]]. Finite generation
for the inner wall inductions follows from
[[node:harish_chandra.wall_generation]]. Apply
[[node:harish_chandra.head_galleries]] and then
[[node:unitary_shimura.weyl_products]]. $`\square`$
