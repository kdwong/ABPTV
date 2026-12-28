---
id: unitary_shimura.standard_modules
title: Standard modules for arbitrary Levi subgroups and reduced Weyl products
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.complex_walls
- unitary_shimura.chamber_intervals
- unitary_shimura.weyl_products
- harish_chandra.ordinary_galleries
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Standard modules for arbitrary Levi subgroups and reduced Weyl products

**Theorem.** Fix a finite reduced crystallographic root system with base, a standard Levi subset and a positive parameter on the complementary simple coroots, zero on the Levi. Use the corresponding relative chambers. Suppose the following data and hypotheses are given.

1. There is a parabolic splitting for each chamber, with a common Levi pair, an opposite in the system for each chamber and opposite splittings at the two ends.
2. There is an irreducible admissible Levi module, a finite-dimensional affine family of compatible characters, and a grading line for the initial parabolic. The wall coordinates restrict to the normalized relative coroots, with the positive parameter mapping to the grading direction.
3. The initial induction is finitely generated. The ordinary exponent criterion holds at both ends, with the dual inducing datum at the opposite end. The grading element acts by a scalar on the Levi module.
4. For adjacent increasing pairs the parabolic splittings and characters decompose through a larger Levi as in the theorem on wall induction. The inner source is finitely generated.

Then the normalized inductions admit a common compact realization and a system of standard operators. For every length-additive Weyl product for which every partial product takes the Levi simple roots into the base, the corresponding operator is the composite through the partial products. The long operator spans the Hom space between the extreme modules and has greatest proper kernel and least nonzero image. Its image is an irreducible Harish-Chandra module canonically isomorphic to every simple quotient, compatibly with the respective quotient maps.

**Proof.** Construct the compact actions on regular compact sections. Restriction of the complex wall forms gives distinctness and common normalization. The relative chamber interval theorem provides chains. The ordinary exponent theorem for galleries therefore supplies a system with the asserted properties at the two ends. Length additivity makes the separating sets of the partial products increasing, so the simultaneous product identity gives the formula. $`\square`$
