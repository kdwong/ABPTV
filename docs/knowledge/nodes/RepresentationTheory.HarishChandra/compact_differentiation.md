---
id: harish_chandra.compact_differentiation
title: Infinitesimal compact actions on a finite submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_differential
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferentiation
  declarations:
  - Langlands.HarishChandra.Casimir.finite_rational
  - Langlands.HarishChandra.Casimir.differential_submodule
  - Langlands.HarishChandra.Casimir.restricted_differential
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal compact actions on a finite submodule

**Lemma.** Let $`U`$ be a finite-dimensional submodule of a rational $`K`$-module. Then $`U`$ is rational and the inclusion intertwines its differential with that on the ambient module. For an algebraic pair module and $`z\in\mathrm{Lie}K`$ the differential on $`U`$ is consequently the restriction of the action of the image of $`z`$ in $`\mathfrak g`$.

**Proof.** Extend a form on $`U`$ linearly to the ambient space. The two resulting coefficient functions for $`v\in U`$ agree at all points, so the coordinate ring elements and their derivatives agree. Pairing against all ambient forms shows the equality for the inclusion. Use the compatibility axiom of a pair module for the last assertion. $`\square`$
