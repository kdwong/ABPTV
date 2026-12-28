---
id: harish_chandra.opposite_specialization
title: Existence and uniqueness on a line through any parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.killing_direction
- harish_chandra.generic_semisimple
- harish_chandra.generic_opposite
- harish_chandra.family_specialization
- harish_chandra.line_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OppositeSpecialization
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.opposite_specialization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence and uniqueness on a line through any parameter

**Theorem.** Take two opposite compact inductions of an irreducible
admissible Levi module along an affine character line in the Killing
direction of the grading. Assume the direction vanishes on the compact
algebra and generates the regular functions on the compact quotient
by its orbit coordinates. If the source is finitely generated at
$`x`$, their regular specializations of generic intertwiners at $`x`$ form
a one-dimensional space.

**Proof.** The grading is semisimple and the Killing direction is
regular. Generic simplicity applies to each induction. Generic
existence for opposite splittings gives nonzero intertwiners outside
a countable set. Exclude also $`x`$ and the parameters with nonsimple
source, then apply the specialization theorem to obtain a nonzero
regular value. Proportionality on the intersection of two such sets
gives uniqueness of the resulting line. Constant multiples preserve
regularity. $`\square`$
