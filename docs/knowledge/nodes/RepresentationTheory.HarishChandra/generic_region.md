---
id: harish_chandra.generic_region
title: Generic simplicity and opposite morphisms on a parameter space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_along
- harish_chandra.parallel_lines
- harish_chandra.generic_induction
- harish_chandra.generic_opposite
- harish_chandra.grading_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericRegion
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.simple_region
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.opposite_region
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic simplicity and opposite morphisms on a parameter space

For an affine family of normalized inductions from an
irreducible admissible module, choose a grading direction. On every
parallel line generic simplicity holds off a countable
subset. For opposite inductions on the same compact space
a nonzero morphism exists off a countable subset on every
parallel line.

**Proof.** Regular compact sections of an irreducible inducing
module have a countable spanning set. Restrict both families to
each translate of the line. Apply the simplicity theorem and
the formal intertwiner theorem in their versions for a
countable spanning set. $`\square`$
