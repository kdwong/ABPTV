---
id: harish_chandra.frame_exponents
title: Opposite comparison for every submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.frame_boundary
- harish_chandra.submodule_lie_generation
- harish_chandra.quotient_lie_generation
- harish_chandra.dual_restriction
- harish_chandra.opposite_exponents
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FrameExponents
  declarations:
  - Langlands.HarishChandra.Jacquet.opposite_exponents_of_frames
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite comparison for every submodule

**Theorem.** Assume the geometric regular grading conditions for the positive perturbations of a face. Suppose $`V`$ is finitely generated over the first minimal radical and $`V^\vee`$ over the opposite one. For every submodule $`C\subset V`$, each ordinary exponent $`\chi`$ of $`C`$ for the first grading yields an exponent $`\chi-t`$, $`t\ge0`$, of $`V^\vee/C^\perp`$ for the opposite grading. The same result holds with any spanning families of the two radicals.

**Proof.** The enveloping algebra of the first radical is Noetherian, so $`C`$ is finitely generated over it. The compact finite dual $`C^\vee`$ is the image of $`V^\vee`$ by restriction, hence finitely generated over the second radical. The first coinvariants are finite dimensional. Apply the boundary comparison to $`C`$ and pull back the resulting form by restriction. Its kernel contains the annihilator of $`C`$. Changing the spanning sets preserves all powers of the radicals. $`\square`$
