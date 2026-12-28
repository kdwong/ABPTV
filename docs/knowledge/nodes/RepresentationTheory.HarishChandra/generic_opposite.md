---
id: harish_chandra.generic_opposite
title: Generic existence of a nonzero opposite intertwiner
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.formal_opposite
- harish_chandra.formal_generic
- harish_chandra.countable_span
- harish_chandra.affine_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.GenericOpposite
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.affine_line
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.generic_opposite
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.generic_opposite_of_countable
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic existence of a nonzero opposite intertwiner

**Theorem.** Let two opposite parabolic splittings in a reductive
pair have the same reductive Levi. Suppose their normalized
inductions of a nonzero admissible Levi module have a common
compact realization on the line $`\nu_z`$ with regular direction.
Suppose one member of the first family is finitely generated.
Then outside a countable subset of the line there is a nonzero
intertwining map between the two corresponding inductions.

The assertion also holds if finite generation at a point
is replaced by the existence of a countable spanning set
for the common compact space. Finite generation implies
this condition by taking words in a finite Lie algebra basis.

**Proof.** The normalized differential is affine in the parameter
by the infinitesimal Iwasawa sum. Compact evaluation gives
admissibility. One finitely generated realization gives a
countable spanning set. The formal intertwiner with constant
coefficient the identity specializes by the theorem on
ordinary parameters. $`\square`$
