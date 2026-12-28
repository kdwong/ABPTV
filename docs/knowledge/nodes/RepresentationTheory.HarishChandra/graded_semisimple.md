---
id: harish_chandra.graded_semisimple
title: Semisimplicity of a real parabolic grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.span_grading
  - Langlands.HarishChandra.Parabolic.Opposite.semisimple
  - Langlands.HarishChandra.Parabolic.Opposite.centralizer
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Semisimplicity of a real parabolic grading

**Lemma.** For opposite splittings let $`a`$ be their common grading
element. Its adjoint action is semisimple with kernel exactly the
embedded Levi algebra.

**Proof.** The Levi and the nonzero eigenspaces together span
the ambient Lie algebra by the definition of opposite splittings.
The Levi is killed by the adjoint action. The product of the
distinct linear factors for all eigenvalues kills each of the
spanning subspaces, hence annihilates the action. It is separable.
Finally the sum of the nonzero eigenspaces is disjoint from the
zero eigenspace, so the latter lies in the Levi. $`\square`$
