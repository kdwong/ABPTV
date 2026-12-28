---
id: harish_chandra.standard_value
title: A prescribed long operator is regular in the whole parameter space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_head
- harish_chandra.generic_region
- harish_chandra.affine_induction
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardValue
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.standard_value
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A prescribed long operator is regular in the whole parameter space

For two opposite compact inductions from an irreducible
admissible module take an affine finite-dimensional family of
characters admitting a grading direction. Let $`T`$ be an
intertwiner at $`x`$ whose kernel is greatest proper and whose
image is least nonzero, spanning the morphism space. Then
$`T`$ is a regular specialization for the full polynomial
algebra of the parameter space on a set generic along the
given direction.

**Proof.** Simplicity of the source
and existence of a nonzero map to the target hold simultaneously
on a set generic along the grading direction. There the
morphisms are injective. Apply the theorem on regular
specialization using the polynomial dependence of each word
in both actions. $`\square`$
