---
id: harish_chandra.family_specialization
title: Nonzero specialization on a line of normalized inductions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.is_compact_family
- harish_chandra.generic_specialization
- harish_chandra.regular_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.FamilySpecialization
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.specialize
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.regular_of_line
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonzero specialization on a line of normalized inductions

Let two normalized inductions from a fixed admissible module
have the same compact sections and evaluation, with characters
depending affinely on $`z\in\mathbb C`$. Assume that on an infinite
set $`S`$ the source is simple and a nonzero intertwiner exists.
Assume that at $`x\notin S`$ the source is finitely generated.

**Proposition.** Some nonzero morphism at $`x`$ is a regular
specialization. If a morphism at $`x`$ spans the full morphism space,
then that morphism is a regular specialization as well.

**Proof.** Apply the specialization theorem on a spectral line to
the two evaluation laws. For the last claim express the resulting
nonzero morphism as a multiple of the given generator. The scalar
is nonzero, so multiplication by its inverse suffices. $`\square`$
