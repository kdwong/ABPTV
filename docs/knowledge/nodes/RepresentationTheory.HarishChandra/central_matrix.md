---
id: harish_chandra.central_matrix
title: A finite covariant diagonal spanning the centre
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_central_orbit
- harish_chandra.permuted_diagonal
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralMatrix
  declarations:
  - Langlands.HarishChandra.Osborne.central_matrix
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite covariant diagonal spanning the centre

**Proposition.** For every Harish-Chandra pair there is a finite set $`S`$ of central Lie elements spanning the centre such that the diagonal matrix indexed by $`S`$ with entry $`s`$ at $`s\in S`$ is covariant.

**Proof.** Take the union of the compact orbits of the elements of a basis of the centre. This union is finite, consists of central elements and is permuted by the compact group. Apply the preceding lemma. $`\square`$
