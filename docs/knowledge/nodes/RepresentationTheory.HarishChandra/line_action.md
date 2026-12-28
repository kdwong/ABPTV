---
id: harish_chandra.line_action
title: Finite spans for the action on a spectral line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.LineAction
  declarations:
  - Langlands.HarishChandra.Parabolic.finite_line_action
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite spans for the action on a spectral line

**Proposition.** In the common compact realization of normalized induction let $`\nu(z)`$ vary affinely with $`z\in\mathbb C`$. For a fixed vector $`v`$ and any fixed word $`w`$ in elements of $`K`$ and $`\mathfrak g`$, all vectors $`w(z)v`$ lie in a common finite-dimensional subspace.

**Proof.** Induct on the length of $`w`$, starting with the span of $`v`$. Suppose that the vectors obtained from the remaining word belong to a finite-dimensional space $`U`$. A compact generator sends $`U`$ into its image. For $`X\in\mathfrak g`$, the infinitesimal action satisfies $`d_z(X)=(1-z)d_0(X)+zd_1(X)`$ by [[node:harish_chandra.affine_induction|affine dependence]]. The sum of $`d_0(X)U`$ and $`d_1(X)U`$ therefore suffices. $`\square`$
