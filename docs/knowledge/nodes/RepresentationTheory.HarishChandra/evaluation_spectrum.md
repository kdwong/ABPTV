---
id: harish_chandra.evaluation_spectrum
title: Specializing relative ordinary exponents of normalized induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_spectrum
- harish_chandra.lifted_grading
- harish_chandra.generic_opposite
- harish_chandra.jacquet_roots
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationSpectrum
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.evaluation_spectrum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Specializing relative ordinary exponents of normalized induction

**Proposition.** Fix the compact realization of an affine family
of normalized inductions from a split parabolic. Let $`q`$ denote
evaluation at the identity, $`U=\ker q`$, and let $`\mathfrak u`$ be
a minimal nilradical spanned by the positive parabolic directions
for $`a`$ together with a Levi nilradical centralized by $`a`$.
Suppose an Iwasawa height for $`\mathfrak u`$ lies in the given
parabolic. Suppose also that the inductions are finitely generated
over $`U(\mathfrak u)`$ at zero and on an uncountable set $`D`$.
If on $`D`$ all transpose eigenvalues of $`a`$ on $`U/\mathfrak u U`$
belong to a countable family of affine functions whose constant
terms avoid $`\chi-\mathbb R_{\geq0}`$, then every $`\mathfrak u`$-torsion
form $`f`$ at zero satisfies $`f(p(a)U)=0`$ for a polynomial $`p`$ with
no zeros on this ray.

**Proof.** The equation for evaluation makes $`U`$ invariant under
the parabolic. The minimal nilradical lies in the parabolic by the
spanning condition. Its two gradings have lower bounds one and
zero respectively. Lift their spanning families by
[[node:harish_chandra.lifted_grading]]. Affineness on the fixed
compact space follows from [[node:harish_chandra.generic_opposite]].
Apply [[node:harish_chandra.relative_spectrum]]. $`\square`$
