---
id: harish_chandra.finite_spectral_forms
title: The spectral expansion of a form on a finite compact module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_squares
- harish_chandra.dual_squares
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSpectralForms
  declarations:
  - Langlands.HarishChandra.Casimir.spectral_forms
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The spectral expansion of a form on a finite compact module

**Proposition.** Let $`V`$ be a finite-dimensional real vector space with endomorphisms $`Z_i`$ and a positive definite inner product on $`V^*`$ for which all the transposes $`Z_i^t`$ are skew symmetric. Write $`C=-\sum_i Z_i^2`$. Each form $`q`$ can be written as a finite sum $`q=\sum_{r\in S}q_r`$, where $`S`$ is a set of nonnegative real eigenvalues of $`C`$ and $`q_r C=r q_r`$.

**Proof.** The negative sum of squares for the transposes is the transpose of $`C`$. It is symmetric for the given inner product by the sum of squares lemma. Apply the finite-dimensional real spectral theorem and group the summands by eigenvalue. The quadratic form is a sum of squared norms, so each eigenvalue is nonnegative. Each eigenvalue occurs on the original space by the dual lemma. $`\square`$
