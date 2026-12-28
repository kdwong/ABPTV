---
id: harish_chandra.fixed_complex_span
title: Real directions in a complex span
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_linear_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.FixedComplexSpan
  declarations:
  - Langlands.HarishChandra.fixed_complex_span
---

# Real directions in a complex span

**Lemma.** Let $`f:E\to V`$ be a real linear map from a real space
to a complex space. Let $`\sigma`$ be a conjugate-linear endomorphism
of $`V`$ which fixes $`f(E)`$ pointwise. If $`v`$ belongs to the complex
span of $`f(E)`$ and $`\sigma v=v`$, then $`v\in f(E)`$.

**Proof.** Express $`v`$ as a finite complex linear combination of
vectors $`f(x)`$. Taking the half-sum of this equality and its image
under $`\sigma`$ replaces each coefficient by its real part. $`\square`$
