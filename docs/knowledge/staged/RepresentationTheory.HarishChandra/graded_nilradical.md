---
id: harish_chandra.graded_nilradical
title: The nilradical as a spectral subspace of its grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_trace_sum
- harish_chandra.three_signs
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedNilradical
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.graded_nilradical
  - Langlands.HarishChandra.Parabolic.Opposite.graded_parabolic
---

# The nilradical as a spectral subspace of its grading

**Proposition.** Let $`\mathfrak p`$ and $`\overline{\mathfrak p}`$ be opposite parabolics with common Levi $`\mathfrak l`$ and grading $`a\in\mathfrak z(\mathfrak l)`$. Then the embedded nilradical of $`\mathfrak p`$ is the sum of the eigenspaces of $`\mathrm{ad}a`$ with eigenvalues of positive real part. The embedded parabolic is the sum of this space and the Levi subalgebra.

**Proof.** The two radicals are spanned respectively by positive and negative homogeneous directions. The Levi is in the zero eigenspace. Each parabolic is the sum of its Levi and its radical, and the two parabolics span the ambient Lie algebra. Separation of the three spectral subspaces gives the first assertion. The second follows from the decomposition $`Y=(Y-t(rY))+t(rY)`$ for the Levi projection $`r`$ and section $`t`$. $`\square`$
