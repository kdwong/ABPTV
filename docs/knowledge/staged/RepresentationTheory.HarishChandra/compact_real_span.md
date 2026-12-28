---
id: harish_chandra.compact_real_span
title: The embedded real compact algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_tangent_conjugation
- harish_chandra.real_linear_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealSpan
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.adjoint_span
  - Langlands.HarishChandra.Jacquet.compact_span_iff
---

# The embedded real compact algebra

**Proposition.** In a Harish-Chandra pair, suppose the given compact real directions span the complex compact Lie algebra. The real span $`U`$ of their images is invariant under the compact real group. Suppose a conjugation $`\sigma`$ fixes these images and a Lie algebra automorphism $`\theta`$ has fixed space equal to the complex compact Lie algebra. Then

$$
 U=\lbrace X\in\mathfrak g:\sigma X=X,\space\theta X=X\rbrace.
$$

**Proof.** The equivariance of the compact embedding identifies the adjoint transform of each direction with a conjugate tangent vector. The preceding lemma puts it in the given real span. By real linearity this proves invariance. The two maps fix every generator, so they fix the real span pointwise. Conversely a joint fixed vector is a complex linear combination of the compact directions. Averaging this expression with its conjugate gives real coefficients. $`\square`$
