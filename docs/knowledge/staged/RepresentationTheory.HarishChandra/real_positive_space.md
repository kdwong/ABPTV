---
id: harish_chandra.real_positive_space
title: Conjugation of a positive spectral subspace
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.three_signs
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealPositiveSpace
  declarations:
  - Langlands.HarishChandra.Parabolic.real_positive_space
---

# Conjugation of a positive spectral subspace

**Lemma.** Let $`D`$ be an endomorphism of a complex vector space $`V`$. Let
$`N`$ and $`M`$ consist of eigenvectors for eigenvalues of strictly positive
and strictly negative real parts, respectively. Suppose that the spans
of $`N`$ and $`M`$, together with a subspace $`Z\subseteq\ker D`$, span $`V`$.
If $`\sigma`$ is conjugate-linear and commutes with $`D`$, then
$`\sigma(\langle N\rangle)\subseteq\langle N\rangle`$.

**Proof.** The lemma on the three spectral subspaces identifies
$`\langle N\rangle`$ with the sum of all eigenspaces for eigenvalues
of strictly positive real part. Conjugation takes an eigenvector of
eigenvalue $`c`$ into the eigenspace of $`\bar c`$. The real parts of $`c`$
and $`\bar c`$ agree. Extend by conjugate-linearity. $`\square`$
