---
id: harish_chandra.one_sided_spectrum
title: A spectral subspace from one minimal Iwasawa sum
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.reversing_summands
- harish_chandra.three_signs
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.OneSidedSpectrum
  declarations:
  - Langlands.HarishChandra.Parabolic.one_sided_spectrum
---

# A spectral subspace from one minimal Iwasawa sum

**Lemma.** Let $`D,\theta`$ be complex linear maps on $`V`$ satisfying
$`\theta D=-D\theta`$. Let $`E_-`$ be the sum of eigenspaces of $`D`$ for
eigenvalues of negative real part. Suppose $`W\subseteq E_-`$,
$`A\subseteq\ker D`$, $`\theta`$ fixes $`K`$ pointwise and $`V=W+A+K`$.
Then $`W=E_-`$.

**Proof.** Write $`v=w+a+k`$ for $`v\in E_-`$. Then $`u=a+k=v-w`$ belongs
to $`E_-`$. Its transform $`\theta u`$ lies in the sum of the positive
eigenspaces, since $`\theta`$ reverses the eigenvalues. The difference
$`u-\theta u=a-\theta a`$ is in the kernel of $`D`$. Thus $`u`$ belongs to
the sum of eigenspaces with nonnegative real parts. Independence of
eigenspaces gives $`u=0`$, as required. $`\square`$
