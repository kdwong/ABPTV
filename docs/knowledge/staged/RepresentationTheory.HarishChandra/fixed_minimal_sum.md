---
id: harish_chandra.fixed_minimal_sum
title: Fixed points and centralizers in a minimal sum
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.one_sided_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.FixedMinimalSum
  declarations:
  - Langlands.HarishChandra.Parabolic.fixed_minimal_sum
---

# Fixed points and centralizers in a minimal sum

**Lemma.** Let $`V`$ be a complex vector space, $`D,\theta`$ endomorphisms
with $`\theta D=-D\theta`$, and $`V=W+A+K`$. Suppose that $`W`$ lies
in the sum of the eigenspaces of $`D`$ of eigenvalues with positive
real part, that $`A\subset\ker D`$, and that $`\theta`$ acts by $`-1`$
on $`A`$ and by $`1`$ on $`K`$. Then

$$
\ker(\theta-1)\subseteq K,\qquad
\ker(\theta+1)\cap\ker D\subseteq A .
$$

**Proof.** If $`v=w+a+k`$ lies in either space,
$`v-\theta v`$ belongs to $`\ker D`$. Hence
$`w=\theta w+(v-\theta v)-2a`$ belongs to the sum of the eigenspaces
of $`D`$ of eigenvalues with nonpositive real part. Independence of the
eigenspaces gives $`w=0`$. The two respective sign conditions now give
$`a=0`$ and $`k=0`$. $`\square`$
