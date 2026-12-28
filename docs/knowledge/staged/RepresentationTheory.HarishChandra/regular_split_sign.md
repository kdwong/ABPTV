---
id: harish_chandra.regular_split_sign
title: The regular centralizer and its real Killing sign
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_and_fixed
- harish_chandra.positive_split_square
- harish_chandra.relative_eigenspaces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RegularSplitSign
  declarations:
  - Langlands.HarishChandra.Parabolic.split_fixed_algebra
  - Langlands.HarishChandra.Parabolic.negative_split_centralizer
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.regular_split_sign
---

# The regular centralizer and its real Killing sign

**Proposition.** Let $`D\colon V\to\mathfrak g`$ be real linear with abelian image and simultaneous real adjoint weights, where $`V`$ is a real vector space. Let $`\theta`$ be a Lie algebra involution fixing the compact algebra and negating $`D(V)`$. Assume that for some $`\delta\in V`$,

$$
 \mathfrak g=D(V)+iD(V)+\mathfrak n_{D\delta}+\mathfrak k.
$$

Then $`\mathfrak g^\theta=\mathfrak k`$. If a conjugation $`\sigma`$ fixes $`D(V)`$, every real $`\theta`$-negative vector $`X`$ centralizing $`D\delta`$ belongs to $`D(V)`$ and satisfies $`\mathrm{Re}\kappa(X,X)\geq0`$.

**Proof.** The preceding intersection lemma gives the assertion on the fixed algebra and places $`X`$ in $`D(V)+iD(V)`$. Since $`\sigma`$ fixes $`X`$, the imaginary part vanishes. The adjoint action of a member of $`D(V)`$ is diagonalizable with real eigenvalues, so the trace of its square is a sum of real squares. $`\square`$
