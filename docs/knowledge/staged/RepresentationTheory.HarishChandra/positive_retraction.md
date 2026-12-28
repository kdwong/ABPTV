---
id: harish_chandra.positive_retraction
title: The Levi projection for a positive summand
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_brackets
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveRetraction
  declarations:
  - Langlands.HarishChandra.Parabolic.positive_retraction
---

# The Levi projection for a positive summand

**Proposition.** Let $`e:(\mathfrak l,H)\hookrightarrow (\mathfrak g,K)`$ be a closed embedding of pairs. Let $`a`$ be central
in $`\mathfrak l`$ and write $`A=e(a)`$. There is a Lie subalgebra
$`\mathfrak p`$ of $`\mathfrak g`$ with

$$
X\in\mathfrak p\quad\Longleftrightarrow\quad
X-e(Y)\in\mathfrak n(A)\text{ for some }Y\in\mathfrak l.
$$

There is a Lie algebra homomorphism $`r:\mathfrak p\to\mathfrak l`$
such that for all $`X\in\mathfrak p`$ and $`Y\in\mathfrak l`$

$$
r(X)=Y\quad\Longleftrightarrow\quad X-e(Y)\in\mathfrak n(A).
$$

**Proof.** The sum $`e(\mathfrak l)+\mathfrak n(A)`$ is a Lie
subalgebra since $`e(\mathfrak l)`$ centralizes $`A`$ and the positive
summand is an ideal in this sum. Independence of eigenspaces shows
that $`e(\mathfrak l)\cap\mathfrak n(A)=0`$. The required projection
is the projection of this direct sum to its first summand followed
by the inverse of $`e`$ on its image. Linearity follows by uniqueness.
The ideal property implies that the projection preserves brackets.
$`\square`$
