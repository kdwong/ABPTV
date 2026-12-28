---
id: harish_chandra.reductive_centralizer
title: Reductivity of a split centralizer and of its compact intersection
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lie_centralizer
- harish_chandra.reductive_embedding
- harish_chandra.relative_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ReductiveCentralizer
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.centralizer_reductive
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.intersection_reductive
---

# Reductivity of a split centralizer and of its compact intersection

**Theorem.** Let $`D:V\to\mathfrak g`$ be a real family with
relative weights in a finite-dimensional complex reductive Lie
algebra. For any $`A\subset V`$ put $`\mathfrak l=\mathfrak z_{\mathfrak g}(D(A))`$. Then $`\mathfrak l`$ is reductive.
Suppose a complex linear Lie involution $`\theta`$ negates each
$`D(v)`$. Every Lie algebra embedded onto
$`\mathfrak l\cap\mathfrak g^\theta`$ is also reductive.

**Proof.** Suppose $`Z\in\mathfrak l`$ is Killing orthogonal to
$`\mathfrak l`$. For each simultaneous eigenvector $`X`$, either
its weight vanishes on $`A`$ and $`X\in\mathfrak l`$, or
$`[D(v),X]=cX`$ for some $`v\in A`$, $`c\ne0`$. In the second case
$`c\kappa(Z,X)=\kappa([Z,D(v)],X)=0`$. Such eigenvectors span
$`\mathfrak g`$. The preceding criterion proves the first assertion.
The involution preserves $`\mathfrak l`$ and the Killing form. If
$`Z\in\mathfrak l^\theta`$ is orthogonal to $`\mathfrak l^\theta`$,
then $`2\kappa(Z,X)=\kappa(Z,X+\theta X)=0`$ for every $`X\in \mathfrak l`$. Apply the criterion once more. $`\square`$
