---
id: harish_chandra.long_comparison
title: Uniqueness of the long operator up to scalar
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.socle_comparison
- harish_chandra.simple_parameter
- harish_chandra.simple_socle
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongComparison
  declarations:
  - Langlands.HarishChandra.GK.least_of_dual
  - Langlands.HarishChandra.scalar_automorphism
  - Langlands.HarishChandra.long_comparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniqueness of the long operator up to scalar

**Lemma.** Every automorphism of an irreducible representation
arising from a Harish-Chandra module is scalar.

**Proof.** Choose its two actions and apply
[[node:harish_chandra.simple_parameter|Schur's lemma]] to the
corresponding simultaneous endomorphism. $`\square`$

**Theorem.** Let $`X,Y`$ be admissible algebraic $`(\mathfrak g,K)`$-modules and $`T:X\to Y`$ a homomorphism whose kernel is the greatest proper submodule of $`X`$. Assume that every homomorphism to $`T(X)`$ from a proper submodule of $`X`$ vanishes. Suppose that $`Y^\vee`$ has a greatest proper submodule. Then every homomorphism $`U:X\to Y`$ has the form $`U=cT`$ for a unique $`c\in\mathbb C`$.

**Proof.** The image of $`T`$ is simple. The [[node:harish_chandra.simple_socle|finite duality theorem]] applied to $`Y`$ implies that each simple submodule of $`Y`$ is its least nonzero submodule. The image of $`T`$ is admissible as a quotient of $`X`$. By [[node:harish_chandra.simple_parameter|Schur's lemma]], its endomorphisms are scalar. Apply [[node:harish_chandra.socle_comparison|comparison of maps to the socle]]. $`\square`$

**Corollary.** If $`U\ne0`$ its kernel and image are those of $`T`$. In particular this applies to a nonzero specialization with the same source and target. The hypotheses on the head of $`X`$ and of $`Y^\vee`$ can be supplied by separate applications of the image theorem.
