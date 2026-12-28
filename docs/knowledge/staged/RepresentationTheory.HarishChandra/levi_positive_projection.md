---
id: harish_chandra.levi_positive_projection
title: The minimal positive radical and the Iwasawa sum in the Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_trace_sum
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviPositiveProjection
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.positive_lift_to_parabolic
  - Langlands.HarishChandra.Parabolic.Opposite.positive_levi_intersection
  - Langlands.HarishChandra.Parabolic.Opposite.levi_positive_sum
---

# The minimal positive radical and the Iwasawa sum in the Levi

**Lemma.** Let $`e\colon\mathfrak l\to\mathfrak g`$ be the common Levi inclusion for a pair of opposite parabolics and let $`A`$ denote the positive splitting with projection $`r`$. Suppose a subspace $`\mathfrak u`$ is the sum of the parabolic nilradical and $`e(\mathrm{span}_{\mathbb C}N)`$ for a subset $`N\subseteq\mathfrak l`$. Elements of $`\mathfrak u`$ lift to $`A`$ with projection in $`\mathrm{span}_{\mathbb C}N`$, and

$$
 e^{-1}\mathfrak u=\mathrm{span}_{\mathbb C}N .
$$

If $`\mathfrak g=e(S)+\mathfrak u+\mathfrak k`$ for a subspace $`S\subseteq\mathfrak l`$, then

$$
 \mathfrak l=S+\mathrm{span}_{\mathbb C}N+\mathfrak k_L .
$$

**Proof.** The lift is the sum of an element of $`\ker r`$ and a lifted Levi element. Its projection is the second component. Projecting the lift of $`eY`$ proves the intersection identity. For the last assertion write $`eX=eZ+U+C`$ with $`Z\in S`$, $`U\in\mathfrak u`$ and $`C`$ compact. The first three terms belong to the parabolic, so $`C`$ belongs to its compact intersection, the image of $`\mathfrak k_L`$. Projection onto the Levi proves the assertion. $`\square`$
