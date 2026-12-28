---
id: harish_chandra.moment_separation
title: A moment test for separation from a compact zero set
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_moments
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.MomentSeparation
  declarations:
  - Langlands.HarishChandra.Jacquet.moment_separation
---

# A moment test for separation from a compact zero set

**Lemma.** Suppose $`\mu`$ is a finite Borel measure of full
support on a compact space $`U`$. Let $`F,p`$ be continuous real
functions with $`p\ge0`$ and $`p(e)=0`$ at some point $`e`$. Suppose
that for every $`\delta>0`$, $`B>0`$ and integer $`n\ge0`$ one has

$$
\int_U F\left(1+\frac{\delta-p}{B}\right)^n\thinspace d\mu=0.
$$

Then $`F+p`$ cannot be strictly positive everywhere.

**Proof.** Otherwise choose the positive minimum $`\delta`$ of
$`F+p`$ and let $`B=1+\max p`$. The function
$`w=1+(\delta-p)/B`$ is nonnegative, satisfies $`w(e)>1`$, and
is at most $`1+F/B`$. Multiplying by $`w^n`$ and integrating yields
$`\int w^{n+1}\le\int w^n`$. The preceding lemma gives $`w(e)\le1`$,
a contradiction. $`\square`$
