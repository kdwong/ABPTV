---
id: harish_chandra.finite_power_sums
title: Finite multisets determined by their power sums
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FinitePowerSums
  declarations:
  - Langlands.HarishChandra.finite_power_sums
---

# Finite multisets determined by their power sums

**Lemma.** Let $`I`$ and $`J`$ be finite sets. Let $`b_i,c_j`$ be complex
numbers. Suppose that for each integer $`m\geq 0`$ one has
$`\sum_i b_i^m=\sum_j c_j^m`$. For each $`z\in\mathbb C`$ the numbers of
indices with $`b_i=z`$ and $`c_j=z`$ are equal.

**Proof.** By induction on the cardinality of a finite set $`D`$, the
two sums still agree upon replacing $`x^m`$ by
$`x^m\prod_{d\in D}(x-d)`$. Indeed, adjoining one point reduces the
identity to those of degrees $`m+1`$ and $`m`$ for the smaller set.
Take $`m=0`$ and let $`D`$ comprise all values of the two families
other than $`z`$. Only occurrences of $`z`$ contribute and the common
factor $`\prod_{d\in D}(z-d)`$ is nonzero. $`\square`$
