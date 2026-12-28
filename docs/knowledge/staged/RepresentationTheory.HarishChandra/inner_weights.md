---
id: harish_chandra.inner_weights
title: Weights and inner conjugacy
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inner_trace_powers
- harish_chandra.finite_power_sums
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerWeights
  declarations:
  - Langlands.HarishChandra.trace_weight_powers
  - Langlands.HarishChandra.inner_weights
---

# Weights and inner conjugacy

**Proposition.** Let $`\pi`$ be a representation of a complex Lie algebra
$`\mathfrak s`$ on a vector space $`V`$ with a finite basis $`(v_i)_{i\in I}`$.
Suppose that $`\pi(H)v_i=b_iv_i`$. Then
$`\mathrm{tr}(\pi(H)^m)=\sum_i b_i^m`$ for all $`m\geq 0`$.
If $`H'`$ is conjugate to $`H`$ under the inner group and
$`\pi(H')v_i=c_iv_i`$, each $`b_i`$ occurs among the $`c_j`$.

**Proof.** The first identity follows by taking diagonal entries in
the given basis. Inner invariance of the trace of powers gives the
equality of all moments. Apply the preceding lemma on finite
multisets to $`z=b_i`$. $`\square`$
