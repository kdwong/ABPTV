---
id: harish_chandra.cartan_metric_from_split
title: The Cartan metric from a regular split centralizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.reductive_cartan_metric
- harish_chandra.twisted_killing_sign
- harish_chandra.noncompact_killing_sign
- harish_chandra.compact_killing_sign
- harish_chandra.compact_real_span
- harish_chandra.opposite_cartan_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanMetricFromSplit
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.cartan_metric_from_split
---

# The Cartan metric from a regular split centralizer

**Proposition.** Let $`\theta`$ be a complex linear Lie algebra involution of the reductive algebra $`\mathfrak g`$. Assume that its fixed algebra is the embedded compact algebra and its negative eigenspace lies in $`[\mathfrak g,\mathfrak g]`$. Let $`\sigma`$ be a real structure commuting with $`\theta`$ and the compact real group. Suppose the real compact infinitesimal directions are $`\sigma`$-fixed and span the complex compact algebra over $`\mathbb C`$. Let $`H`$ be real and $`\theta`$-negative. Suppose that the real part of the Killing form is nonnegative on the real $`\theta`$-negative centralizer of $`H`$. There exists an invariant positive definite real inner product $`B`$ such that

$$
 B([Z,X],Y)=-B(X,[\theta\sigma Z,Y])
$$

for all $`X,Y,Z\in\mathfrak g`$.

**Proof.** The real compact space is the real span of the infinitesimal directions, hence the Killing form there has nonpositive real part. Maximization on the compact group gives the opposite sign on the entire real negative eigenspace. The twisted sign lemma applies to $`\theta\sigma`$, which is a conjugate-linear Lie algebra involution. Both involutions commute with the compact real group. Apply the invariant extension of the twisted Killing form. $`\square`$
