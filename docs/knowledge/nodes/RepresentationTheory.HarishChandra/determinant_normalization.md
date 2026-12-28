---
id: harish_chandra.determinant_normalization
title: The normalized alternating tensor pairs to one
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_tensor_power
- harish_chandra.alternating_trace
- harish_chandra.determinant_trace
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantNormalization
  declarations:
  - Langlands.HarishChandra.PairTensorPower.determinant_normalization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The normalized alternating tensor pairs to one

**Lemma.** Suppose $`v_1,\ldots,v_n`$ map to the coordinate
basis under $`p:V\to\mathbb C^n`$. In a tensor power let $`l`$
be the determinant functional of [[node:harish_chandra.determinant_trace]].
Then

$$
 l\left(\frac{1}{n!}\sum_{\pi\in S_n}\mathrm{sgn}(\pi)
        v_{\pi(1)}\otimes\cdots\otimes v_{\pi(n)}\right)=1 .
$$

**Proof.** On pure tensors $`l`$ is an alternating form. Each
permuted term therefore contributes the square of the sign
times the determinant of the identity. The sum has $`n!`$ terms.
The same assertion holds for $`n=0`$. $`\square`$
