---
id: harish_chandra.alternating_trace
title: The action on an alternating tensor
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_tensor_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.AlternatingTrace
  declarations:
  - Langlands.HarishChandra.alternating_diagonal
  - Langlands.HarishChandra.alternating_trace
  - Langlands.HarishChandra.PairTensorPower.alternating_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The action on an alternating tensor

**Lemma.** Let $`p:V^n\to W`$ be a multilinear map over
$`\mathbb C`$. Suppose endomorphisms $`A`$ of $`V`$ and $`B`$ of $`W`$
satisfy

$$
 Bp(v)=\sum_i p(v_1,\ldots,Av_i,\ldots,v_n).
$$

This identity holds for the alternation $`\mathrm{Alt}p`$.
If $`Av_i=\sum_j c_{ij}v_j`$ for each $`i`$, then

$$
 B(\mathrm{Alt}p)(v)=
   \left(\sum_i c_{ii}\right)(\mathrm{Alt}p)(v).
$$

In particular this applies to a pure tensor in a diagonal tensor power.

**Proof.** Expand the signed sum defining alternation and move
$`B`$ through the sum. In the term corresponding to a permutation
$`\pi`$ reindex the changed position $`i`$ by $`\pi(i)`$. Interchanging
the two finite sums gives the first assertion. By multilinearity
and alternation, inserting the sum for $`Av_i`$ gives zero for
$`j\ne i`$ because two positions then coincide. The terms $`j=i`$
give the claimed scalar. $`\square`$
