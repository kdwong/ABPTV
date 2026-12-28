---
id: harish_chandra.difference_bound
title: Row estimates for the compact Casimir difference
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.casimir_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferenceBound
  declarations:
  - Langlands.HarishChandra.Casimir.row_bound
  - Langlands.HarishChandra.Casimir.difference_bound
  - Langlands.HarishChandra.Casimir.difference_error
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Row estimates for the compact Casimir difference

**Lemma.** Use the arrays $`A,R`$ and endomorphism $`B`$ of [[node:harish_chandra.casimir_difference|the Casimir difference]]. Fix $`j`$ and suppose $`\sum_{i,k}|A_{ijk}|+\sum_k|R_{jk}|\le L`$. If $`b\ge0`$ bounds the norms of $`x_{ik}`$ and $`y_k`$ then

$$
 \left\Vert\sum_{i,k} A_{ijk}x_{ik}+\sum_k R_{jk} y_k\right\Vert\le Lb .
$$

Suppose $`0\le t\le1`$, the $`D_i`$ are contractions and $`\Vert F_k\Vert\le b`$. Then $`\Vert(BF)_j\Vert\le Lb`$. If in addition $`\Vert F_k-v_k\Vert\le tb`$ then

$$
 \left\Vert(BF)_j-\sum_{i,k}A_{ijk}D_i v_k\right\Vert\le L(tb).
$$

**Proof.** Apply the triangle inequality to both sums and use homogeneity of the norm. For the second assertion take $`x_{ik}=D_iF_k`$ and $`y_k=t F_k`$. For the third take $`x_{ik}=D_i(F_k-v_k)`$ and the same $`y_k`$. $`\square`$
