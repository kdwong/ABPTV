---
id: harish_chandra.compact_scale
title: A uniform lower bound for the compact Casimir scale
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.first_moment
- harish_chandra.grading_component
- harish_chandra.positive_difference
- harish_chandra.casimir_moments
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactScale
  declarations:
  - Langlands.HarishChandra.Casimir.scale_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A uniform lower bound for the compact Casimir scale

**Theorem.** Let $`n`$ be the number of indices, $`t\in[0,1]`$ and $`L,b\ge0`$. Suppose that $`A,R,D_i,u,F`$ satisfy the hypotheses of [[node:harish_chandra.first_moment|the first moment estimate]] and [[node:harish_chandra.grading_component|the grading component estimate]]. Assume $`A_{ijk}=-A_{ikj}`$, $`R_{jk}=R_{kj}`$ and that $`F`$ is a sum of eigenvectors of $`B`$ with distinct nonnegative eigenvalues. Then

$$
 1\le 8\left((n b^2+Lb)^4+nL(b+3)b\left(n (Lb)(L^2 b)+1\right)\right)t .
$$

**Proof.** Set $`G=BF`$. Applying the row bound twice gives $`\Vert G_j\Vert\le Lb`$ and $`\Vert(BG)_j\Vert\le L^2b`$, and hence $`\langle G,BG\rangle\le n (Lb)(L^2b)`$. The squared norm of $`G`$ bounds that of its grading component. The quadratic moment inequality and the scale lemma applied with the first moment and grading bounds give the claim. $`\square`$
