---
id: harish_chandra.scaled_bracket
title: The compact bracket after rescaling
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_squares
- harish_chandra.dual_squares
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.ScaledBracket
  declarations:
  - Langlands.HarishChandra.Casimir.transpose_bracket
  - Langlands.HarishChandra.Casimir.combination_bound
  - Langlands.HarishChandra.Casimir.scaled_bracket
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact bracket after rescaling

**Lemma.** Suppose $`[Y_i,Y_j]=\sum_k d_{ijk}Y_k`$. For $`T_i=Y_i^t`$ one has $`[T_i,T_j]=-\sum_k d_{ijk}T_k`$.

**Lemma.** If $`\Vert w_k\Vert\le1`$ and $`\sum_k |r_k|\le b`$ then $`\Vert\sum_k r_k w_k\Vert\le b`$.

**Proof.** Apply the triangle inequality and homogeneity of the norm. $`\square`$

**Proposition.** Let $`T_i`$ be operators on a real normed space with the latter commutator identity. Suppose $`D_i=t T_i`$ are contractions, $`t\ge0`$, and $`\sum_k|d_{ijk}|\le b`$ for all $`i,j`$. For every unit vector $`u`$ one has

$$
 \Vert D_iD_j u-D_jD_i u\Vert\le tb .
$$

**Proof.** The lemma follows by reversing the products under transposition. The rescaled commutator applied to $`u`$ is $`-t\sum_k d_{ijk}D_k u`$. Use the triangle inequality and the contraction bound. $`\square`$
