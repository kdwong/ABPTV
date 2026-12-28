---
id: harish_chandra.dual_difference
title: The Casimir difference on a restricted functional
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.square_action
- harish_chandra.casimir_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DualDifference
  declarations:
  - Langlands.HarishChandra.Casimir.dual_difference
  - Langlands.HarishChandra.Casimir.difference_eigenvector
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Casimir difference on a restricted functional

**Proposition.** Retain the notation of the commutation formula. Suppose $`C_Y=\lambda I`$ on $`W`$. Write $`D_i=tY_i^t`$ on the real dual of $`W`$ and $`A_{ijk}=-2a_{ijk}`$. For every form $`q`$ on $`V`$,

$$
 B((qP_j)_j)=\big(t(q C_Z-\lambda q)P_j\big)_j .
$$

Consequently, if $`q C_Z=\mu q`$, the list of forms $`(t qP_j)_j`$ is killed by $`B-t(\mu-\lambda)I`$.

**Proof.** Evaluate both sides of the commutation formula on a vector $`x\in W`$, apply $`q`$, and multiply by $`t`$. The mixed terms are $`-2a_{ijk}D_i(qP_k)`$ and the remaining sum is $`t\sum_l R_{jl}qP_l`$. Scalar multiplication gives the last assertion. $`\square`$
