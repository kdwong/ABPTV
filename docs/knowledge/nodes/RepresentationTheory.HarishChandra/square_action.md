---
id: harish_chandra.square_action
title: The commutation formula for the compact Casimir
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
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SquareAction
  declarations:
  - Langlands.HarishChandra.Casimir.square_action
  - Langlands.HarishChandra.Casimir.coefficient_symmetric
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The commutation formula for the compact Casimir

**Lemma.** Let $`W,V`$ be real vector spaces with operators $`Y_i`$ on $`W`$, $`Z_i`$ on $`V`$, and $`P_j:W\to V`$ satisfying

$$
 Z_i P_j=P_jY_i+\sum_k a_{ijk}P_k.
$$

Put $`R_{jl}=-\sum_{i,k}a_{ijk}a_{ikl}`$, $`C_Z=-\sum_i Z_i^2`$ and $`C_Y=-\sum_i Y_i^2`$. Then

$$
 C_Z P_j-P_j C_Y=\sum_{i,k}(-2a_{ijk})P_kY_i+\sum_l R_{jl}P_l.
$$

If $`a_{ijk}=-a_{ikj}`$ then $`R`$ is symmetric.

**Proof.** Apply $`Z_i`$ once more to the commutation formula. The two mixed terms both give $`\sum_k a_{ijk}P_kY_i`$. Summing and changing signs gives the stated identity. Symmetry follows by changing the sign of both coefficients after interchanging $`j`$ and $`l`$. $`\square`$
