---
id: unitary_shimura.type_a_two_block_root_normalization
title: Decomposition of the positive root sum in the two-block parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_matrix_casimir
- unitary_shimura.type_a_two_block_levi
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockRootNormalization
  declarations:
  - Langlands.RealCoveringGroups.typeAMatrixPositiveRoots_sum_twoBlocks
verification:
  alignment: pending
---

# Decomposition of the positive root sum in the two-block parabolic

**Proposition.** Let $J=J_1\sqcup J_2$ be an ordered partition of
a finite linearly ordered set, with all elements of $J_1$ preceding
all elements of $J_2$. Write $H_1$ and $H_2$ for the restrictions of
a real diagonal coordinate vector $H$ to the two blocks. For an ordered
set $S$, let $\Sigma_S$ be the sum of the positive roots $H_i-H_j$
with $i<j$ in $S$. Then
$$
\Sigma_J(H)=\Sigma_{J_1}(H_1)+\Sigma_{J_2}(H_2)
 +|J_2|\sum_{i\in J_1}H_i-|J_1|\sum_{j\in J_2}H_j .
$$

**Proof.** Partition the ordered pairs supporting the positive
roots according to the blocks of their two coordinates. Equal-block
pairs give the first two sums. Each ordered pair with first coordinate
in $J_1$ and second coordinate in $J_2$ contributes $H_i-H_j$.
The reverse order gives no positive pair. Summing the mixed terms
gives the two remaining summands. $\square$
