---
id: unitary_shimura.small_exponential_coordinates
title: Small real coordinates for short exponential paths
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.maximal_compact_rotation_subgroup
- unitary_shimura.lie_group_exponential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.SmallExponentialCoordinates
  declarations:
  - Langlands.RealCoveringGroups.small_exponential_coordinates
---

# Small real coordinates for short exponential paths

**Lemma.** Let $`C`$ be a finite-dimensional real Lie group and let $`Y_1,\ldots,Y_n`$ span its Lie algebra over $`\mathbb R`$. Let $`U`$ be a neighborhood of $`1`$ and let $`\epsilon>0`$. Every $`k`$ in some neighborhood of $`1`$ is of the form $`\exp X`$, where

$$
 X=\sum_j a_jY_j,\qquad \sum_j |a_j|\le\epsilon,\qquad
 \exp(tX)\in U\quad(0\le t\le1).
$$

**Proof.** The surjective linear map $`(a_j)\mapsto\sum_j a_jY_j`$ admits a continuous linear section. Restrict to a ball centered at zero on which the sum of the absolute values of the section coordinates is less than $`\epsilon`$, and whose image under the exponential is contained in $`U`$. Shrink the ball so that the exponential is a local homeomorphism there. Each segment from $`0`$ to a vector of this ball stays in the ball. Its image is the required path. $`\square`$
