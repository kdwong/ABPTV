---
id: harish_chandra.real_frame_action
title: Orthogonal matrices on a family padded by zero vectors
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.paired_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.RealFrameAction
  declarations:
  - Langlands.HarishChandra.Casimir.real_frame_action
---

# Orthogonal matrices on a family padded by zero vectors

**Lemma.** Let $`U`$ be a subspace of a real inner product space. Suppose that $`(Z_i)_{i\in I}`$ is a finite family in $`U`$ whose nonzero entries form an orthonormal basis. Let $`T`$ be an isometry of $`U`$ onto itself. Put

$$
 c_{ij}=\begin{cases}\delta_{ij}&Z_j=0,\\
 \langle Z_j,TZ_i\rangle&Z_j\ne0.\end{cases}
$$

Then $`TZ_i=\sum_j c_{ij}Z_j`$ and $`\sum_i c_{ij}c_{il}=\delta_{jl}`$.

**Proof.** The first assertion is expansion in the given orthonormal basis. For nonzero $`Z_j,Z_l`$ rewrite the entries as $`\langle T^{-1}Z_j,Z_i\rangle`$ and $`\langle T^{-1}Z_l,Z_i\rangle`$. The sum is $`\langle T^{-1}Z_j,T^{-1}Z_l\rangle=\langle Z_j,Z_l\rangle`$. Columns for zero entries are the corresponding coordinate vectors and are orthogonal to every other column. $`\square`$
