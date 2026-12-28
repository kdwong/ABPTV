---
id: harish_chandra.compact_squares
title: Norm identities on a compact eigenspace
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
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactSquares
  declarations:
  - Langlands.HarishChandra.Casimir.inner_laplacian
  - Langlands.HarishChandra.Casimir.laplacian_symmetric
  - Langlands.HarishChandra.Casimir.scaled_squares
  - Langlands.HarishChandra.Casimir.scaled_contraction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Norm identities on a compact eigenspace

**Lemma.** Let $`Y_i`$ be skew symmetric endomorphisms of a real inner product space and $`C=-\sum_iY_i^2`$. Then

$$
 \langle x,Cy\rangle=\sum_i\langle Y_i x,Y_i y\rangle .
$$

In particular $`C`$ is symmetric. If $`C=cI`$ and $`t^2c=1`$, then $`D_i=tY_i`$ satisfy $`\sum_i\Vert D_i x\Vert^2=\Vert x\Vert^2`$ and each $`D_i`$ is a contraction.

**Proof.** Move one of the two factors across the scalar product and cancel the signs. Symmetry follows by symmetry of the scalar product. Take $`y=x`$ and multiply by $`t^2`$. Every summand is nonnegative, which gives the last inequality. $`\square`$
