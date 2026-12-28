---
id: harish_chandra.direction_bound
title: Bound on the frequencies of a compact direction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_squares
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DirectionBound
  declarations:
  - Langlands.HarishChandra.Casimir.direction_norm
  - Langlands.HarishChandra.Casimir.direction_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Bound on the frequencies of a compact direction

**Lemma.** Suppose $`Z_i`$ are skew-symmetric endomorphisms of a real inner product space with $`-\sum_i Z_i^2=c\thinspace1`$ and $`c\le b`$. For $`Y=\sum_i t_i Z_i`$ with $`t_i\in\mathbb R`$ one has

$$
\Vert Yx\Vert\le \left(\sum_i |t_i|\right)\sqrt{\max(b,0)}\thinspace\Vert x\Vert.
$$

If $`Y^2x=-r x`$ for some nonzero $`x`$ and $`r\ge0`$, then $`\sqrt r\le(\sum_i |t_i|)\sqrt{\max(b,0)}`$.

**Proof.** The sum of the squared norms of $`Z_i x`$ equals $`c\Vert x\Vert^2`$. Bound each summand by the sum and apply the triangle inequality. Apply the resulting estimate twice to a nonzero eigenvector of the square and divide by its norm. $`\square`$
