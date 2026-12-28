---
id: harish_chandra.first_moment
title: A first moment estimate at a least compact eigenvalue
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.skew_products
- harish_chandra.difference_bound
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FirstMoment
  declarations:
  - Langlands.HarishChandra.Casimir.first_moment
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A first moment estimate at a least compact eigenvalue

**Proposition.** Use the arrays $`A,R`$, the contractions $`D_i`$ and $`B`$ as in the row estimates, with a common bound $`L`$ for all absolute row sums. Let $`n`$ be the number of indices, $`b\ge0`$, $`t\ge0`$, and $`u`$ a unit vector. Suppose each $`D_i`$ is skew symmetric and

$$
 \Vert D_iD_k u-D_kD_i u\Vert\le tb,\qquad
 \Vert F_k-D_k u\Vert\le tb,\qquad \Vert F_k\Vert\le b .
$$

Then

$$
 \sum_j\langle F_j,(BF)_j\rangle
 \le nL(b+3)b t .
$$

**Proof.** In the first term of each row the scalar product is bounded in absolute value by $`(b+3)tb`$ by the lemma on three generators. In the second term it is bounded by $`tb^2`$. Apply the row bound for real scalars and sum over $`j`$. $`\square`$
