---
id: harish_chandra.skew_products
title: The real part of a product of three compact generators
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SkewProducts
  declarations:
  - Langlands.HarishChandra.Casimir.skew_triple
  - Langlands.HarishChandra.Casimir.skew_mixed
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The real part of a product of three compact generators

**Lemma.** Let $`D_i`$ be skew symmetric contractions on a real inner product space and $`u`$ a unit vector. Write $`v_i=D_i u`$. Suppose $`\Vert D_i v_j-D_j v_i\Vert\le e`$ for every $`i,j`$. Then

$$
 |\langle v_j,D_i v_k\rangle|\le 2e.
$$

If $`\Vert F_i-v_i\Vert\le e`$ and $`\Vert F_i\Vert\le b`$ for every $`i`$, then

$$
 |\langle F_j,D_i F_k\rangle|\le (b+3)e .
$$

**Proof.** Each of the three cyclic terms $`\langle v_j,D_i v_k\rangle`$, $`\langle v_i,D_k v_j\rangle`$ and $`\langle v_k,D_j v_i\rangle`$ has absolute value at most $`3e/2`$. Indeed the sum of each pair has absolute value at most $`e`$, by skew symmetry and the commutator hypothesis. Add the two pair sums involving the first term and subtract the third. For the last inequality subtract the unperturbed product. The terms containing $`F_j-v_j`$ and $`F_k-v_k`$ are bounded by $`eb`$ and $`e`$, respectively. $`\square`$
