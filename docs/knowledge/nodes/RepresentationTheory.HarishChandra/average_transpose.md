---
id: harish_chandra.average_transpose
title: The transpose of a first-order action on regular averages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_weight
- harish_chandra.finite_averages
- harish_chandra.compact_mean_invariance
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.AverageTranspose
  declarations:
  - Langlands.HarishChandra.Jacquet.regular_transpose
  - Langlands.HarishChandra.Jacquet.average_transpose
  - Langlands.HarishChandra.Jacquet.weighted_finite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The transpose of a first-order action on regular averages

Let $`m`$ be a linear form on a commutative complex algebra $`\mathcal A`$ annihilating the images of the derivations $`D_j`$. Write $`\ell_h(v)=m(hF_v)`$ for a linear map $`F:V\to\mathcal A`$.

**Proposition.** If $`F_{Bv}=bF_v+\sum_j c_jD_j F_v`$, then

$$
 \ell_h B=\ell_{bh-\sum_j D_j(c_jh)}.
$$

For $`\mathcal A=\mathbb C[K]`$ and a left invariant $`m`$, all averages of $`F_v(k)=d(k)q(\rho(k^{-1})v)`$ are compact finite for every regular weight $`d`$.

**Proof.** Expand $`m(D_j(c_jh F_v))=0`$ by the Leibniz rule, and sum. For the second assertion replace the test function $`h`$ by $`hd`$ and use compact finiteness of the unweighted averages. $`\square`$
