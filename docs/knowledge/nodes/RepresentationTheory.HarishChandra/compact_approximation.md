---
id: harish_chandra.compact_approximation
title: Uniform approximation of an evaluation functional by regular averages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_density
- harish_chandra.positive_bump
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactApproximation
  declarations:
  - Langlands.HarishChandra.Jacquet.compact_approximation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform approximation of an evaluation functional by regular averages

**Theorem.** Let $`L`$ be compact Hausdorff with a Borel probability measure positive on nonempty open sets. Let $`r:\mathcal A\to C(L,\mathbb C)`$ have self-adjoint point-separating image. Suppose $`F_v`$ are continuous functions, $`|F_v|\le P(v)`$, such that for every $`\delta>0`$,

$$
 |F_v(k)-F_v(e)|\le\delta P(v)
$$

for every $`v`$ on a common neighborhood of $`e`$. Then for every $`\varepsilon>0`$ there is $`h\in\mathcal A`$ with

$$
 \left|F_v(e)-\int_L r(h)F_v\right|\le\varepsilon P(v)
$$

for all $`v`$.

**Proof.** Use the common neighborhood for $`\delta=\varepsilon/2`$ and take a continuous nonnegative function $`u`$ of integral one vanishing outside it. Choose $`h`$ with $`|u-r(h)|\le\delta`$. The difference of integrands $`uF_v(e)-r(h)F_v`$ has modulus at most $`(u+1)\delta P(v)`$. Integrate. $`\square`$
