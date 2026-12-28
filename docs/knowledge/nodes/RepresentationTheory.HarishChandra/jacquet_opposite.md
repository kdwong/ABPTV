---
id: harish_chandra.jacquet_opposite
title: Opposite nilradical invariance of the extremal lift
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_action
- harish_chandra.jacquet_projection
- harish_chandra.jacquet_lowering
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetOpposite
  declarations:
  - Langlands.HarishChandra.Jacquet.lower_weight_zero
  - Langlands.HarishChandra.Jacquet.opposite_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite nilradical invariance of the extremal lift

**Proposition.** Under the hypotheses for the [[node:harish_chandra.jacquet_projection|extremal projection]], no quotient $`V/\mathcal N^n V`$ has a nonzero vector of weight $`\chi-c`$ with $`c>0`$. Suppose $`[A,T]=-cT`$ and $`T`$ lowers the filtration degree by at most a fixed integer $`d`$. The continuous extension of $`T`$ then vanishes on $`\widehat V_\chi`$.

**Proof.** Since $`qA=\chi q`$, the polynomial $`(X-\chi)p_n(X)`$ annihilates $`V/\mathcal N^n V`$. Its value at $`\chi-c`$ is nonzero. This proves the first assertion. Let $`v`$ represent the $`(n+d)`$-th component of an element of weight $`\chi`$. Then

$$
(A-(\chi-c))Tv=T(A-\chi)v\in\mathcal N^n V.
$$

Thus $`Tv\in\mathcal N^n V`$. This holds for every $`n`$ and proves the second assertion. $`\square`$
