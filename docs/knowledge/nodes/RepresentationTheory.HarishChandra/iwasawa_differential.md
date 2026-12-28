---
id: harish_chandra.iwasawa_differential
title: The algebraic Iwasawa differential formula
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_expansion
- harish_chandra.inverse_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaExpansion
  declarations:
  - Langlands.HarishChandra.Jacquet.IsIwasawaExpansion.action
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebraic Iwasawa differential formula

**Theorem.** Suppose $`q\in V^*`$ annihilates $`NV`$, $`q\sigma(Y)=\chi q`$ and $`q\sigma(H_i)=\mu_i q`$. If $`X`$ has the specified Iwasawa expansion, the inverse coefficient $`F_v(k)=q(\rho(k^{-1})v)`$ satisfies

$$
 F_{(\sigma(X)-\chi)v}=b_\mu F_v+\sum_j c_j D_j F_v
$$

with $`D_j`$ the left-invariant derivation attached to $`Z_j`$.

**Proof.** By covariance, $`\rho(k^{-1})\sigma(X)=\sigma(\mathrm{Ad}(k^{-1})X)\rho(k^{-1})`$. Evaluate by $`q`$. The radical term is zero and the compact terms give $`D_j F_v`$ by differentiation of the inverse coefficient. Equality at all complex points implies equality in the coordinate algebra. $`\square`$
