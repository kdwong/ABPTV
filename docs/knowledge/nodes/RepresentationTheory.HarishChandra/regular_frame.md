---
id: harish_chandra.regular_frame
title: A regular realization of the grading and the opposite derivatives
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_operator
- harish_chandra.compact_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularFrame
  declarations:
  - Langlands.HarishChandra.Jacquet.RegularFrame
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A regular realization of the grading and the opposite derivatives

**Definition.** For a finite family of derivations $`(D_j)`$, let $`F:V\to\mathcal A`$ be linear and let $`A,B_i`$ endomorphisms of $`V`$. Require

$$
 F(Av)=bF(v)+\sum_j c_jD_jF(v),\qquad F(B_iv)=b_iF(v)+\sum_j C_{ij}D_j F(v)
$$

with regular coefficients such that $`r(b)`$ has nonnegative real part, the $`r(c_j)`$ are real and $`r(\det C)(e)\ne0`$. Here $`r:\mathcal A\to C(L,\mathbb C)`$ is restriction to a compact form with identity $`e`$.
