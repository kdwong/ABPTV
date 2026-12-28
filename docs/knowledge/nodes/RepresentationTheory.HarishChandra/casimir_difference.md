---
id: harish_chandra.casimir_difference
title: The difference of two compact Casimir actions
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.skew_products
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirDifference
  declarations:
  - Langlands.HarishChandra.Casimir.laplacian
  - Langlands.HarishChandra.Casimir.difference
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The difference of two compact Casimir actions

**Definition.** For a finite family of endomorphisms $`Z_i`$ the negative sum of squares is $`C=-\sum_i Z_i^2`$. It is the positive compact Casimir operator for a differential evaluated on an orthonormal basis of the real compact Lie algebra for an invariant positive form. Adjoining zero entries does not change $`C`$.

For a finite set $`I`$, real arrays $`(A_{ijk})`$ and $`(R_{jk})`$, endomorphisms $`D_i`$ of a real vector space $`W`$, and $`t\in\mathbb R`$, put

$$
 (BF)_j=\sum_{i,k\in I} A_{ijk} D_i F_k
                  +t\sum_{k\in I} R_{jk}F_k
 \qquad(F\in W^I).
$$

The Casimir difference has this form with $`A_{ijk}=-2a_{ijk}`$ and $`R_{jl}=-\sum_{i,k}a_{ijk}a_{ikl}`$ when $`[Z_i,P_j]=\sum_k a_{ijk}P_k`$. The identification with the difference on the action of the $`P_j`$ requires the commutation formula.
