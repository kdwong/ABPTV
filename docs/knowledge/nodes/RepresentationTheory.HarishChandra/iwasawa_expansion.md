---
id: harish_chandra.iwasawa_expansion
title: Iwasawa coefficients of a translated Lie algebra element
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inverse_differential
- harish_chandra.regular_operator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaExpansion
  declarations:
  - Langlands.HarishChandra.Jacquet.IsIwasawaExpansion
  - Langlands.HarishChandra.Jacquet.splitCoefficient
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Iwasawa coefficients of a translated Lie algebra element

**Definition.** For a set $`N`$ spanning a nilradical and for split and compact directions $`H_i,Z_j`$ we write the expansion

$$
 \mathrm{Ad}(k^{-1})X=Y+U_k+\sum_i b_i(k)H_i-\sum_j c_j(k)Z_j
$$

with $`U_k\in\mathrm{span}N`$ and fixed regular coefficients $`b_i,c_j`$. For a weight $`\mu`$ write $`b_\mu=\sum_i\mu_i b_i`$.
