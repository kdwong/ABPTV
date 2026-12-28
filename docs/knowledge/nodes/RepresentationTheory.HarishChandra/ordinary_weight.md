---
id: harish_chandra.ordinary_weight
title: Ordinary simultaneous weights of a nilpotent quotient
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.common_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryWeight
  declarations:
  - Langlands.HarishChandra.Jacquet.IsOrdinaryWeight
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary simultaneous weights of a nilpotent quotient

**Definition.** Let $`\sigma`$ be a Lie algebra action on $`V`$, let $`i:\mathfrak u\to\mathfrak g`$ be a Lie homomorphism and let $`Z:I\to\mathfrak g`$. An ordinary weight is a function $`\mu:I\to\mathbb C`$ for which there is a nonzero linear form $`f`$ with

$$
 f(\sigma(iX)v)=0,\qquad f(\sigma(Z_y)v)=\mu(y)f(v)
$$

for every $`X,y,v`$. When the $`Z_y`$ normalize $`i\mathfrak u`$ and commute modulo $`i\mathfrak u`$, these are the simultaneous weights of the transposed action on $`(V/\mathfrak u V)^*`$.
