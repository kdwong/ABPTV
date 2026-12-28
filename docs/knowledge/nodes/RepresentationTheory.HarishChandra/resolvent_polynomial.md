---
id: harish_chandra.resolvent_polynomial
title: Finite polynomials for powers of the resolvent
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.resolventPolynomial
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Finite polynomials for powers of the resolvent

**Definition.** For an endomorphism $`A`$ and real $`h`$, put $`P_{0,k}v=v`$ and

$$
 P_{m+1,k}v=v-h\sum_{j=1}^k P_{m,j}Av .
$$

Equivalently, $`P_{m+1,0}=1`$ and $`P_{m+1,k+1}=P_{m+1,k}-hP_{m,k+1}A`$.
