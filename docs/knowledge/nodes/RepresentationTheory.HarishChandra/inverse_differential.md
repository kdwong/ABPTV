---
id: harish_chandra.inverse_differential
title: Differentiation of an inverse coefficient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inverse_coefficient
- harish_chandra.invariant_coefficient
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InverseCoefficient
  declarations:
  - Langlands.HarishChandra.Jacquet.inverseCoefficient_point
  - Langlands.HarishChandra.Jacquet.inverseCoefficient_derivative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Differentiation of an inverse coefficient

**Proposition.** Let $`(\rho,\sigma)`$ be an algebraic $`(\mathfrak g,K)`$-module. For a left-invariant compact derivation $`Y`$ and $`F_v(k)=q(\rho(k^{-1})v)`$,

$$
 Y F_v(k)=-q(\sigma(Y)\rho(k^{-1})v).
$$

**Proof.** By complete reducibility extend the restriction of $`q`$ on a finite compact submodule containing $`v`$ and $`\sigma(Y)\rho(k^{-1})v`$ to a compact finite form. The coefficient is unchanged. Apply the contragredient differential at the identity to the left translate of that coefficient. $`\square`$
