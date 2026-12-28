---
id: harish_chandra.finite_averages
title: Compact finiteness of translated regular averages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.coefficient_average
- harish_chandra.compact_mean_invariance
- harish_chandra.inverse_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.CoefficientAverage
  declarations:
  - Langlands.HarishChandra.Jacquet.finite_left_translates
  - Langlands.HarishChandra.Jacquet.finite_averages
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact finiteness of translated regular averages

**Proposition.** Suppose $`m`$ is left invariant on $`\mathbb C[K]`$ and $`F_v(k)=q(\rho(k^{-1})v)`$ for a rational representation $`\rho`$. Then $`\ell_h`$ belongs to the compact finite contragredient for every regular $`h`$.

**Proof.** The orbit of $`h`$ under left translation spans a finite-dimensional space by the finite tensor expression for its comultiplication. For each $`x\in K`$, the contragredient translate of $`\ell_h`$ is $`\ell_{h(x^{-1}\cdot)}`$, by left invariance. Hence these translates span a finite-dimensional subrepresentation. $`\square`$
