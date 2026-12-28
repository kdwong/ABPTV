---
id: harish_chandra.inverse_coefficient
title: Regular coefficients on inverse compact elements
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InverseCoefficient
  declarations:
  - Langlands.HarishChandra.Jacquet.inverseCoefficient
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Regular coefficients on inverse compact elements

**Definition.** For a rational representation $`\rho`$ of $`K`$ on $`V`$ and $`q\in V^*`$ the linear map $`F:V\to\mathbb C[K]`$ sends $`v`$ to the regular function $`F_v(k)=q(\rho(k^{-1})v)`$. Regularity follows from rationality and the antipode.
