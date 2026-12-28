---
id: harish_chandra.coefficient_average
title: A linear form associated to a regular averaging function
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inverse_coefficient
- harish_chandra.compact_real_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.CoefficientAverage
  declarations:
  - Langlands.HarishChandra.Jacquet.coefficientAverage
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A linear form associated to a regular averaging function

**Definition.** Let $`m`$ be a linear form on $`\mathbb C[K]`$, and $`F:V\to\mathbb C[K]`$ linear. For $`h\in\mathbb C[K]`$ define $`\ell_h\in V^*`$ by $`\ell_h(v)=m(hF_v)`$. This depends linearly on $`h`$.
