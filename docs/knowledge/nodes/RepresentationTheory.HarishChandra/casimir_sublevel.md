---
id: harish_chandra.casimir_sublevel
title: The spectral subspaces of the compact Casimir
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.casimir_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirSublevel
  declarations:
  - Langlands.HarishChandra.Casimir.sublevel
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The spectral subspaces of the compact Casimir

**Definition.** For complex endomorphisms $`Z_i`$ and $`C_Z=-\sum_iZ_i^2`$ define the spectral subspace below $`r\in\mathbb R`$ by

$$
 V_{\le r}=\sum_{\lambda\in\mathbb R,\space\lambda\le r}
           \ker(C_Z-\lambda I).
$$

No assumption of finite dimension of this subspace is made in the definition.
