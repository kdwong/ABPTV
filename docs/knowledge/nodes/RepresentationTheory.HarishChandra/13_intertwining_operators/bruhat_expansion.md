---
id: unitary_shimura.bruhat_expansion
title: Shifted Levi maps on the successive Bruhat quotients
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_half_sum
- harish_chandra.jacquet_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatExpansion
  declarations:
  - Langlands.RealCoveringGroups.IsShiftedLeviMap
  - Langlands.RealCoveringGroups.HasBruhatExpansion
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Shifted Levi maps on the successive Bruhat quotients

**Definition.** Let $`B=-A^t`$ be the grading action on $`D^*`$ and $`C_w=-H_{x\circ w}^t`$ the transported action on $`E^*`$. Let $`U\subset D^*`$ be stable under $`B`$. A shifted Levi map modulo $`U`$ is a linear map $`j:E^*\to D^*`$ satisfying

$$
 B j f - j C_w f - \delta j f \in U
$$

on the minimal Levi torsion, with real shift

$$
 \mathrm{Re}\delta=x(w(\xi-(\rho_m-\rho_M)))-x(d_w)-\sum_{\alpha>0}\beta_\alpha x(\alpha).
$$

Here $`w`$ is minimal modulo the Levi Weyl group, $`\beta_\alpha\ge0`$ are integers, and a non-Levi term occurs if $`w=1`$.

The required Bruhat expansion consists of a finite increasing filtration of $`B`$-stable subspaces of $`D^*`$ whose first term annihilates the evaluation kernel and whose last term contains the minimal torsion. Each term after the first is contained in the previous term plus the sum of the images of the Levi torsion under shifted Levi maps modulo that previous term. This hypothesis makes no assertion of semisimplicity.
