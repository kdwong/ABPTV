---
id: unitary_shimura.bruhat_shift
title: The strict estimate before cancellation of the modular shifts
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_half_sum
- unitary_shimura.positive_parameter
- unitary_shimura.weyl_exponent
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatShift
  declarations:
  - Langlands.RealCoveringGroups.bruhat_shift
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The strict estimate before cancellation of the modular shifts

**Proposition.** Let $`x`$ and $`\xi`$ be strictly positive on the simple roots and coroots outside the Levi and zero on the Levi simple roots and coroots. Suppose $`w`$ is a minimal representative modulo the Levi Weyl group and $`\mathrm{Re}\mu\le-x(w\rho_M)`$. Let $`\beta`$ be a nonnegative integral combination of positive roots, with some non-Levi term when $`w=1`$. Write $`d_w`$ for the weighted sum of positive roots with negative inverse image. Then

$$
 \mathrm{Re}\mu+x(w(\xi-(\rho_m-\rho_M)))-x(d_w)-x(\beta)
 < x(\xi)-x(\rho_m).
$$

**Proof.** The inequality on $`\mu`$ cancels the Levi term. The identity $`\rho_m-w\rho_m=d_w`$ gives an upper bound $`x(w\xi)-x(\rho_m)-x(\beta)`$. The strict Weyl inequality suffices if $`w\ne1`$. If $`w=1`$ the non-Levi term gives $`x(\beta)>0`$. $`\square`$
