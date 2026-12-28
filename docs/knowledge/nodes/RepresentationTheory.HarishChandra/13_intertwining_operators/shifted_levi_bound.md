---
id: unitary_shimura.shifted_levi_bound
title: Generalized weights of the shifted Levi images
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_exponents
- unitary_shimura.bruhat_shift
- unitary_shimura.bruhat_expansion
- harish_chandra.filtered_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.ShiftedLeviBound
  declarations:
  - Langlands.RealCoveringGroups.IsShiftedLeviMap.bound
  - Langlands.RealCoveringGroups.HasBruhatExpansion.weights
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generalized weights of the shifted Levi images

**Theorem.** Let $`x,\xi`$ be positive exactly off the Levi, with $`x`$ dominant on roots and $`\xi`$ dominant on coroots. Assume Weyl-invariant root multiplicities. Suppose the split operators commute, the Levi generators belong to positive Levi root spaces, including doubled roots and have finite-dimensional span, and the first Levi coinvariants are finite-dimensional with tempered exponents. Put $`r=x(\xi)-x(\rho_m)`$. Then each shifted Levi map sends the full Levi torsion into the span of the lifts of generalized weight vectors of real part below $`r`$. In particular the Bruhat expansion has this bound on each successive quotient above the order-zero term.

**Proof.** Apply the torsion weight estimate to $`x\circ w`$ and the strict inequality for the modular shifts. The theorem on shifted maps passes the estimate to the indicated span. The preceding filtration term itself satisfies the generalized weight relation modulo that term with exponent zero on the operator power, so taking sums proves the assertion. $`\square`$
