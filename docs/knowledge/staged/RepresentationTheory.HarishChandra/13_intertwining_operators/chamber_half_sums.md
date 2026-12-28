---
id: unitary_shimura.chamber_half_sums
title: Opposite normalized real exponents
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_trace
- harish_chandra.half_sum_conjugation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberHalfSums
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.normalization
---

# Opposite normalized real exponents

**Proposition.** In the setting of the preceding proposition, take
two opposite split directions $`H_y`$ and $`H'_y=-H_y`$ for $`P`$ and
$`\bar P`$. Assume that a compact Levi element carries the minimal
Levi nilradical in the first chamber to that in the second and
$`H_y`$ to $`H'_{D y}`$ for a surjection $`D`$ preserving evaluation
at $`\rho_M`$. Suppose $`\nu_0`$ has purely imaginary values on
the real split Cartan, and put
$`\nu=\nu_0+\kappa(a,-)`$, where $`\kappa`$ is the ambient Killing
form and $`\kappa(a,H_y)=y(\xi)`$. If $`r,r'`$ are the respective
minimal half traces, then

$$
 \mathrm{Re}(-\nu(H_y)+\rho_P(H_y)-r(y,0))
 =
 \mathrm{Re}(\nu(H'_y)+\rho_{\bar P}(H'_y)-r'(y,0))
 =-y(\xi)-y(\rho_M).
$$

**Proof.** Transport the half sum $`\rho_M`$ to the second
orientation by conjugation. Apply the preceding proposition to
each chamber and cancel the two parabolic half traces against
the corresponding terms in the minimal half traces. Since
$`\nu(H'_y)=-\nu(H_y)`$ and $`\mathrm{Re}\nu(H_y)=y(\xi)`$,
the two expressions have the stated common value. $`\square`$
