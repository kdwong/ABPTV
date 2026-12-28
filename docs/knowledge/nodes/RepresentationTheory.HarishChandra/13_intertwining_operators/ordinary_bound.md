---
id: unitary_shimura.ordinary_bound
title: The least ordinary exponent at the grading element
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_ordinary
- unitary_shimura.tempered_descent
- harish_chandra.full_evaluation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.OrdinaryBound
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.ordinary_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The least ordinary exponent at the grading element

Let $`V_z=I_P(E,\nu_z)`$ satisfy the hypotheses of descent at the inducing slope. Let $`x`$ be the split direction of the central grading $`a`$, $`d_E(a)=\omega`$, and let $`\zeta`$ represent the slope of $`\nu_z`$ on the split summand. Assume the ordinary tempered exponent criterion for $`E`$ and the real character identity of the preceding proposition. Assume that $`x,\xi,\zeta`$ are parabolically positive for the same Levi subsystem. Suppose that all the minimal walls are given.

**Theorem.** Let $`c+zv\zeta`$ occur as an ordinary weight for uncountably many $`z`$, with $`v`$ in the restricted Weyl group. Put $`\chi=\nu_0(a)+\rho_P(a)+\omega`$. Then

$$
 \mathrm{Re}c(x)>\mathrm{Re}\chi
 \quad\text{or}\quad
 c(x)=\chi\space\text{ and }\space v\zeta=\zeta.
$$

**Proof.** Apply Weyl descent to obtain a minimal representative $`w`$ and the corrected constant term $`C`$ satisfying $`C(yw)=c(y)-r(y)`$. At the inducing slope the ordinary form descends to $`E`$. Thus $`C+r-\nu_0-\rho_P`$ is an ordinary exponent of $`E`$. Evaluating at $`x`$ gives $`C(x)+r(x)=\chi`$ because $`a`$ acts by $`\omega`$ on $`E`$. For $`w=1`$ this proves the equality assertion. Otherwise the strict inequality for a descended tempered exponent gives $`\mathrm{Re}\thinspace C(x)<\mathrm{Re}\thinspace C(xw)`$. Adding $`\mathrm{Re}r(x)`$ yields the assertion. $`\square`$
