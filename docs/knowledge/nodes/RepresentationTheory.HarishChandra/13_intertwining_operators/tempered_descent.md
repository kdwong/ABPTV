---
id: unitary_shimura.tempered_descent
title: Real part of a descended ordinary weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_exponents
- unitary_shimura.weyl_exponent
- unitary_shimura.split_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedDescent
  declarations:
  - Langlands.RealCoveringGroups.HasTemperedExponents.ordinary_descent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Real part of a descended ordinary weight

Let $`x`$ and $`\xi`$ be parabolically positive in the dual chambers with the same Levi subsystem $`J`$. Let $`E`$ satisfy the ordinary tempered exponent criterion for the Levi half sum $`\rho_M`$. Let $`r`$ be the minimal half trace and $`d`$ the value of the inducing character plus the parabolic half trace. Assume

$$
 \mathrm{Re}(d(y)-r(y))=-y(\xi)-y(\rho_M)
$$

for all real split directions $`y`$.

**Proposition.** Suppose $`C+r-d`$ is an ordinary Levi exponent and $`w`$ inverts no positive Levi root. If $`w\ne1`$, then

$$
 \mathrm{Re}\thinspace C(x)<\mathrm{Re}\thinspace C(xw).
$$

**Proof.** The exponent criterion gives $`\mathrm{Re}C(y)=-y(\xi)+\sum_{i\in J}a_i y(\alpha_i)`$ with $`a_i\ge0`$. At $`x`$ the correction is zero. At $`xw`$ it is nonnegative because each $`w\alpha_i`$ is positive. The strict Weyl inequality $`x(w\xi)<x(\xi)`$ completes the proof. $`\square`$
