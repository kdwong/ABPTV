---
id: unitary_shimura.weyl_ordinary
title: Descent to the inducing slope for an ordinary exponent
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.slope_descent
- unitary_shimura.shortest_slope
- harish_chandra.ordinary_reflection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.WeylOrdinary
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_ordinary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Descent to the inducing slope for an ordinary exponent

**Theorem.** Suppose that the minimal walls exist for all simple restricted roots. Let $`Z_y`$ denote the complex split directions and $`r(y)`$ the half trace of the minimal radical. Suppose that the slope $`\zeta`$ is parabolically positive with simple Levi roots $`J`$. Assume that

$$
 c(y)+z\langle y,v\zeta\rangle
$$

is an ordinary weight for a countably spanned family of algebraic modules at uncountably many parameters. Then there exist $`w\in W`$ and a function $`C`$ with the following properties.

* $`w\zeta=v\zeta`$ and $`w`$ sends every positive Levi root to a positive root.
* $`C(yw)=c(y)-r(y)`$ for every $`y`$.
* $`C(y)+r(y)+z\langle y,\zeta\rangle`$ is an ordinary weight at uncountably many parameters.

**Proof.** Choose the representative of least inversion number. Subtract the minimal half trace from the constant term. The simple reflection theorem for ordinary forms transforms this corrected term by ordinary precomposition whenever the slope changes. The Weyl descent lemma removes all the reflections of a reduced expression. $`\square`$
