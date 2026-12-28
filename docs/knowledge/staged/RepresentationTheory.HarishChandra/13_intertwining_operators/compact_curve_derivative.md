---
id: unitary_shimura.compact_curve_derivative
title: Differentiation of compact coefficients along a translated exponential
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.harish_chandra_modules
- harish_chandra.invariant_coefficient
- unitary_shimura.lie_group_exponential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactCurveDerivative
  declarations:
  - Langlands.RealCoveringGroups.IsCompactRealForm.exponential_derivative
---

# Differentiation of compact coefficients along a translated exponential

**Lemma.** Let $`r:C\to K`$ be a compact real form, and write $`r^*`$ for restriction of regular functions. Let $`Y\in\mathrm{Lie}C`$ and let $`D`$ be the left-invariant algebraic derivation whose value at the identity is the differential in direction $`Y`$. Then for every $`c\in C`$, every real $`t`$, and every regular $`f`$,

$$
 \frac{d}{dt}(r^*f)(c\exp(tY))=(r^*Df)(c\exp(tY)).
$$

**Proof.** At the identity and $`t=0`$ the equality follows from the derivative of the exponential at zero and the stipulated differential comparison. For general $`c,t`$, translate $`f`$ on the left by $`r(c\exp(tY))`$ and use $`\exp((t+s)Y)=\exp(tY)\exp(sY)`$. Left invariance identifies the derivative of this translate with the required value. $`\square`$
