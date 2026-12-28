---
id: harish_chandra.period_direction
title: An infinitesimal compact circle is an integral direction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.period_frequency
- harish_chandra.invariant_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PeriodDirection
  declarations:
  - Langlands.HarishChandra.Casimir.period_direction
  - Langlands.HarishChandra.Casimir.period_span
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An infinitesimal compact circle is an integral direction

**Lemma.** Let $`Y\in\mathfrak k`$ be tangent at the identity to a one-parameter subgroup $`\gamma`$ of period $`2\pi`$, in the sense that $`\frac{d}{dt}a(\gamma(t))|_{t=0}=Ya(1)`$ for every regular function $`a`$. Then $`Y`$ is an integral direction. Consequently a finite spanning set of such directions in the real span of the compact family gives integral span.

**Proof.** Suppose $`Ya=\sqrt{-1}\thinspace s a`$ with $`a\ne0`$. Choose $`k`$ with $`a(k)\ne0`$. At any $`t`$, apply the tangent identity to the left translate of $`a`$ by $`k\gamma(t)`$. Left invariance of $`Y`$ gives the differential equation in the preceding lemma for $`f(t)=a(k\gamma(t))`$. The period and the nonzero initial value give the conclusion. The last assertion follows from the definition of integral span. $`\square`$
