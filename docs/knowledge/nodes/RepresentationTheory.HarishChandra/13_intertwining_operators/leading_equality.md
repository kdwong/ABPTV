---
id: unitary_shimura.leading_equality
title: Equality of leading coefficients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.analytic_coefficients
- unitary_shimura.open_cell_formula
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.LeadingEquality
  declarations:
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient.eq
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient.leading_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Equality of leading coefficients

**Lemma.** Let $`m(v,f;t)`$ be scalar analytic matrix coefficients along a one-parameter subgroup with generator $`A`$ and initial pairing $`b`$. Assume $`b(A^n v,f)=b(A^n w,g)`$ for every integer $`n\ge0`$. Then $`m(v,f;t)=m(w,g;t)`$ for every real $`t`$. If $`s(t)m`$ has a limit at $`+\infty`$, these two coefficients have the same limit after multiplication by $`s(t)`$.

**Proof.** Differentiating $`n`$ times gives initial values $`b(A^n v,f)`$ and $`b(A^n w,g)`$. The difference is real analytic with every derivative zero at the origin. The identity theorem on the real line gives equality, and uniqueness of limits proves the second assertion. $`\square`$
