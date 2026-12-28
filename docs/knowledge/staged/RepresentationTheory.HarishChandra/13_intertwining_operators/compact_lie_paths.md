---
id: unitary_shimura.compact_lie_paths
title: Compact directions from a real spanning family
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.small_exponential_coordinates
- unitary_shimura.compact_curve_derivative
- harish_chandra.compact_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactLiePaths
  declarations:
  - Langlands.RealCoveringGroups.IsCompactRealForm.compact_directions
---

# Compact directions from a real spanning family

**Proposition.** Suppose $`r:C\to K`$ is a compact real form with $`C`$ a finite-dimensional real Lie group. Let $`Y_j`$ be a finite real spanning family of $`\mathrm{Lie}C`$, and let $`Z_j\in\mathrm{Lie}K`$ agree with $`Y_j`$ on differentials of all restricted regular functions at $`1`$. Then the $`Z_j`$ give the compact directions for the restriction algebra. More precisely, each $`Z_j`$ is realized by a tangent curve at every $`k\in C`$. For each neighborhood $`U`$ of $`1`$ and each $`\epsilon>0`$, every $`k`$ sufficiently close to $`1`$ can be joined to $`1`$ inside $`U`$ by a path with constant coefficients $`a_j`$, $`\sum_j|a_j|\le\epsilon`$, in these directions.

**Proof.** At $`k`$ take $`t\mapsto k\exp(tY_j)`$. For the second assertion take $`X=\sum_j a_j Y_j`$ as in the small exponential coordinates lemma and use $`t\mapsto\exp(tX)`$. By linearity the derivation $`\sum_j a_jZ_j`$ agrees at $`1`$ with the differential in direction $`X`$. Apply the translated exponential derivative formula. $`\square`$
