---
id: harish_chandra.difference_spectrum
title: The Casimir difference above the least compact eigenvalue
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_spectral_forms
- harish_chandra.dual_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferenceSpectrum
  declarations:
  - Langlands.HarishChandra.Casimir.difference_spectrum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Casimir difference above the least compact eigenvalue

**Theorem.** Suppose the hypotheses of [[node:harish_chandra.dual_difference|the dual difference formula]] hold. Let $`V`$ be finite dimensional with a positive inner product on its real dual making the transposes of the $`Z_i`$ skew symmetric. Suppose every real eigenvalue of $`C_Z`$ is at least $`c`$, where $`C_Y=c I`$ on $`W`$. For every $`t>0`$ and every real form $`q`$ on $`V`$, the list $`(t q P_j)_j`$ is a sum of eigenvectors of the difference operator with distinct nonnegative eigenvalues, allowing zero summands.

**Proof.** Write $`q=\sum_{r\in S}q_r`$ by the finite spectral expansion. For each $`r`$, the corresponding list belongs to the eigenspace for $`t(r-c)`$ by the dual difference formula. The shift is injective and nonnegative on $`S`$. $`\square`$
