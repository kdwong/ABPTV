---
id: harish_chandra.spectral_product
title: An annihilating polynomial on a scalar compact eigenspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.direction_bound
- harish_chandra.finite_spectral_forms
- harish_chandra.quadratic_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SpectralProduct
  declarations:
  - Langlands.HarishChandra.Casimir.spectral_product
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An annihilating polynomial on a scalar compact eigenspace

**Proposition.** Let $`Z_i`$ act on a finite-dimensional real space with scalar compact Casimir $`c\le b`$, and suppose their transposes are skew-symmetric for a positive scalar product. Write $`T=\sum_i t_i Z_i`$. Suppose every nonnegative eigenvalue $`r`$ of $`-T^2`$ has integral square root. If $`L`$ contains all such squares with square root at most $`(\sum_i |t_i|)\sqrt{\max(b,0)}`$, then $`Q_L(T)=0`$.

**Proof.** The transpose of $`T`$ is skew-symmetric for the given scalar product. Expand each linear form in eigenforms of the negative square. For each nonzero term the eigenvalue occurs on the original space and the bound on its square root follows from the preceding estimate on the dual. The corresponding quadratic factor kills this term. The dual separates vectors, which proves the assertion. $`\square`$
