---
id: harish_chandra.jacquet_spectrum
title: An eigenvector criterion for the exponent estimate
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_estimate
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetSpectrum
  declarations:
  - Langlands.HarishChandra.Jacquet.excludesRay_iff
  - Langlands.HarishChandra.Jacquet.excludesRay_of_tests
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An eigenvector criterion for the exponent estimate

**Proposition.** Suppose $`U\subset D`$ and $`ND`$ are stable under $`A`$,
and some nonzero polynomial in $`A`$ carries $`U`$ into $`ND`$. The
[[node:harish_chandra.jacquet_estimate|exclusion of the ray]]
$`\chi-\mathbb R_{\ge0}`$ is equivalent to the absence of eigenvectors
of those weights in $`U/(U\cap ND)`$.

**Proof.** An annihilator that does not vanish at a weight excludes
that weight. Conversely, choose a nonzero annihilator of least degree.
If $`x-z`$ divides it for $`z=\chi-t`$ on the specified ray, then
$`A-z`$ is injective on the quotient. Cancelling $`x-z`$ produces an
annihilator of smaller degree, a contradiction. $`\square`$

**Corollary.** It suffices that linear forms $`f`$ vanishing on $`ND`$
separate $`U/(U\cap ND)`$ and that for each such test there is a polynomial
$`p_f`$, nonvanishing on the ray, such that $`f(p_f(A)U)=0`$.

**Proof.** On a vector of weight $`z`$ modulo $`ND`$, this identity gives
$`p_f(z)f(v)=0`$. Apply separation and the proposition. $`\square`$
