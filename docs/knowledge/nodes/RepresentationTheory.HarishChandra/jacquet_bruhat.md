---
id: harish_chandra.jacquet_bruhat
title: From the minimal Bruhat filtration to the parabolic exponent bound
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_tests
- harish_chandra.jacquet_spectrum
- harish_chandra.jacquet_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBruhat
  declarations:
  - Langlands.HarishChandra.Jacquet.excludesRay_of_bruhat
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# From the minimal Bruhat filtration to the parabolic exponent bound

**Theorem.** Write $`N_0=N\cup M`$, let $`A`$ preserve $`U`$ and $`ND`$,
and suppose that the action of $`A`$ on $`U/(U\cap ND)`$ has a nonzero
annihilating polynomial. Assume $`M`$ preserves $`ND`$ and that the
$`M`$-adic filtration on $`D/ND`$ is separated. Suppose $`J^*_{N_0}(D)`$
is contained in the last term of a finite filtration of $`D^*`$ whose
first term vanishes on $`U`$ and whose successive quotients are spanned by
generalized eigenvectors of $`-A^t`$ of weights with real part strictly
less than $`-\mathrm{Re}\chi`$. Then the exponent condition excluding
the ray $`\chi-\mathbb R_{\ge0}`$ holds on the ordinary quotient.

**Proof.** By [[node:harish_chandra.jacquet_tests|the filtration lemma]]
each minimal Jacquet functional admits an annihilator on $`U`$ away from
the ray. The functionals killing $`ND`$ among them separate the quotient
by [[node:harish_chandra.jacquet_torsion|the separation lemma]].
Apply [[node:harish_chandra.jacquet_spectrum|the eigenvector criterion]].
$`\square`$

**Remark.** The filtration in the hypothesis is on the minimal Jacquet
module of the full dual. Its existence and the calculation of its
weights for real parabolic induction require separate results.
