---
id: harish_chandra.eigenform_polynomial
title: Eigenforms at roots of the minimal polynomial
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_spectrum
- harish_chandra.jacquet_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.EigenformPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.polynomial_of_no_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Eigenforms at roots of the minimal polynomial

**Lemma.** Suppose $`A`$ acts algebraically on $`V/U`$. If the quotient has no eigenform of exponent in $`\chi-\mathbb R_{\ge0}`$, a polynomial nonvanishing on this ray annihilates the quotient.

**Proof.** If $`\eta`$ on the ray were a root of the minimal polynomial $`p`$, then $`q=p/(X-\eta)`$ would give a nonzero operator on the quotient. Choose a linear form $`g`$ there nonzero on its image. Then $`gq(A)`$ is an eigenform at $`\eta`$, a contradiction. $`\square`$
