---
id: harish_chandra.lowest_exponent
title: A lowest ordinary exponent on a ray
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_spectrum
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LowestExponent
  declarations:
  - Langlands.HarishChandra.Jacquet.lowest_exponent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A lowest ordinary exponent on a ray

**Lemma.** Suppose $`A`$ acts algebraically on a quotient $`V/U`$ and the quotient has a nonzero eigenform of exponent $`\chi`$. There is a lowest root $`\eta`$ of its minimal polynomial on $`\chi-\mathbb R_{\ge0}`$, and $`\eta`$ occurs on an eigenvector.

**Proof.** Apply the eigenform to the minimal polynomial to obtain its vanishing at $`\chi`$. There are finitely many roots. Choose the one farthest down the ray and divide the polynomial by $`X-\eta`$. By minimality the resulting operator has a nonzero image modulo $`U`$. This image is killed by $`A-\eta`$. $`\square`$
