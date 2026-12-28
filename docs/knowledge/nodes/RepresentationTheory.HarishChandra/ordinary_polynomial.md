---
id: harish_chandra.ordinary_polynomial
title: A minimal annihilator detects precisely the ordinary exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.eigenform_polynomial
- harish_chandra.finite_quotient_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.ordinary_polynomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A minimal annihilator detects precisely the ordinary exponents

**Lemma.** Suppose $`U\subset V`$ is stable under $`A`$ and $`V/U`$
is finite dimensional. There exists a nonzero polynomial $`p`$
with $`p(A)V\subseteq U`$ such that the roots of $`p`$ are precisely
the exponents of the eigenforms on $`V/U`$.

**Proof.** Choose an annihilator of least degree. Each eigenform
gives a root by evaluation. For a root $`z`$ write $`p=(X-z)q`$.
By minimality, $`q(A)V`$ is not contained in $`U`$. Choose a form
$`f`$ killing $`U`$ and nonzero on this image. Then $`fq(A)`$
is a nonzero eigenform of exponent $`z`$ and vanishes on $`U`$.
$`\square`$
