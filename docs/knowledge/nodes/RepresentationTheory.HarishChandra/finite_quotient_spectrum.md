---
id: harish_chandra.finite_quotient_spectrum
title: Polynomial and ordinary spectrum on a finite dimensional quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteQuotientSpectrum
  declarations:
  - Langlands.HarishChandra.Jacquet.quotient_polynomial
  - Langlands.HarishChandra.Jacquet.finite_ordinary_weights
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial and ordinary spectrum on a finite dimensional quotient

**Lemma.** Let $`A`$ be an endomorphism of a complex vector space $`V`$, preserving a subspace $`U`$ of finite codimension. Some nonzero polynomial $`p`$ satisfies $`p(A)V\subset U`$. The set of numbers $`\mu`$ for which there is a nonzero $`f\in V^*`$ with $`f(U)=0`$ and $`fA=\mu f`$ is finite.

**Proof.** Use the characteristic polynomial of the induced map on $`V/U`$. By Cayley–Hamilton it annihilates the quotient. A functional as in the statement gives $`0=f p(A)=p(\mu) f`$, whence $`p(\mu)=0`$. $`\square`$
