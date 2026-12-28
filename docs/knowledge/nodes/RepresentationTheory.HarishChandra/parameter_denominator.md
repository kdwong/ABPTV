---
id: harish_chandra.parameter_denominator
title: Clearing a scalar denominator at the origin
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.many_divisions
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ParameterDenominator
  declarations:
  - Langlands.HarishChandra.Jacquet.parameter_denominator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Clearing a scalar denominator at the origin

**Proposition.** Let $`W`$ be a countably spanned complex vector space, $`T`$ an endomorphism, $`L`$ a $`T`$-stable subspace and $`e:W\to V`$ a linear map with $`eT=0`$. Suppose $`f\in L+(T-z)W`$ for uncountably many $`z\in\mathbb C`$. Then there are an integer $`d\ge0`$ and $`y\in W`$ with $`T^dy\in L`$ and $`ey=ef`$.

**Proof.** The quotient $`W/L`$ is countably spanned and $`T`$ acts on it. By the lemma on divisibility, there exists a nonzero polynomial $`p`$ with $`p(T)f\in L`$. Write $`p(X)=X^d q(X)`$ with $`q(0)\ne0`$. Take $`y=q(0)^{-1}q(T)f`$. Since $`eT=0`$ this vector has the required properties. $`\square`$
