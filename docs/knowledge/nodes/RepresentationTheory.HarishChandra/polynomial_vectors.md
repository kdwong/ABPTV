---
id: harish_chandra.polynomial_vectors
title: The subspace of vector polynomial functions on the line
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.vector_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialVectors
  declarations:
  - Langlands.HarishChandra.polynomialVectors
  - Langlands.HarishChandra.polynomialVectors.constant
  - Langlands.HarishChandra.polynomialVectors.post
  - Langlands.HarishChandra.polynomialVectors.parameter
  - Langlands.HarishChandra.polynomialVectors.finite
  - Langlands.HarishChandra.polynomialVectors.divide
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The subspace of vector polynomial functions on the line

**Definition.** For a complex vector space $`V`$ denote by
$`\mathcal P(V)`$ the subspace of functions $`\mathbb C\to V`$ spanned
by $`t\mapsto t^n v`$ for $`n\geq0`$, $`v\in V`$.

**Lemma.** This space contains the constants and is preserved by
multiplication by $`t`$ and composition with a fixed linear map.
Every member has finite-dimensional span of values. For
$`x\in\mathcal P(V)`$ there is $`y\in\mathcal P(V)`$ such that
$`x(t)=x(0)+ty(t)`$ for all $`t`$.

**Proof.** Each assertion is preserved by linear combinations.
On $`t^n v`$ the final assertion uses $`y=0`$ if $`n=0`$ and
$`y(t)=t^{n-1}v`$ otherwise. $`\square`$
