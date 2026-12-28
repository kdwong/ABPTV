---
id: harish_chandra.generator_normalization
title: A common normalization on finitely many compact vectors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.scalar_normalization
- harish_chandra.spectral_line
- harish_chandra.regular_vectors
- harish_chandra.finite_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GeneratorNormalization
  declarations:
  - Langlands.HarishChandra.generator_normalization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A common normalization on finitely many compact vectors

**Proposition.** Let $`V`$ be an admissible rational representation of a reductive group $`K`$, and let $`A(z)`$ be $`K`$-endomorphisms indexed by $`z\in\mathbb C`$. Fix $`z_0\in S\subset\mathbb C`$ and a nowhere vanishing scalar function $`c`$ on $`S`$. Suppose that for every $`v\in V`$ and $`f\in V^*`$ there are polynomials $`p,q`$ such that $`p(z_0)\ne0`$ and $`p(z)f(A(z)v)=q(z)c(z)`$ on $`S`$. Fix a finite family $`u_i`$ such that $`A(z_0)u_i\ne0`$ for some $`i`$. For each $`x\in\mathbb C`$ there are a polynomial $`P`$ with $`P(z_0)\ne0`$ and an integer $`m\ge0`$ such that every coefficient of

$$
\frac{P(z)}{c(z)(z-x)^m}A(z)u_i
$$

on $`S\setminus\lbrace x\rbrace`$ has a regular value at $`x`$. At least one of these regular values can be taken to be nonzero.

**Proof.** For each $`i`$ all images of $`u_i`$ lie in one finite-dimensional space by admissibility. Choose linear coordinates on each such space and extend the coordinates to $`V`$. Apply [[node:harish_chandra.scalar_normalization|common scalar normalization]] to the finite family of coordinates. The expansion in these coordinates expresses every other coefficient as a fixed linear combination of polynomials on the punctured set. At least one coordinate polynomial is nonzero at $`x`$. $`\square`$
