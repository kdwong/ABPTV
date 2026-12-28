---
id: harish_chandra.line_specialization
title: Nonzero specialization along a spectral line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.algebraic_specialization
- harish_chandra.generator_normalization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineSpecialization
  declarations:
  - Langlands.HarishChandra.line_specialization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonzero specialization along a spectral line

**Theorem.** Let $`V`$ be an admissible rational $`K`$-module for $`K`$ reductive. Suppose that $`\pi_z,\sigma_z`$ are representations of a monoid $`D`$ on $`V`$ with polynomial coefficients on $`\mathbb C`$, and that for each $`d\in D,v\in V`$ all $`\pi_z(d)v`$ lie in one finite-dimensional space. Suppose $`A(z)`$ are $`K`$-endomorphisms intertwining these actions on an infinite set $`S`$. Let $`c`$ be a nonvanishing function on $`S`$. Assume that each coefficient of $`A(z)/c(z)`$ agrees after clearing denominators with a rational function regular at $`z_0\in S`$. Suppose $`u_1,\ldots,u_n`$ generate $`\pi_x`$ and $`A(z_0)u_i\ne0`$ for some $`i`$. There exist a polynomial $`P`$ with $`P(z_0)\ne0`$ and an integer $`m\ge0`$ such that

$$
B=\left.\frac{P(z)}{c(z)(z-x)^m}A(z)\right|_{z=x}
$$

exists coefficientwise as a regular value from $`S\setminus\lbrace x\rbrace`$, is nonzero and intertwines $`\pi_x,\sigma_x`$.

**Proof.** Apply [[node:harish_chandra.generator_normalization|normalization on the generators]]. The punctured parameter set is still infinite and hence Zariski dense in the line. The [[node:harish_chandra.algebraic_specialization|specialization theorem]] applies to the rescaled operators. The prescribed nonzero coefficient gives $`B\ne0`$. $`\square`$
