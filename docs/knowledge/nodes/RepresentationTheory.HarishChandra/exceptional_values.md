---
id: harish_chandra.exceptional_values
title: Finitely many exceptional parameter values
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.spectral_line
- harish_chandra.regular_vectors
- harish_chandra.regular_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ExceptionalValues
  declarations:
  - Langlands.HarishChandra.finite_zero_coefficient
  - Langlands.HarishChandra.HasRegularValue.of_finite_exception
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finitely many exceptional parameter values

**Lemma.** Let $`R`$ be the polynomial functions on the complex line. Suppose $`z_0\in S\subseteq\mathbb C`$ and $`v_z`$ lies in a fixed finite-dimensional subspace of a complex vector space $`V`$ for every $`z`$. Suppose $`v_z\ne0`$ for $`z\in S`$ and $`c:\mathbb C\to\mathbb C`$ satisfies the following condition. For each $`\ell\in V^*`$ there exist polynomials $`p,q`$ with $`p(z_0)\ne0`$ and

$$
 p(z)\ell(v_z)=q(z)c(z)\qquad(z\in S).
$$

Then $`c`$ vanishes at only finitely many points of $`S`$.

**Proof.** Use [[node:harish_chandra.regular_vectors|finitely many coordinate forms]] separating the vectors $`v_z`$. At each zero of $`c`$ in $`S`$, at least one of the corresponding nonzero polynomials $`p`$ must vanish. A finite union of finite zero sets is finite. $`\square`$

**Lemma.** Suppose $`E\subseteq\mathbb C`$ is finite and $`x\notin E`$. A regular value along $`S\setminus E`$ at $`x`$ is a regular value along $`S`$ at $`x`$.

**Proof.** Multiply numerator and denominator by $`\prod_{a\in E}(z-a)`$. The polynomial identity holds on $`E`$ and the denominator remains nonzero at $`x`$. $`\square`$
