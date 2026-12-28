---
id: harish_chandra.scalar_normalization
title: Common normalization at one point of a spectral line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.spectral_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.ScalarNormalization
  declarations:
  - Langlands.HarishChandra.primitive_polynomials
  - Langlands.HarishChandra.scalar_normalization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Common normalization at one point of a spectral line

Let $`I`$ be finite and let $`f_i,c`$ be scalar functions on $`\mathbb C`$.
Assume $`z_0\in S\subseteq\mathbb C`$, $`c(z)\ne0`$ for $`z\in S`$,
and $`f_i(z_0)\ne0`$ for at least one $`i`$. Suppose there are
polynomials $`p_i,q_i`$ with $`p_i(z_0)\ne0`$ and
$`p_i(z)f_i(z)=q_i(z)c(z)`$ on $`S`$.

**Lemma.** For a family $`Q_i\in\mathbb C[Z]`$ not identically zero and
any $`x\in\mathbb C`$ there are an integer $`m\ge0`$ and polynomials $`B_i`$
such that $`Q_i=(Z-x)^mB_i`$ for all $`i`$ and $`B_i(x)\ne0`$ for at
least one $`i`$.

**Proof.** Take the smallest order of vanishing at $`x`$ of a nonzero
member and divide by the corresponding power of $`Z-x`$. $`\square`$

**Proposition.** For each $`x`$ there are a single polynomial $`p`$ with
$`p(z_0)\ne0`$, an integer $`m\ge0`$ and polynomials $`B_i`$ such that

$$
  \frac{p(z)}{c(z)(z-x)^m}f_i(z)=B_i(z)
  \qquad(z\in S\setminus\lbrace x\rbrace)
$$

and $`B_i(x)\ne0`$ for at least one $`i`$.

**Proof.** Take $`p=\prod_i p_i`$ and $`Q_i=q_i\prod_{j\ne i}p_j`$.
Then $`pf_i=Q_i c`$ on $`S`$, and some $`Q_i`$ is nonzero by evaluation
at $`z_0`$. Apply the lemma and divide away from $`x`$. $`\square`$
