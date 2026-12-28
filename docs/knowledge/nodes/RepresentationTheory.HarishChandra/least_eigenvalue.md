---
id: harish_chandra.least_eigenvalue
title: A bound for the least compact Casimir eigenvalue
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.normalizing_form
- harish_chandra.compact_scale
- harish_chandra.difference_spectrum
- harish_chandra.scaled_bracket
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.LeastEigenvalue
  declarations:
  - Langlands.HarishChandra.Casimir.least_eigenvalue
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A bound for the least compact Casimir eigenvalue

**Theorem.** Let $`W,V`$ be real vector spaces, $`V`$ finite dimensional, with operators $`Y_i,Z_i`$, respectively. Use positive definite inner products on the real duals making their transposes skew symmetric. Suppose $`[Y_i,Y_j]=\sum_k d_{ijk}Y_k`$, $`C_Y=c I`$, $`c\ge1`$ and all real eigenvalues of $`C_Z`$ are at least $`c`$. Suppose $`J:W\to V`$ and $`P_i:W\to V`$ are linear, with $`Z_iP_j=P_jY_i+\sum_k a_{ijk}P_k`$ and $`a_{ijk}=-a_{ikj}`$. Fix $`h`$ such that $`a_{ihk}=0`$ for $`i\ne k`$. For each $`i`$ require

$$
 2a_{ihi}\ge1\quad\text{or}\quad
 \big(a_{ihi}=0\space\land\space(Y_i=0\lor P_i=0)\big).
$$

Let $`q_m`$ be finitely many real forms on $`V`$, with at least one restriction to $`J(W)`$ nonzero. Suppose

$$
 q_m P_i-q_m JY_i=\sum_l e_{iml}q_l J .
$$

Let $`b\ge1`$ bound $`\sum_k |d_{ijk}|`$ and $`1+\sum_l|e_{iml}|`$ for all indices. Let $`L\ge0`$ bound the absolute row sums of the two arrays $`A=-2a`$, $`R_{jl}=-\sum_{i,k}a_{ijk}a_{ikl}`$ together. Write $`n`$ for the number of indices $`i`$. Then

$$
 c\le\left[8\left((n b^2+Lb)^4+nL(b+3)b\left(n(Lb)(L^2 b)+1\right)\right)\right]^2.
$$

**Proof.** Set $`t=c^{-1/2}`$. Normalize all the forms simultaneously and choose $`q`$ from the normalized family with $`\Vert u\Vert=1`$ for $`u=qJ`$. Let $`F_i=t qP_i`$ and $`D_i=tY_i^t`$. The restricted error lemma gives $`\Vert F_i-D_i u\Vert\le t(b-1)`$. The norm identities give contractions, so $`\Vert F_i\Vert\le b`$. The rescaled bracket estimate gives the required commutator bound. In a vanishing grading direction either $`D_i=0`$ or $`F_i=0`$, which gives $`\Vert D_i u\Vert\le tb`$. The difference spectrum theorem supplies the nonnegative eigenvalues. Apply the uniform scale bound and square, using $`t^2c=1`$. $`\square`$
