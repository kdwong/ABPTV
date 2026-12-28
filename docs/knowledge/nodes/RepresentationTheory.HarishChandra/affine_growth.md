---
id: harish_chandra.affine_growth
title: A uniform radius for first-order operators on an affine algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iterated_monomial
- harish_chandra.bounded_generators
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.AffineGrowth
  declarations:
  - Langlands.HarishChandra.Jacquet.affine_decay
  - Langlands.HarishChandra.Jacquet.affine_growth
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A uniform radius for first-order operators on an affine algebra

**Theorem.** Let $`\mathcal A`$ be a finitely generated commutative complex algebra with a submultiplicative seminorm $`p`$ satisfying $`p(1)\le1`$. Let $`(T_i)`$ be a finite family of first-order operators, each a derivation plus multiplication by a fixed element. There is an $`r>0`$ such that for all $`i`$ and every $`f\in\mathcal A`$,

$$
 \lim_{n\to\infty}(r/n)^np(T_i^nf)=0.
$$

**Proof.** Choose finitely many generators on which $`p`$ is at most one. Take a common degree $`d`$ and a common constant $`C\ge1`$ in the estimates for $`T_i1`$ and $`T_ix-xT_i1`$ for all generators $`x`$. For $`f`$ let the degree and constant be $`m`$ and $`B`$. By the iterated monomial bound

$$
 p(T_i^nf)\le B((m+nd+1)C)^n.
$$

For $`n>m`$ take $`r=1/(2(d+1)C)`$. The scaled expression is at most $`B2^{-n}`$. $`\square`$
