---
id: harish_chandra.rational_commutant
title: Rational dependence for a family of intertwining equations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.rational_linear_system
- harish_chandra.projected_equations
- harish_chandra.compressed_schur
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalCommutant
  declarations:
  - Langlands.HarishChandra.rational_commutant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational dependence for a family of intertwining equations

**Theorem.** Let $`U`$ be a finite dimensional complex vector space.
Let $`A_d(z)`$ and $`B_d(z)`$ be endomorphisms of $`U`$ indexed by $`d\in D`$
and $`z\in\Omega`$, with coefficients in a subalgebra
$`R\subseteq\mathbb C^\Omega`$. Suppose $`A_d(z_0)=B_d(z_0)`$ for every
$`d`$ and that the common commutant at $`z_0`$ consists of scalars.
Suppose $`T(z)A_d(z)=B_d(z)T(z)`$ on a subset $`S\subseteq\Omega`$. Fix
$`u,v\in U`$, $`f,g\in U^*`$ with $`f(u)\ne0`$. There are $`p,q\in R`$ with
$`p(z_0)\ne0`$ such that

$$
       p(z)g(T(z)v)=q(z)f(T(z)u)\qquad(z\in S).
$$

**Proof.** Impose the linear equations on $`X\in\mathrm{End}(U)`$
given by all the matrix coefficients of $`X A_d-B_d X`$ together with
the linear form $`f(Xu)`$. The common kernel at $`z_0`$ consists of scalar
operators killed by this last form, hence is zero. Use
[[node:harish_chandra.rational_linear_system|linear elimination]]
with $`c(z)=f(T(z)u)`$ and $`h(X)=g(Xv)`$. $`\square`$
