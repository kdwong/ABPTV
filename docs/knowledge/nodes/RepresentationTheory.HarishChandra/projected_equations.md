---
id: harish_chandra.projected_equations
title: Regular ratios from a single coefficient of a finite space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.rational_linear_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ProjectedEquations
  declarations:
  - Langlands.HarishChandra.projected_equations
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular ratios from a single coefficient of a finite space

Suppose $`A_d(z),B_d(z)`$ are endomorphisms of a finite-dimensional
space with entries in a specified algebra of scalar functions.
At $`x`$, suppose every solution of $`XA_d=B_d X`$ for all $`d`$ is
determined by one fixed coefficient $`f(Xu)`$. For any family of
solutions $`X(z)`$ on a set of parameters and any $`v,g`$, there
exist functions $`p,q`$ in the given algebra with $`p(x)\ne0`$
and $`p(z)g(X(z)v)=q(z)f(X(z)u)`$ throughout that set.

**Proof.** Adjoin the specified coefficient to the system of
entries of $`XA_d-B_d X`$. The new system has zero homogeneous
kernel at $`x`$. Elimination with pivots nonzero at $`x`$ gives
the asserted formula. $`\square`$
