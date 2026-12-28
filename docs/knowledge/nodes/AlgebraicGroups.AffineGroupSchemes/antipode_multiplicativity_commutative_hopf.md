---
id: affine_group_schemes.antipode_multiplicativity_commutative_hopf
title: Antipode of a Commutative Hopf Algebra Is Multiplicative
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- foundations.hopf_algebras
- affine_group_schemes.antipode_anti_multiplicativity
lean:
  repository: mathlib
  modules:
  - Mathlib.RingTheory.HopfAlgebra.Convolution
  declarations:
  - HopfAlgebra.antipode_mul_distrib
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the hypothesis 'A is a commutative Hopf algebra' the right level — does the statement fail without commutativity?"
  verdict: Commutativity of the coordinate ring gives multiplicativity directly from anti-multiplicativity.
tags:
- antipode
- hopf-algebra
- theorem
- linear-algebraic-groups
---

# Antipode of a Commutative Hopf Algebra Is Multiplicative

Let $`R`$ be a commutative ring and $`A`$ a commutative Hopf algebra over $`R`$
with antipode $`S`$.

**Corollary.** The antipode $`S:A\to A`$ is an $`R`$-algebra homomorphism.

**Proof.** The antipode is $`R`$-linear, and the antipode identity at $`1`$
gives $`S(1)=1`$. By [[node:affine_group_schemes.antipode_anti_multiplicativity|anti-multiplicativity]]
and commutativity, $`S(ab)=S(b)S(a)=S(a)S(b)`$ for all $`a,b\in A`$. $`\square`$

For a separate treatment see [the earlier HopfObjectBridge construction](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/HopfObjectBridge.lean).
