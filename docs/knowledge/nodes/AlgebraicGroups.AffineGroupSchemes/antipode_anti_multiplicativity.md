---
id: affine_group_schemes.antipode_anti_multiplicativity
title: Antipode of a Hopf Algebra Is Anti-Multiplicative
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- foundations.hopf_algebras
- affine_group_schemes.coordinate_rings_and_hopf_algebras
- affine_group_schemes.multiplication_is_coalgebra_hom
lean:
  repository: mathlib
  modules:
  - Mathlib.RingTheory.HopfAlgebra.Convolution
  declarations:
  - HopfAlgebra.antipode_mul_antidistrib
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the lemma stated for arbitrary Hopf algebras (no commutativity assumption)?"
  verdict: Anti-multiplicativity holds for every Hopf algebra over a commutative ring.
tags:
- antipode
- hopf-algebra
- theorem
- linear-algebraic-groups
---

# Antipode of a Hopf Algebra Is Anti-Multiplicative

Let $`R`$ be a commutative ring and $`A`$ a Hopf algebra over $`R`$ with
antipode $`S`$, multiplication $`m`$, coproduct $`\Delta`$ and counit $`\varepsilon`$.

**Theorem.** For all $`a,b\in A`$, one has $`S(ab)=S(b)S(a)`$.

**Proof.** On $`\mathrm{Hom}_R(A\otimes_R A,A)`$ take convolution
for the tensor product coalgebra and the given multiplication of $`A`$.
Since [[node:affine_group_schemes.multiplication_is_coalgebra_hom|$`m`$ is a coalgebra homomorphism]],
$`S\circ m`$ is a left inverse of $`m`$ under convolution. Define
$`T(a\otimes b)=S(b)S(a)`$. Writing $`\Delta(a)=\sum a_1\otimes a_2`$
and similarly for $`b`$, one obtains

$$
(m*T)(a\otimes b)
 = \sum a_1 b_1 S(b_2) S(a_2)
 = \varepsilon(b)\sum a_1 S(a_2)
 = \varepsilon(a)\varepsilon(b)1_A.
$$

Thus $`T`$ is a right inverse of $`m`$, so $`S\circ m=T`$. $`\square`$

For a separate treatment see [the earlier HopfObjectBridge construction](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/HopfObjectBridge.lean).
