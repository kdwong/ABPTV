---
id: affine_group_schemes.convolution_of_algebra_homs_is_algebra_hom
title: Convolution of Algebra Homomorphisms Is an Algebra Homomorphism
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.algebra_hom_convolution
lean:
  modules:
    - LanglandsLean.AlgebraicGeometry.AlgHomGroup
  declarations:
    - Langlands.AlgebraicGeometry.HopfConvolution.convAlg
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the hypothesis 'B commutative' really essential?"
  verdict: "Yes. For non-commutative B, the convolution of two algebra homs is only a linear map, not generally an algebra hom; the proof uses commutativity of B to interchange middle factors. The hypothesis 'A is a bialgebra' is also essential — the algebra-hom property of Δ is what makes f * g respect multiplication."
tags:
- convolution
- hopf-algebra
- theorem
- linear-algebraic-groups
---

# Convolution of Algebra Homomorphisms Is an Algebra Homomorphism

Let $`R`$ be a commutative ring, $`A`$ an $`R`$-bialgebra with coproduct
$`\Delta`$, and $`B`$ a commutative $`R`$-algebra.

**Theorem.** For any two $`R`$-algebra homomorphisms $`f,g:A\to B`$, their
[[node:affine_group_schemes.algebra_hom_convolution|convolution]]
is an $`R`$-algebra homomorphism.

**Proof.** The coproduct $`\Delta`$ and $`f\otimes g`$ are algebra
homomorphisms. Since $`B`$ is commutative, its multiplication
$`m_B:B\otimes_R B\to B`$ is also an algebra homomorphism. Hence
$`m_B\circ(f\otimes g)\circ\Delta`$ is an algebra homomorphism. $`\square`$
