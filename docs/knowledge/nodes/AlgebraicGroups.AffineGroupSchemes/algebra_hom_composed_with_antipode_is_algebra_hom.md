---
id: affine_group_schemes.algebra_hom_composed_with_antipode_is_algebra_hom
title: Composition with the Antipode Is an Algebra Hom for Commutative Hopf Algebras
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.antipode_multiplicativity_commutative_hopf
lean:
  repository: mathlib
  modules:
  - Mathlib.RingTheory.HopfAlgebra.Convolution
  declarations:
  - HopfAlgebra.antipodeAlgHom
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is this node aligned with the Lean result currently used for affine group coordinate rings?"
  verdict: In the affine case the source is commutative. Thus the antipode itself is an algebra endomorphism.
tags:
- antipode
- algebra-hom
- theorem
- linear-algebraic-groups
---

# Composition with the Antipode Is an Algebra Hom for Commutative Hopf Algebras

Let $`R`$ be a commutative ring, $`A`$ a commutative Hopf algebra over $`R`$
with antipode $`S`$, and $`B`$ a commutative $`R`$-algebra.

**Lemma.** If $`f:A\to B`$ is an $`R`$-algebra homomorphism, then so is $`f\circ S`$.

**Proof.** By [[node:affine_group_schemes.antipode_multiplicativity_commutative_hopf|multiplicativity of the antipode]],
$`S`$ is an $`R`$-algebra homomorphism. The assertion follows by composition. $`\square`$

For a separate treatment see [the earlier HopfObjectBridge construction](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/HopfObjectBridge.lean).
