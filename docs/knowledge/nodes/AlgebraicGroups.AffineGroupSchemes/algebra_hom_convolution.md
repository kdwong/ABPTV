---
id: affine_group_schemes.algebra_hom_convolution
title: Convolution of Algebra Homomorphisms
kind: definition
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.coordinate_rings_and_hopf_algebras
- foundations.hopf_algebras
- foundations.commutative_algebra
lean:
  repository: mathlib
  modules:
  - Mathlib.RingTheory.Bialgebra.Convolution
  declarations:
  - AlgHom.convMul_def
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the definition stated at the right level — bialgebra source, commutative target — to support the group-structure construction?"
  verdict: "Yes. The bialgebra structure on $A$ provides comultiplication; the commutativity of $B$ is what makes the convolution of two algebra homomorphisms again an algebra homomorphism."
tags:
- convolution
- hopf-algebra
- definition
- linear-algebraic-groups
---

# Convolution of Algebra Homomorphisms

Let $`R`$ be a commutative ring, $`A`$ an $`R`$-bialgebra with coproduct
$`\Delta`$, and $`B`$ a commutative $`R`$-algebra with multiplication $`m_B`$.

**Definition.** For $`R`$-algebra homomorphisms $`f,g:A\to B`$, their
*convolution* is the map

$$
f*g=m_B\circ(f\otimes g)\circ\Delta.
$$

Thus $`(f*g)(a)=\sum f(a_1)g(a_2)`$ if $`\Delta(a)=\sum a_1\otimes a_2`$.
The result is [[node:affine_group_schemes.convolution_of_algebra_homs_is_algebra_hom|an algebra homomorphism]].

For a separate treatment see [the earlier HopfConvolution construction](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/HopfConvolution.lean).
