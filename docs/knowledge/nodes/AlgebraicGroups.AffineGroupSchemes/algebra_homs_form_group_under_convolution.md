---
id: affine_group_schemes.algebra_homs_form_group_under_convolution
title: Algebra Homomorphisms Form a Group Under Convolution
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.convolution_of_algebra_homs_is_algebra_hom
- affine_group_schemes.algebra_hom_composed_with_antipode_is_algebra_hom
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.AlgHomGroup
  declarations:
  - Langlands.AlgebraicGeometry.AlgHomGroup.instGroup
  - Langlands.AlgebraicGeometry.AlgHomGroup.convOneAlg
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Is the statement at the right level — Hopf source, commutative target —
    and is the group commutative when the bialgebra is cocommutative?
  verdict: The affine case uses a commutative Hopf algebra and an arbitrary commutative target algebra. Cocommutativity of the source suffices for the group law to be commutative.
tags:
- convolution
- hopf-algebra
- theorem
- linear-algebraic-groups
---

# Algebra Homomorphisms Form a Group Under Convolution

Let $`R`$ be a commutative ring, $`A`$ a commutative Hopf algebra over $`R`$,
and $`B`$ a commutative $`R`$-algebra. Write $`\Delta,\varepsilon,S`$ for the
coproduct, counit and antipode of $`A`$, and $`\eta_B`$ for the structure map of $`B`$.

**Theorem.** The set $`\mathrm{Hom}_{R\text{-alg}}(A,B)`$ is a group under
[[node:affine_group_schemes.algebra_hom_convolution|convolution]].
Its identity is $`\eta_B\circ\varepsilon`$. The inverse of $`f`$ is $`f\circ S`$.

**Proof.** The [[node:affine_group_schemes.convolution_of_algebra_homs_is_algebra_hom|product]]
and [[node:affine_group_schemes.algebra_hom_composed_with_antipode_is_algebra_hom|proposed inverse]]
are algebra homomorphisms. Coassociativity of $`\Delta`$ and associativity
of multiplication in $`B`$ give associativity. The two counit identities
give the identity element. For $`a\in A`$ write $`\Delta(a)=\sum a_1\otimes a_2`$.
The antipode identities give

$$
\sum f(S(a_1))f(a_2)
 = f\left(\sum S(a_1)a_2\right)
 = \eta_B(\varepsilon(a))
 = f\left(\sum a_1S(a_2)\right)
 = \sum f(a_1)f(S(a_2)).
$$

This proves both inverse identities. $`\square`$

**Remark.** For a general Hopf algebra $`A`$ the same formulas apply since
the target $`B`$ is commutative. The group used for affine schemes has
commutative coordinate ring $`A`$.
