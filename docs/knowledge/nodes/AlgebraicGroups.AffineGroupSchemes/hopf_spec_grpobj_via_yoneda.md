---
id: affine_group_schemes.hopf_spec_grpobj_via_yoneda
title: Group Object Structure on Spec A via Yoneda
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.algebra_homs_form_group_under_convolution
- affine_group_schemes.spec_representability_via_global_sections
- affine_group_schemes.affine_group_scheme_definition
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.AlgHomPointsPresheaf
  declarations:
  - Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.pointsPresheaf
  - Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.hopfSpecGrpObj
  - Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.specObjOver
  - Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.gammaAlgHom
  - Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.gammaAlgebra
  - Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.overGammaMap
  - Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.pointsObj
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Is the construction stated for an arbitrary commutative base ring R?
  verdict: Yes. The Yoneda + convolution argument works over any commutative R; specialization
    to a field is a special case.
tags:
- hopf-spec
- yoneda
- theorem
- linear-algebraic-groups
---

# Group Object Structure on $`\mathrm{Spec}\thinspace A`$ via Yoneda

Let $`R`$ be a commutative ring and $`A`$ a commutative Hopf algebra over $`R`$.

**Theorem.** There is a canonical [[node:affine_group_schemes.affine_group_scheme_definition|affine group scheme]]
over $`\mathrm{Spec}R`$ with underlying scheme $`\mathrm{Spec}A`$.

**Proof.** For every $`R`$-scheme $`T`$, the
[[node:affine_group_schemes.spec_representability_via_global_sections|universal property of the affine spectrum]]
identifies $`\mathrm{Hom}_R(T,\mathrm{Spec}A)`$ with
$`\mathrm{Hom}_{R\text{-alg}}(A,\Gamma(T,\mathcal O_T))`$.
The latter set is a [[node:affine_group_schemes.algebra_homs_form_group_under_convolution|group under convolution]].
For a morphism $`T'\to T`$, pullback of global sections is an algebra
homomorphism. Postcomposition by this map preserves the product and
identity by the formulas for convolution and the counit. The group law
is therefore natural in $`T`$. By the Yoneda lemma and representability
of products by fibre products over $`\mathrm{Spec}\thinspace R`$, the
product, identity and inverse determine unique scheme morphisms.
The group axioms hold on all $`T`$-points, hence as morphism identities.
$`\square`$
