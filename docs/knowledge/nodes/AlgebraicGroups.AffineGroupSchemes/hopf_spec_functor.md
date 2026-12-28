---
id: affine_group_schemes.hopf_spec_functor
title: Spec Functor on Hopf Algebras
kind: definition
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.coordinate_hopf_algebra_of_group_scheme
- affine_group_schemes.hopf_spec_grpobj_via_yoneda
- foundations.affine_schemes
- foundations.hopf_algebras
lean:
  repository: mathlib
  modules:
  - Mathlib.AlgebraicGeometry.Group.Affine
  declarations:
  - AlgebraicGeometry.hopfSpec
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
generality:
  reviewed: true
  prompt: Is the functor defined for an arbitrary commutative base ring $R$, not
    only a field?
  verdict: Yes. The construction is over any $R \in \mathsf{CommRingCat}$; restricting
    to a field is a special case.
tags:
- hopf-spec
- functor
- definition
- linear-algebraic-groups
---

# Spec Functor on Hopf Algebras

Let $`R`$ be a commutative ring. Denote by $`\mathsf{CHopf}_R`$ the category
of commutative Hopf algebras over $`R`$ and by $`\mathsf{GrpSch}_R`$ the
category of group schemes over $`\mathrm{Spec}R`$.

**Definition.** The contravariant spectrum functor

$$
\mathrm{Spec}:\mathsf{CHopf}_R^{\mathrm{op}}\longrightarrow\mathsf{GrpSch}_R
$$

assigns to $`A`$ the [[node:affine_group_schemes.hopf_spec_grpobj_via_yoneda|group scheme represented by $`A`$]]
and to a Hopf algebra homomorphism $`u:A\to B`$ the morphism
$`\mathrm{Spec}B\to\mathrm{Spec}A`$ induced by $`u`$.
On points with values in any commutative $`R`$-algebra $`C`$, this morphism
sends $`f:B\to C`$ to $`f\circ u`$. Preservation of the coproduct and
counit gives a group homomorphism for convolution. Functoriality
follows from associativity of composition.

For a separate treatment see [the earlier HopfSpec construction](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/HopfSpec.lean) and [the earlier HopfSpecFunctor construction](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/HopfSpecFunctor.lean).
