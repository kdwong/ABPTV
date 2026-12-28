---
id: affine_group_schemes.faithful_linear_representation_definition
title: Faithful Linear Representation
kind: definition
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.algebraic_group_definition
- affine_group_schemes.affine_general_linear_hopf
verification:
  definition: accepted
  proof: not_applicable
generality:
  reviewed: true
  prompt: "Does the definition allow an arbitrary finite-dimensional representation space $V$ over the base field?"
  verdict: "Yes. $V$ is any finite-dimensional $k$-vector space; the target group scheme is a model of $\\mathrm{GL}(V)$."
tags:
- representation
- definition
- linear-algebraic-groups
---

# Faithful Linear Representation

Let $`k`$ be a field and $`G`$ an
[[node:affine_group_schemes.algebraic_group_definition|algebraic group]]
over $`\mathrm{Spec}\thinspace k`$. A **faithful finite-dimensional
representation** of $`G`$ consists of:

1. a finite-dimensional $`k`$-vector space $`V`$;
2. a scheme-theoretic model of the general linear group
   $`\mathrm{GL}(V)`$, namely a scheme over $`\mathrm{Spec}\thinspace k`$ equipped with a group object structure realizing the functor
   $`R \mapsto \mathrm{GL}_R(V \otimes_k R)`$;
3. a morphism of group schemes $`\rho : G \to \mathrm{GL}(V)`$ over
   $`\mathrm{Spec}\thinspace k`$;
4. the requirement that the underlying morphism of schemes $`\rho`$ is a
   closed immersion.

Equivalently, a faithful finite-dimensional representation exhibits $`G`$
as a closed subgroup scheme of some scheme-theoretic
$`\mathrm{GL}_n`$.

The formal definition requires an isomorphism of the target group scheme
with the existing determinant-localization construction of
$`\mathrm{GL}_{n,k}`$, where $`n=\dim_k V`$. A choice of basis identifies
this group scheme with $`\mathrm{GL}(V)`$. An arbitrary group scheme
does not satisfy this requirement merely by being a group scheme.

This is a definition. The existence assertion is recorded separately in
[[node:linear_algebraic_groups.affine_finite_type_faithful_representation|the embedding theorem]].

The earlier Lean edition contains the formalization in [`FaithfulRepresentation.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/FaithfulRepresentation.lean#L51).
