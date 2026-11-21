---
id: affine_group_schemes.faithful_linear_representation_definition
title: Faithful Linear Representation
kind: definition
status: formalized
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.algebraic_group_definition
- affine_group_schemes.affine_general_linear_hopf
lean:
  modules:
    - LanglandsLean.AlgebraicGeometry.FaithfulRepresentation
  declarations:
    - Langlands.AlgebraicGeometry.FaithfulLinearRepresentation
    - Langlands.AlgebraicGeometry.GeneralLinearGroupSchemeModel
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
generality:
  reviewed: true
  prompt: "Does the definition allow an arbitrary finite-dimensional representation space \\(V\\) over the base field?"
  verdict: "Yes. \\(V\\) is any finite-dimensional \\(k\\)-vector space; the target group scheme is a model of \\(\\operatorname{GL}(V)\\)."
tags:
- representation
- definition
- linear-algebraic-groups
---

# Faithful Linear Representation

Let \(k\) be a field and \(G\) an
[[node:affine_group_schemes.algebraic_group_definition|algebraic group]]
over \(\operatorname{Spec} k\). A **faithful finite-dimensional
representation** of \(G\) consists of:

1. a finite-dimensional \(k\)-vector space \(V\);
2. a scheme-theoretic model of the general linear group
   \(\operatorname{GL}(V)\), namely a scheme over \(\operatorname{Spec}
   k\) equipped with a group object structure realizing the functor
   \(R \mapsto \operatorname{GL}_R(V \otimes_k R)\);
3. a morphism of group schemes \(\rho : G \to \operatorname{GL}(V)\) over
   \(\operatorname{Spec} k\);
4. the requirement that the underlying morphism of schemes \(\rho\) is a
   closed immersion.

Equivalently, a faithful finite-dimensional representation exhibits \(G\)
as a closed subgroup scheme of some scheme-theoretic
\(\operatorname{GL}_n\).

The formal definition requires an isomorphism of the target group scheme
with the existing determinant-localization construction of
$\operatorname{GL}_{n,k}$, where $n=\dim_k V$. A choice of basis identifies
this group scheme with $\operatorname{GL}(V)$. An arbitrary group scheme
does not satisfy this requirement merely by being a group scheme.

This is a definition. The existence assertion is recorded separately in
[[node:linear_algebraic_groups.affine_finite_type_faithful_representation|the embedding theorem]].
