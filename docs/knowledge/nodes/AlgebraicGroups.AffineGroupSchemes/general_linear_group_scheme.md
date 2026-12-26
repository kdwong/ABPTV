---
id: affine_group_schemes.general_linear_group_scheme
title: General Linear Group Scheme GL_n
kind: definition
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.algebraic_group_definition
- affine_group_schemes.coordinate_hopf_algebra_of_group_scheme
lean:
  modules:
    - LanglandsLean.AlgebraicGeometry.Examples.GLn
  declarations:
    - Langlands.AlgebraicGeometry.Examples.GLn.universalMatrix
    - Langlands.AlgebraicGeometry.Examples.GLn.det
    - Langlands.AlgebraicGeometry.Examples.GLn.coordRing
    - Langlands.AlgebraicGeometry.Examples.GLn.over
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the construction stated over an arbitrary base scheme $S$ and arbitrary positive integer $n$?"
  verdict: "Yes. $S$ is any scheme; $n$ is any positive integer (or any nonempty finite index set)."
tags:
- example
- definition
- general-linear-group
- linear-algebraic-groups
---

# General Linear Group Scheme $`\mathrm{GL}_n`$

Let $`n`$ be a positive integer and $`S`$ a scheme. The **general
linear group scheme of rank $`n`$ over $`S`$**, denoted
$`\mathrm{GL}_{n,S}`$, is defined by base change:

$$
\mathrm{GL}_{n,S} \thickspace=\thickspace S \thinspace\times_{\mathrm{Spec}\thinspace \mathbb{Z}}\thinspace \mathrm{Spec}\thinspace \mathbb{Z}[x_{ij}\colon 1 \le i,j \le n]\bigl[\det(x_{ij})^{-1}\bigr],
$$

where $`\mathbb{Z}[x_{ij}]`$ is the polynomial ring in the $`n^2`$
indeterminates $`x_{ij}`$ and the localization inverts the determinant
of the formal $`n \times n`$ matrix $`(x_{ij})`$. Its coordinate Hopf
algebra is generated over the base by the entries $`x_{ij}`$ and by
$`\det^{-1}`$, with the **matrix-multiplication Hopf structure**:

$$
\Delta(x_{ij}) \thickspace=\thickspace \sum_{k=1}^{n} x_{ik} \otimes x_{kj}, \qquad
\varepsilon(x_{ij}) \thickspace=\thickspace \delta_{ij}, \qquad
S(x_{ij}) \thickspace=\thickspace (\det)^{-1} \cdot C_{ji},
$$

where $`C_{ji}`$ is the $`(j, i)`$-cofactor of $`(x_{ij})`$ (so that
$`(S(x_{ij}))`$ is the formal matrix inverse of $`(x_{ij})`$).

The structure morphism $`\mathrm{GL}_{n,S} \to S`$ is affine and
locally of finite type. Hence $`\mathrm{GL}_{n,S}`$ is an
[[node:affine_group_schemes.algebraic_group_definition|algebraic group]]
over $`S`$; it is smooth of relative dimension $`n^2`$ and is, for
$`n \ge 2`$, non-commutative. Its functor of points is identified by
[[node:affine_group_schemes.general_linear_group_scheme_points|the GL_n points formula]].

The group scheme $`\mathrm{GL}_n`$ is the target of the
[[node:linear_algebraic_groups.embedding_theorem|embedding theorem]]:
every algebraic group over a field is a closed subgroup of some
$`\mathrm{GL}_n`$. The closed subgroup
[$`\mathrm{SL}_n = \ker(\det)`$](https://github.com/Langlandsproject/Langlands/blob/64203c5ffe43d9cb599d3b13b68237fbae150c77/docs/knowledge/nodes/AlgebraicGroups.LinearAlgebraicGroups/basic_examples.md),
together with subgroups of $`\mathrm{GL}_n`$ cut out by symmetry
conditions, gives rise to the classical group schemes.


## Hopf structure on the existing affine-base construction

Let $`R`$ be a commutative ring and let $`n`$ be a nonnegative integer.
The existing ring $`R[X_{ij}][\det(X)^{-1}]`$ carries the Hopf structure
displayed above. Applying the existing spectrum group-object
construction equips the original scheme over $`\mathrm{Spec}R`$
with its general linear group structure. The original coordinate ring,
scheme, and structure morphism are retained. The construction agrees
with the determinant-localization group scheme used in the reused
embedding theorem; the two group objects are definitionally equal.

These affine-base Hopf and group-object constructions are supplied in
`GeneralLinearHopf.lean`. The general-base and smoothness assertions
above are not certified merely by adding these constructions.

The checked Hopf structure and its comparison on the original affine-base
coordinate ring are recorded in [[node:affine_group_schemes.affine_general_linear_hopf|the affine-base Hopf comparison]].
