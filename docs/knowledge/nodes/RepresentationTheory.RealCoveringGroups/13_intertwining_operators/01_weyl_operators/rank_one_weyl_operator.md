---
id: unitary_shimura.rank_one_weyl_operator
title: "Rank-one Weyl operators and their ordered products"
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.notation
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
  declarations:
    - Langlands.RealCoveringGroups.normalizedWeylFactor
    - Langlands.RealCoveringGroups.weylWordOperator
    - Langlands.RealCoveringGroups.WeylWordRegular
    - Langlands.RealCoveringGroups.genericCartanParameter
verification:
  definition: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equations (13.1)-(13.5), pp. 736-737
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The ordered products retain every preceding reflection and their explicit ordinary domains. The definitions apply to arbitrary representations; unitarity is needed only for the separate assertions about adjoints and positivity."
tags:
  - unitary-shimura
  - abptv
---

# Rank-one Weyl operators and their ordered products

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equations (13.1)-(13.5), pp. 736-737. These are the paper's rank-one Weyl factors, their parameter-dependent products, and the relations used for the standard operators.

Let $`W`$ be a finite Weyl group with chosen simple reflections and let
$`\sigma:W\to\mathrm{U}(E)`$ be a unitary representation on a
finite-dimensional complex Hermitian space $`E`$. For a simple reflection
$`s_\alpha`$, write $`S=\sigma(s_\alpha)`$. For $`z\in\mathbb C\setminus\lbrace-1\rbrace`$, define

$$
R(S,z)=\frac{I+zS}{1+z}.
$$

Since $`S^2=I`$, the maps $`P_+=(I+S)/2`$ and $`P_-=(I-S)/2`$
are orthogonal projections onto the $`+1`$ and $`-1`$ eigenspaces, and

$$
R(S,z)=P_++\frac{1-z}{1+z}P_-.
$$

Indeed $`S^*=S^{-1}=S`$, the projection identities follow by expansion,
and the displayed formula follows after multiplying by $`1+z`$.

For $`x\in\mathbb R`$ with $`x\ne-1`$, $`R(S,x)`$ is self-adjoint.
If the $`-1`$ eigenspace is nonzero, then

$$
R(S,x)\text{ is positive semidefinite}\quad\Longleftrightarrow\quad -1<x\leq1.
$$

If that eigenspace is zero, $`R(S,x)=I`$ for every allowed $`x`$.
These assertions follow by writing a vector as its orthogonal $`+1`$
and $`-1`$ components and observing that $`(1-x)/(1+x)\geq0`$
holds precisely on the stated interval.

Fix a reduced expression $`w=s_{\alpha_r}\cdots s_{\alpha_1}`$, and put
$`w_i=s_{\alpha_i}\cdots s_{\alpha_1}`$, with $`w_0=1`$ in this paragraph
only. For positive constants $`\tau_\alpha`$, define

$$
A_{\sigma,\tau}(\underline w,\nu)=
R\bigl(\sigma(s_{\alpha_r}),\tau_{\alpha_r}\langle w_{r-1}\nu,\alpha_r^\vee\rangle\bigr)
\cdots
R\bigl(\sigma(s_{\alpha_1}),\tau_{\alpha_1}\langle\nu,\alpha_1^\vee\rangle\bigr).
$$

Here $`\underline w`$ denotes the specified expression. The expression is
defined only when every denominator is nonzero. The empty product is $`I`$.
For the linear group put $`\tau_\alpha=1`$; for the nonlinear comparison
put $`\tau_\alpha=2`$ at metaplectic roots and $`1`$ at the remaining roots.
Independence of the reduced expression is not included in this definition.

For the rational interpretation choose a rational basis $`(b_j)`$ of the coroot
space $`Y`$ and put $`F=\mathrm{Frac}(\mathbb C[X_j])`$. The universal
parameter sends $`b_j`$ to $`X_j`$. The same product, after extending the
representation to $`F`$, is the rational operator-valued function. Every
denominator is a polynomial with constant term $`1`$, including after the
preceding reflections, and is therefore nonzero. This nonvanishing is proved
by `weylWordRegular_generic`. The complex-linear dual of
$`\mathbb C\otimes_{\mathbb Q}Y`$ restricts to the rational-linear maps
$`Y\to\mathbb C`$; `parameter_comp_baseChange` identifies the transpose of
a scalar-extended map with precomposition on these restrictions.

The projections above commute because they belong to a single involution.
No assertion that products belonging to different simple reflections are
positive semidefinite is made. Positivity of the long operator is supplied
by its interpretation as an invariant Hermitian form.
