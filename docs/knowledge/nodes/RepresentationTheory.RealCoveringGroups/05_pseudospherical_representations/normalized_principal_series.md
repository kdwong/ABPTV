---
id: unitary_shimura.normalized_principal_series
title: The Smooth Normalized Principal Series
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_compact_realization
- unitary_shimura.distinguished_induced_constituent
- unitary_shimura.differentiated_induction
- unitary_shimura.harish_chandra_modules
- unitary_shimura.joint_action_algebra
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
  declarations:
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation
  - Langlands.RealCoveringGroups.contMDiff_normalizedInducingRepresentation
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_comp
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries
  - Langlands.RealCoveringGroups.isAdmissible_normalizedPrincipalSeries
  - Langlands.RealCoveringGroups.isHarishChandraModule_normalizedPrincipalSeries_iff
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_simpleSubquotient_isHarishChandraModule
  - Langlands.RealCoveringGroups.normalizedPrincipalSeriesLieAction
  - Langlands.RealCoveringGroups.exists_distinguished_normalizedPrincipalSeries
verification:
  definition: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Sections 4–5 and Definition 5.5
---

# The Smooth Normalized Principal Series

Let \(G\) be a real Lie group with a compact Lie subgroup \(K\) and a Lie
subgroup \(B\). Suppose that the projection \(m:B\to M\) onto the finite
Cartan component and the logarithm \(\ell:B\to\mathfrak a\) of the split
component are group homomorphisms, with \(\mathfrak a\) written additively.
Fix a finite set \(\Delta^+\) of positive roots and a finite-dimensional
complex representation \(\delta\) of \(M\). Put
\(\rho=\tfrac12\sum_{\alpha\in\Delta^+}\alpha\).

**Definition.** For a complex-valued real-linear parameter \(\nu\), the
normalized inducing representation is
\[
\sigma_\nu(b)=e^{(\nu+\rho)(\ell(b))}\delta(m(b)).
\]
The normalized principal series, with its compact action, consists of the
smooth \(K\)-finite functions satisfying \(f(bg)=\sigma_\nu(b)f(g)\), with
right translation by \(K\). Its complex Lie algebra action is the
[[node:unitary_shimura.differentiated_induction|complexification of differentiated right translation]].

**Lemma.** Suppose \(M\) is discrete, \(\mathfrak a\) is finite
dimensional, \(m\) is continuous, and \(\ell\) is smooth. For every
inducing vector \(v\), the map \(b\mapsto\sigma_\nu(b)v\) is smooth.

**Proof.** The linear functional \(\nu+\rho\) is continuous and smooth
on the finite-dimensional real vector space \(\mathfrak a\). Hence
\(b\mapsto\exp((\nu+\rho)(\ell(b)))\) is smooth. At every \(b\in B\),
the map \(m\) is constant on a neighborhood of \(b\). On that
neighborhood, \(\sigma_\nu(-)v\) is the product of the smooth scalar
factor and the fixed vector \(\delta(m(b))v\). \(\square\)

**Lemma.** If \(G=BK\), the normalized principal series is admissible.

**Proof.** Let \(\tau\) be a smooth irreducible finite-dimensional
representation of \(K\) on \(U\), and write \(V\) for the inducing
space. For a \(K\)-intertwiner \(F\) from \(U\) to the principal series,
put \(E(F)(u)=F(u)(1)\). For \(b\in B\) and \(k\in K\), left equivariance
and the intertwining identity give
\[
F(u)(bk)=\sigma_\nu(b) E(F)(\tau(k)u).
\]
Since every element of \(G\) has the form \(bk\), the map \(F\mapsto E(F)\)
is a linear injection into \(\operatorname{Hom}_{\mathbb C}(U,V)\).
Thus the multiplicity space of \(\tau\) is finite dimensional. \(\square\)

**Proposition.** Suppose \(G=BK\) and \(K\hookrightarrow G\) is a
smooth inclusion. The normalized principal series is a
[[node:unitary_shimura.harish_chandra_modules|Harish-Chandra module]]
if and only if it is finitely generated over \(U(\mathfrak g_{\mathbb C})\)
for its differentiated Lie action. Here \(\mathfrak g_{\mathbb C}\) is
the complexification of the Lie algebra of \(G\).

**Proof.** The compact inclusion has trivial kernel. The compact action
is smooth and locally finite on the space of smooth \(K\)-finite induced
functions. Admissibility follows from the preceding lemma. By the
[[node:unitary_shimura.differentiated_induction|differentiation theorem]],
the complex Lie action satisfies adjoint covariance and agrees on
\(\operatorname{Lie}(K)\) with the compact orbit differential. Thus
finite generation for the enveloping algebra action is the remaining
condition in the definition of a Harish-Chandra module. \(\square\)

**Corollary.** Under the same smooth compact inclusion and product
hypotheses, every simple subquotient of the normalized principal series
for the joint action of $K$ and $\mathfrak g_{\mathbb C}$ is a
Harish-Chandra module.

**Proof.** The differentiation theorem gives the compact differential
identity for every intertwiner from a finite-dimensional smooth compact
representation into the induced space. Smooth local finiteness and
admissibility hold for the compact action of the induced space, and
adjoint covariance holds for its Lie action. The
[[node:unitary_shimura.joint_action_algebra|joint-action subquotient theorem]]
now applies. $\square$

**Proposition.** On any subgroup on which \(\ell\) vanishes, the inducing
action is the pullback of \(\delta\) along \(m\). Assume that there are
smooth factors in \(G=BK\) and that the inducing action is smooth. Suppose
that a smooth compact type \(\mu\) restricts irreducibly to \(B\cap K\),
where its restriction agrees with the pullback of \(\delta\) and where
\(\ell\) vanishes. There is a distinguished simple subquotient for the joint
action of \(K\) and the differentiated Lie algebra, characterized by the occurrence of
\(\mu\) with multiplicity one.

**Proof.** The exponential factor is one wherever \(\ell\) vanishes.
The restriction to \(B\cap K\) is therefore the required compact type.
Apply the [[node:unitary_shimura.distinguished_induced_constituent|distinguished subquotient theorem]]
to the smooth compact realization. \(\square\)

The component homomorphisms and smooth Iwasawa factorization are supplied.
