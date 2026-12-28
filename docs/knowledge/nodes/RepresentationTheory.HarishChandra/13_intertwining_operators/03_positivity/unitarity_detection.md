---
id: unitary_shimura.unitarity_detection
title: Detection of unitarity by compact types
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_types
- unitary_shimura.pseudospherical_extension
- unitary_shimura.invariant_hermitian_forms
- unitary_shimura.distinguished_type_subquotient
- unitary_shimura.joint_action_algebra
- unitary_shimura.normalized_principal_series
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactUnitarityDetection
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.PrincipalSeriesUnitarityDetection
  declarations:
  - Langlands.RealCoveringGroups.IsNonnegativeOnCompactFamily
  - Langlands.RealCoveringGroups.IsNormalizedHermitianForm
  - Langlands.RealCoveringGroups.not_isNonnegativeOnCompactFamily_iff
  - Langlands.RealCoveringGroups.isNonnegativeOnCompactFamily_smul_iff
  - Langlands.RealCoveringGroups.unitarizable_iff_nonnegative_iff_negative_witness
  - Langlands.RealCoveringGroups.DetectsUnitarity
  - Langlands.RealCoveringGroups.DetectsSphericalUnitarity
  - Langlands.RealCoveringGroups.detectsSphericalUnitarity_iff
  - Langlands.RealCoveringGroups.DetectsUnitarity.unitarizable_iff
  - Langlands.RealCoveringGroups.DetectsUnitarity.exists_negative
  - Langlands.RealCoveringGroups.detectsUnitarity_iff_negative
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 13.11, p. 738, and the following paragraph, p. 739
generality:
  reviewed: true
  prompt: Are all Hermitian constituents, the normalization, and the spherical specialization retained?
  verdict: The predicates use the original normalized principal series and its existing distinguished ordinary quotient, quantify over all complex inducing parameters and all normalized invariant Hermitian forms, and specialize literally to the trivial character. The positivity implication in the negative-vector comparison is an explicit hypothesis.
tags:
- unitary-shimura
- unitarity
---

# Detection of unitarity by compact types

Fix the inducing subgroup \(B\), compact subgroup \(K\), compact Cartan
group \(M\), and split Cartan Lie algebra \(\mathfrak a\). Fix a
[[node:unitary_shimura.pseudospherical_types|pseudospherical]] inducing
representation \(\delta\) of \(M\), with its
[[node:unitary_shimura.pseudospherical_extension|distinguished compact extension]]
\(\mu_0\). Write
\(I(\delta,\nu)\) for the existing
[[node:unitary_shimura.normalized_principal_series|normalized principal series]]
and \(J(\delta,\nu)\) for its
[[node:unitary_shimura.distinguished_type_subquotient|distinguished irreducible subquotient]].
The definition applies to both the linear and covering groups; no
genuineness assumption is introduced.

For a finite-dimensional compact representation \(\mu\), define the
\(\mu\)-isotypic subspace by
\[
J(\delta,\nu)[\mu]
=\sum_{f\in\operatorname{Hom}_K(\mu,J(\delta,\nu))}\operatorname{im}f.
\]
When \(\mu\) is irreducible, this is the usual isotypic component.
The formal predicates also allow families of finite-dimensional compact
representations without an irreducibility restriction.

**Definition (normalized form).** A normalized invariant Hermitian form
on \(J(\delta,\nu)\) is a nondegenerate
[[node:unitary_shimura.invariant_hermitian_forms|invariant Hermitian form]]
\(b\) such that
\[
\operatorname{Re}b(v,v)>0
\quad\text{for every }0\ne v\in J(\delta,\nu)[\mu_0].
\]
The existence of such a form is not asserted by this definition.

**Definition (ABPTV 13.11).** Let \(\Sigma\) be a collection of
irreducible compact representations. A Hermitian constituent
\(J(\delta,\nu)\), equipped with a normalized invariant form \(b\),
is **unitary on \(\Sigma\)** if
\[
\operatorname{Re}b(v,v)\geq0
\quad\text{for every }\mu\in\Sigma
\text{ and every }v\in J(\delta,\nu)[\mu].
\]
The collection \(\Sigma\) **detects unitarity for \(\delta\)** if,
for every \(\nu\in\mathfrak a^*_{\mathbb C}\) for which the
distinguished constituent is Hermitian, its normalized invariant form
satisfies
\[
J(\delta,\nu)\text{ is unitarizable}
\quad\Longleftrightarrow\quad
J(\delta,\nu)\text{ is unitary on }\Sigma.
\]
The collection **detects spherical unitarity** if it detects unitarity
for the trivial inducing character, with the trivial compact type as
distinguished type. The formal definition quantifies over every
normalized form and every witness for the existing distinguished
quotient. It makes no additional choice of form or quotient.

**Lemma (positive rescaling).** For every positive real number \(c\),
unitarity on \(\Sigma\) for \(b\) is equivalent to unitarity on
\(\Sigma\) for \(cb\).

**Proof.** For every \(v\), one has
\(\operatorname{Re}(cb)(v,v)=c\operatorname{Re}b(v,v)\).
Multiplication by a positive real number preserves and reflects
nonnegativity. \(\square\)

**Lemma (negative vectors).** Failure of unitarity on \(\Sigma\)
is equivalent to the existence of \(\mu\in\Sigma\) and
\(v\in J(\delta,\nu)[\mu]\) with
\(\operatorname{Re}b(v,v)<0\). Consequently, a detecting family
exhibits such a vector for every nonunitarizable Hermitian constituent.
Conversely, suppose that every normalized form on every unitarizable
constituent is nonnegative on all compact isotypic subspaces. If the
negative-vector condition holds for every nonunitarizable Hermitian
constituent, then \(\Sigma\) detects unitarity.

**Proof.** Negate the universal nonnegativity condition and use
\(\neg(0\leq t)\Longleftrightarrow t<0\) for \(t\in\mathbb R\).
For the converse, the stated hypothesis gives the forward implication.
If a constituent is unitary on \(\Sigma\) but is not unitarizable,
the negative-vector condition contradicts nonnegativity on the
corresponding isotypic subspace. \(\square\)

**Proposition (long intertwining matrices).** Suppose that the parameter
is real and dominant and that the constituent is Hermitian. Assume
[[node:unitary_shimura.distinguished_unitarity_criterion|ABPTV 13.10]].
Express each normalized long intertwiner \(T_\mu\)
in an orthonormal basis of its compact multiplicity space. Under the
identification of its form with the restriction of the normalized form,
the detection equivalence for this constituent is equivalent to
\[
J(\delta,\nu)\text{ nonunitarizable}
\quad\Longrightarrow\quad
\exists\mu\in\Sigma\text{ such that }T_\mu
\text{ has a strictly negative eigenvalue}.
\]

**Proof.** A Hermitian matrix is positive semidefinite if and only if
every eigenvalue is nonnegative, by the finite-dimensional spectral
theorem. Negating this condition gives a strictly negative eigenvalue;
the assertion also holds for a zero-dimensional multiplicity space,
for which both sides of the negated condition are false.
[[node:unitary_shimura.distinguished_unitarity_criterion|ABPTV 13.10]]
gives nonnegativity on the family whenever the constituent is
unitarizable. Conversely, nonnegativity on the family excludes the
negative eigenvalue required for every nonunitarizable constituent.
This proves the equivalence. \(\square\)

The real dominant long-intertwiner criterion is
[[node:unitary_shimura.distinguished_unitarity_criterion|Theorem 13.10]],
which is assumed when used. The definitions above have no
real-parameter restriction and do not assert that a specified family
detects unitarity. In particular, the classical detection theorem
[[node:unitary_shimura.spherical_unitarity_detection|13.23]] remains separate.

The earlier Lean edition contains supporting arguments in [`IntertwinerNegativeEigenvalue.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/IntertwinerNegativeEigenvalue.lean).
