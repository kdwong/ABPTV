---
id: unitary_shimura.finite_representation_cartan_weights
title: Weights and spectra of the actual differentiated representation
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.differentiated_finite_representation
  - unitary_shimura.adjoint_differential_spectra
  - unitary_shimura.compact_type_level
  - unitary_shimura.periodic_compact_spectrum
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationCartanWeights
  declarations:
    - Langlands.RealCoveringGroups.hasEigenvalue_complexifiedFiniteRepresentationDifferential_iff_exists_weight
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_weight_bounds_of_adjoint_comparisons
    - Langlands.RealCoveringGroups.weight_eq_int_div_two_of_adjoint_comparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Weights and spectra of the actual differentiated representation

Let \(K\) be a finite-dimensional real Lie group and let \(\rho\) be a
smooth representation on a finite-dimensional complex vector space
\(V\). Let \(\mathfrak h\) be a nilpotent complex Lie subalgebra of
\(\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(K)\). Restrict the
[[node:unitary_shimura.differentiated_finite_representation|actual differentiated representation]]
to \(\mathfrak h\).

For \(\lambda\in\mathfrak h^*\), its ordinary weight space is
\[
V_\lambda=\{v\in V:d\rho(H)v=\lambda(H)v
\text{ for every }H\in\mathfrak h\}.
\]
An ordinary weight is a functional \(\lambda\) for which
\(V_\lambda\ne0\). Its generalized weight space consists of the vectors
\(v\) such that, for every \(H\in\mathfrak h\), there is an integer
\(N\ge0\) with
\((d\rho(H)-\lambda(H)\operatorname{id})^Nv=0\).

**Proposition.** The set of ordinary weights is finite. For every
\(H\in\mathfrak h\) and every \(a\in\mathbb C\),
\[
a\text{ is an eigenvalue of }d\rho(H)
\quad\Longleftrightarrow\quad
a=\lambda(H)\text{ for some ordinary weight }\lambda.
\]

**Proof.** The generalized-weight decomposition theorem for a
finite-dimensional representation of a nilpotent complex Lie algebra
expresses \(V\) as the direct sum of its nonzero generalized weight
spaces. There are finitely many such spaces. Their associated
functionals are complex linear. By Engel's theorem applied to the
shifted action \(d\rho-\lambda\), every nonzero generalized weight
space contains a nonzero ordinary weight vector. Thus the ordinary
weights are precisely the generalized weights, and form a finite set.

Fix \(H\in\mathfrak h\) and an eigenvalue \(a\) of \(d\rho(H)\).
Its maximal generalized eigenspace is a nonzero \(\mathfrak h\)-submodule.
Apply the generalized-weight decomposition to this submodule. Some
generalized weight space of \(V\) has nonzero intersection with it.
Generalized eigenspaces for distinct eigenvalues are disjoint, so the
corresponding weight \(\lambda\) satisfies \(\lambda(H)=a\).
Conversely, a nonzero vector in \(V_\lambda\) is an eigenvector of
\(d\rho(H)\) with eigenvalue \(\lambda(H)\). This proves the
assertion. \(\square\)

**Corollary.** Let \((Z_j)_{j\in J}\) be a family in
\(\operatorname{Lie}(K)\), and let \(D\subseteq\mathfrak h\). Suppose
that the elements \(iZ_j\) and the members of \(D\) are adjoint-conjugate
up to sign in both directions. For every real number \(c\), the
representation has [[node:unitary_shimura.compact_type_level|level]]
at most \(c\) relative to \((Z_j)\) if and only if
\[
c\ge0,\qquad |\lambda(H)|\le c
\quad\text{for every }H\in D
\text{ and every ordinary weight }\lambda.
\]

**Proof.** The
[[node:unitary_shimura.adjoint_differential_spectra|actual adjoint spectral comparison]]
identifies the level condition with the absolute eigenvalue bounds on
the members of \(D\). The proposition identifies those eigenvalues
with the ordinary weight evaluations. \(\square\)

**Corollary (Half-integrality).** Suppose that \(\gamma_j:\mathbb R\to K\)
are smooth one-parameter subgroups with \(\gamma_j(4\pi)=1\), and put
\(Z_j=\gamma_j'(0)\). Let \(D\subseteq\mathfrak h\), and suppose that
each \(H\in D\) is adjoint-conjugate, up to sign, to some \(iZ_j\).
Then every ordinary weight \(\lambda\) satisfies
\[
\lambda(H)\in\tfrac12\mathbb Z\subseteq\mathbb C
\qquad(H\in D).
\]

**Proof.** The proposition identifies \(\lambda(H)\) as an eigenvalue
of the actual differential at \(H\). Adjoint conjugacy identifies that
eigenvalue, up to sign, with an eigenvalue of \(d\rho(iZ_j)\).
The [[node:unitary_shimura.periodic_compact_spectrum|periodic spectral theorem]]
places the latter eigenvalue in \(\tfrac12\mathbb Z\). This set is
stable under negation, which proves the assertion. \(\square\)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiniteRepresentationCartanWeights.lean#L126) includes supplementary proofs for this entry.
