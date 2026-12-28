---
id: unitary_shimura.adjoint_differential_spectra
title: Adjoint conjugacy and spectra of the actual representation differential
kind: proposition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_representation_differential
  - unitary_shimura.compact_type_level
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteRepresentationAdjoint
  declarations:
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_lieAdjoint
    - Langlands.RealCoveringGroups.complexifiedFiniteRepresentationDifferential_lieAdjoint
    - Langlands.RealCoveringGroups.hasEigenvalue_complexifiedFiniteRepresentationDifferential_lieAdjoint_iff
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_adjoint_comparisons
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Adjoint conjugacy and spectra of the actual representation differential

Let \(K\) be a finite-dimensional real Lie group and let \(\rho\) be a
smooth representation of \(K\) on a finite-dimensional complex vector
space \(V\). Write \(d\rho\) for the
[[node:unitary_shimura.compact_representation_differential|actual orbit differential]]
and for its complex-linear extension to
\(\mathfrak k_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(K)\).
The adjoint action on this
[[node:unitary_shimura.highest_weight_spectral_comparison|complexification]] is the complex-linear
extension of the differential of \(x\mapsto kxk^{-1}\).

**Proposition.** For every \(k\in K\), every
\(X\in\operatorname{Lie}(K)\), every \(z\in\mathfrak k_{\mathbb C}\),
and every \(v\in V\),
\[
d\rho(\operatorname{Ad}(k)X)(\rho(k)v)
=\rho(k)d\rho(X)v,
\qquad
d\rho(\operatorname{Ad}(k)z)(\rho(k)v)
=\rho(k)d\rho(z)v.
\]
Consequently, for every \(a\in\mathbb C\), the number \(a\) is an
eigenvalue of \(d\rho(\operatorname{Ad}(k)z)\) if and only if it is
an eigenvalue of \(d\rho(z)\).

**Proof.** The representation identity gives
\[
\rho(kxk^{-1})(\rho(k)v)=\rho(k)\rho(x)v.
\]
Differentiate at \(x=1\). The chain rule gives the first equality,
because the differential of conjugation is the adjoint action. The
complex-linear extensions on both sides agree on every pure tensor,
so they agree on the entire complexification. The map \(\rho(k)\)
is invertible, with inverse \(\rho(k^{-1})\), and the second equality
therefore identifies the eigenspaces for every eigenvalue. This proves
the assertion. \(\square\)

**Corollary.** Let \((Z_j)_{j\in J}\) be a family in
\(\operatorname{Lie}(K)\), and let \(D\subseteq\mathfrak k_{\mathbb C}\).
Suppose that every \(iZ_j\) is adjoint-conjugate, up to sign, to a member
of \(D\), and that every member of \(D\) is adjoint-conjugate, up to
sign, to some \(iZ_j\). For every real number \(c\), the representation
\(\rho\) has [[node:unitary_shimura.compact_type_level|level]] at most \(c\)
relative to \((Z_j)\) if and only if \(c\ge0\) and every eigenvalue
of \(d\rho(H)\), for every \(H\in D\), has absolute value at most
\(c\).

**Proof.** The proposition identifies the spectra under adjoint
conjugacy. Negating an endomorphism negates its eigenvalues and preserves
their absolute values. The two comparison assertions therefore give
both implications. \(\square\)
