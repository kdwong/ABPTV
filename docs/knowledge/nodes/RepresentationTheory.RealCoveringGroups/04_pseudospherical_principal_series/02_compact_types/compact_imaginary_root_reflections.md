---
id: unitary_shimura.compact_imaginary_root_reflections
title: Reflections in compact imaginary roots
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_spectral_comparison
  - unitary_shimura.cartan_decomposition
  - unitary_shimura.long_root_compact_adjoint
  - unitary_shimura.central_double_cover_definition
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactImaginaryRootReflection
  declarations:
    - Langlands.RealCoveringGroups.exists_normalized_compact_conjugate_root_triple
    - Langlands.RealCoveringGroups.exists_preimageIdentity_adjoint_eq_compact_root_reflection
    - Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_coroots_of_compact_root_reflection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Reflections in compact imaginary roots

Let \(\mathfrak g\) be a finite-dimensional semisimple real Lie
algebra, let \(\vartheta\) be a Cartan involution, and put
\(\mathfrak k=\mathfrak g^{\vartheta}\). Let
\(\mathfrak b\) be a stable real Cartan subalgebra and let
\(\delta\) be a compact imaginary root of
\(\mathfrak b_{\mathbb C}\). Thus \(\delta\) is fixed by the
induced involution on the dual Cartan, and its root space is contained
in \(\mathfrak k_{\mathbb C}\). Write \(H_\delta=\delta^\vee\)
for its canonical coroot. Complex conjugation is taken with respect to
the original real Lie algebra \(\mathfrak g\).

**Lemma (Compact normalization).** There exist \(U,V,Z\in\mathfrak k\)
such that \(H_\delta=iZ\) and
\[
E=U+iV\in\mathfrak g_{\mathbb C,\delta},\qquad
F=-U+iV\in\mathfrak g_{\mathbb C,-\delta}
\]
satisfy
\[
[H_\delta,E]=2E,\qquad [H_\delta,F]=-2F,\qquad
[E,F]=H_\delta.
\]

**Proof.** Choose a nonzero vector \(e\) in the \(\delta\)-root
space. Then \(\overline e\) belongs to the opposite root space.
Let \(B\) be the Killing form, extended complex bilinearly. Its
negative definiteness on \(\mathfrak k\) gives
\(B(e,-\overline e)>0\). Since
\(H_\delta\in i\mathfrak k\), one also has
\(B(H_\delta,H_\delta)>0\). The root-space bracket formula
therefore gives \([e,-\overline e]=cH_\delta\) with \(c>0\).
Replace \(e\) by \(c^{-1/2}e\), and put \(f=-\overline e\).
Then \([e,f]=H_\delta\). Write \(e=U+iV\), and put
\(Z=2[U,V]\). The bracket identity gives \(H_\delta=iZ\),
and the root-space relations give the remaining identities.
\(\square\)

Let \(p:\widetilde G\to G\) be a smooth central double cover of
finite-dimensional real Lie groups with semisimple Lie algebras.
Suppose that \(G\) admits a faithful smooth real matrix
representation. Let \(\Theta\) be a smooth automorphism with
smooth inverse whose differential is a Cartan involution. Write
\(\vartheta\) for the involution on
\(\mathfrak g=\operatorname{Lie}(\widetilde G)\) characterized by
\(dp\circ\vartheta=d\Theta\circ dp\), and put
\(\widetilde K=p^{-1}(G^\Theta)\).

**Proposition.** For every compact imaginary root \(\delta\) of
a stable real Cartan \(\mathfrak b\subseteq\mathfrak g\), there
exists \(k\in\widetilde K^0\) such that
\[
\operatorname{Ad}(k)h=h-\delta(h)\delta^\vee
\qquad(h\in\mathfrak b_{\mathbb C}).
\]
Thus the reflection in \(\delta\) is realized in the original
compact identity component.

**Proof.** Use the preceding normalization and put \(Y=E-F=2U\).
Then \(Y\) is a real element of \(\mathfrak k\). The root-space
relations give, for every \(h\in\mathfrak b_{\mathbb C}\),
\[
[Y,h]=-\delta(h)(E+F),\qquad
[Y,[Y,h]]=-2\delta(h)H_\delta,\qquad
[Y,[Y,[Y,h]]]=-4[Y,h].
\]
The exponential adjoint identity consequently gives
\[
\operatorname{Ad}\!\left(\exp\left(\frac\pi2Y\right)\right)h
=h+\frac12[Y,[Y,h]]
=h-\delta(h)H_\delta.
\]
The path \(t\mapsto\exp(tY)\) belongs to
\(\widetilde K\), by compatibility of the covering differential
with the involutions, and starts at the identity. Therefore
\(k=\exp(\pi Y/2)\) belongs to \(\widetilde K^0\).
This completes the proof.

**Corollary.** The same element \(k\) satisfies
\[
\operatorname{Ad}(k)\gamma^\vee=(s_\delta\gamma)^\vee
\]
for every root \(\gamma\) of \(\mathfrak b_{\mathbb C}\), where
\(s_\delta\) denotes the root reflection.

**Proof.** Apply the proposition to \(h=\gamma^\vee\), and use
the defining coroot-reflection identity
\[
(s_\delta\gamma)^\vee
=\gamma^\vee-\langle\delta,\gamma^\vee\rangle\delta^\vee.
\]
This proves the assertion. \(\square\)
