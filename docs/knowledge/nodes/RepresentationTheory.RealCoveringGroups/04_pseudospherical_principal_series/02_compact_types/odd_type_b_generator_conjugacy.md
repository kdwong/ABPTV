---
id: unitary_shimura.odd_type_b_generator_conjugacy
title: Normalized generators and noncompact imaginary coroots in odd type B
kind: proposition
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.odd_type_b_strongly_orthogonal_family
  - unitary_shimura.normalized_generators_weyl_transport
  - unitary_shimura.highest_weight_spectral_comparison
  - unitary_shimura.noncompact_coroot_difference
  - root_data.short_root_differences_type_b
verification:
  statement: accepted
  proof: accepted
---

# Normalized generators and noncompact imaginary coroots in odd type B

Let \(p:\widetilde G\to G\) be a smooth central double cover of
finite-dimensional real Lie groups with semisimple Lie algebras. Suppose
that \(G\) admits a faithful smooth real matrix representation. Let
\(\Theta\) be a smooth automorphism with smooth inverse whose
differential is a Cartan involution, and suppose that \(G^\Theta\) is
compact. Write \(\vartheta\) for the corresponding involution on
\(\mathfrak g=\operatorname{Lie}(\widetilde G)\), and put
\(\widetilde K=p^{-1}(G^\Theta)\).

Fix a split Cartan \(\mathfrak a\), negated by \(\vartheta\), and
the prescribed normalized root homomorphisms
\(\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g\).
They have nonzero upper root vectors in their original split root
spaces and intertwine negative transpose with \(\vartheta\). Put
\(Z_\alpha=\varphi_\alpha(E-F)\).

Suppose that the original split root pairing is irreducible and has
the standard odd-rank B coordinate description relative to an
orthogonal basis of \(\mathfrak a^*\), with equal positive coordinate
squared lengths for its canonical positive form. The coordinate index
is \((J\times\{0,1\})\sqcup\{*\}\), with \(J\) finite and nonempty.

A stable real Cartan \(\mathfrak b\) is called fundamental if
\(\mathfrak b\cap\mathfrak g^\vartheta\) is maximal abelian in
\(\mathfrak g^\vartheta\). An imaginary root vanishes on the
\(-1\)-eigenspace of \(\vartheta\) in \(\mathfrak b\); it is
noncompact if its root space is negated by the complexified involution.

**Proposition (Forward comparison).** For every prescribed fundamental
Cartan \(\mathfrak b\) and every original split root \(\alpha\), there
are a noncompact imaginary root \(\beta\) of
\(\mathfrak b_{\mathbb C}\) and \(k\in\widetilde K^0\) such that
\[
\beta^\vee=\operatorname{Ad}(k)(iZ_\alpha)
\quad\text{or}\quad
\beta^\vee=-\operatorname{Ad}(k)(iZ_\alpha).
\]

**Proof.** Construct the strongly orthogonal spanning odd-rank B
family, containing a short member and representing both root lengths.
Choose a member having the same length as \(\alpha\). Covered Weyl
transport conjugates \(Z_\alpha\) to its normalized generator up to
sign. The simultaneous Cayley transformation takes the family to a
compact Cartan and identifies the imaginary multiples of its normalized
generators with noncompact imaginary coroots. The common root kernel
is zero, so the compact-generator span is the whole new real Cartan;
this Cartan is fundamental. Conjugacy of fundamental Cartans in the
original compact covering identity component carries it to
\(\mathfrak b\), preserving coroots and the noncompact signs. Compose
the two conjugating elements. This proves the assertion. \(\square\)

**Proposition (Short-root converse).** Retain the hypotheses above. For
every noncompact imaginary strictly short root \(\eta\) at the prescribed
fundamental Cartan there are a strictly short original split root
\(\alpha\) and \(k\in\widetilde K^0\) such that
\[
\eta^\vee=\operatorname{Ad}(k)(iZ_\alpha)
\quad\text{or}\quad
\eta^\vee=-\operatorname{Ad}(k)(iZ_\alpha).
\]

**Proof.** Use the constructed odd-rank family and transport its compact
Cayley Cartan to the prescribed Cartan. Its selected short member gives
a noncompact short root \(\beta\), with
\(\beta^\vee=\operatorname{Ad}(u)(iZ_\alpha)\), where
\(u\in\widetilde K^0\) and \(\alpha\) is strictly short. The combined
Cayley and adjoint transformation identifies the original split roots
with all roots at the prescribed Cartan, preserving coroots, Cartan
integers, and squared lengths. It also preserves root differences.
The Cayley Cartan and the prescribed Cartan are compact, since the
constructed family spans the original root space.

If \(\eta=\pm\beta\), the assertion follows. Otherwise the type-B
coordinate calculation supplies the root \(\delta=\beta-\eta\) with
\(\delta(\beta^\vee)=2\) and \(\beta(\delta^\vee)=1\). Both
\(\beta\) and \(\eta\) are noncompact. The difference-root comparison
therefore gives \(v\in\widetilde K^0\) with
\(\operatorname{Ad}(v)\beta^\vee=\eta^\vee\). Taking \(k=vu\)
proves the assertion. \(\square\)

**Corollary.** Under these standard odd-rank B hypotheses, every
noncompact imaginary coroot at the prescribed fundamental Cartan is
\(\widetilde K^0\)-conjugate, up to sign, to an original normalized
split generator multiplied by \(i\).

**Proof.** A root is either of maximal squared length or strictly
shorter than some root. Apply the established maximal-length converse
in the first case and the short-root converse above in the second.
\(\square\)

The earlier Lean edition contains supporting arguments in [`OddTypeBCorootConverse.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OddTypeBCorootConverse.lean#L33), [`OddTypeBNoncompactCoroot.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OddTypeBNoncompactCoroot.lean#L44) and [`OddTypeBSplitGenerator.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OddTypeBSplitGenerator.lean#L39).
