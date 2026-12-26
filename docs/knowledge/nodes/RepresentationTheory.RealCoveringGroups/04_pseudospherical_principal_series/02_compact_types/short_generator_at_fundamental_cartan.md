---
id: unitary_shimura.short_generator_at_fundamental_cartan
title: Split short generators at a prescribed fundamental Cartan
kind: proposition
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.selected_short_root_plane
  - unitary_shimura.compact_short_coroot_of_cayley
  - unitary_shimura.normalized_generators_weyl_transport
  - unitary_shimura.highest_weight_spectral_comparison
verification:
  statement: accepted
  proof: accepted
---

# Split short generators at a prescribed fundamental Cartan

Let \(p:\widetilde G\to G\) be a smooth central double cover of
finite-dimensional real Lie groups with semisimple Lie algebras. Suppose
that \(G\) has a faithful smooth real matrix representation. Let
\(\Theta\) be a smooth automorphism with smooth inverse whose
differential is a Cartan involution, and suppose that \(K=G^\Theta\)
is compact. Put \(\widetilde K=p^{-1}(K)\). Let \(\vartheta\) be
the Lie algebra automorphism defined by
\(dp\circ\vartheta=d\Theta\circ dp\), and write
\(\widetilde{\mathfrak k}\) for its fixed Lie subalgebra.

Let \(\mathfrak a\) be a split real Cartan subalgebra of
\(\operatorname{Lie}(\widetilde G)\), negated by \(\vartheta\).
Suppose that its root system is irreducible and not of type \(G_2\).
For every root \(\eta\), fix a nonzero real homomorphism
\(\varphi_\eta:\mathfrak{sl}_2(\mathbb R)\to
\operatorname{Lie}(\widetilde G)\) such that \(\varphi_\eta(E)\)
belongs to the \(\eta\)-root space and
\(\varphi_\eta(-A^{\mathsf T})=\vartheta\varphi_\eta(A)\)
for all \(A\in\mathfrak{sl}_2(\mathbb R)\), where
\[
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
\]
Put \(Z_\eta=\varphi_\eta(E-F)\). For a finite root system \(R\),
write \(\ell_R(\eta)=\sum_{\xi\in R}
\langle\eta,\xi^\vee\rangle^2\) for the canonical squared root
length. A root is strictly short if its squared length is strictly
smaller than the maximum squared length in its root system.

Let \(S\) be a finite strongly orthogonal family of roots, each of
maximal canonical squared length. Here strongly orthogonal means that
distinct members are neither opposite nor have a sum or difference
which is a root. Suppose that
\[
\{X\in\widetilde{\mathfrak k}:[Z_j,X]=0\text{ for all }j\in S\}
=\operatorname{span}_{\mathbb R}\{Z_j:j\in S\}.
\]
For a stable Cartan, an imaginary root is a root fixed by the involution
on its dual; an imaginary root is compact if the complexified involution
fixes its root space.

**Proposition.** Let \(\mathfrak b\) be a \(\vartheta\)-stable
real Cartan subalgebra whose fixed part
\(\mathfrak b\cap\widetilde{\mathfrak k}\) is self-centralizing
in \(\widetilde{\mathfrak k}\). For every strictly short root
\(\xi\) of \(\mathfrak a\), there exist a compact imaginary strictly short
root \(\delta\) of \(\mathfrak b_{\mathbb C}\) and an element
\(k\in\widetilde K^0\) such that
\[
\ell(\delta)=\ell(\xi),\qquad
\delta^\vee=\operatorname{Ad}(k)(iZ_\xi)
\quad\text{or}\quad
\delta^\vee=-\operatorname{Ad}(k)(iZ_\xi).
\]

**Proof.** The
[[node:unitary_shimura.selected_short_root_plane|selected-plane proposition]]
gives distinct \(p,q\in S\) and short roots \(\alpha,\gamma\)
of the same length as \(\xi\), with
\(p=\gamma+\alpha\) and \(q=-\gamma+\alpha\).
Simultaneous Cayley conjugation along \(S\) gives a real Cartan
\(\mathfrak b_1\). The
[[node:unitary_shimura.compact_short_coroot_of_cayley|compact short-coroot construction]]
gives a compact imaginary root \(\beta\) there satisfying
\[
\ell(\beta)=\ell(\alpha),\qquad
\beta^\vee=\frac{i}{2}[Z_\gamma,Z_\alpha].
\]
The established short-root bracket relation is
\([Z_\gamma,[Z_\gamma,Z_\alpha]]=-4Z_\alpha\).
The compact rotation theorem therefore gives
\(v\in\widetilde K^0\) such that
\(\operatorname{Ad}(v)(iZ_\alpha)=\beta^\vee\).

By [[node:unitary_shimura.normalized_generators_weyl_transport|equal-length transport]],
there exists \(w\in\widetilde K^0\) such that
\(\operatorname{Ad}(w)Z_\xi=\pm Z_\alpha\).
The centralizer hypothesis implies that the fixed part of
\(\mathfrak b_1\) is self-centralizing in
\(\widetilde{\mathfrak k}\). The covering-group Cartan-conjugacy
result consequently gives \(u\in\widetilde K^0\) carrying
\(\mathfrak b_1\) to \(\mathfrak b\).

The adjoint action of \(u\) commutes with \(\vartheta\).
Thus the transported root \(\delta\) is compact imaginary and
has the same canonical squared length as \(\beta\). Naturality
of coroots gives
\[
\delta^\vee=\operatorname{Ad}(u)\beta^\vee
=\pm\operatorname{Ad}(uvw)(iZ_\xi).
\]
The assertion follows with \(k=uvw\). \(\square\)

The earlier Lean edition contains the proof in [`CoveredShortGeneratorAtFundamentalCartan.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveredShortGeneratorAtFundamentalCartan.lean#L41).
