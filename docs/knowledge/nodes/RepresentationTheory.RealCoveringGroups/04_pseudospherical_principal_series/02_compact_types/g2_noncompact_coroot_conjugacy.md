---
id: unitary_shimura.g2_noncompact_coroot_conjugacy
title: Normalized generators and imaginary coroots in type G2
kind: proposition
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_spectral_comparison
  - unitary_shimura.compact_adjoint_conjugacy
  - root_data.root_chains
  - unitary_shimura.normalized_generators_weyl_transport
verification:
  statement: accepted
  proof: accepted
---

# Normalized generators and imaginary coroots in type G2

Let \(p:\widetilde G\to G\) be a smooth central double cover of
finite-dimensional real Lie groups with semisimple Lie algebras. Suppose
that \(G\) admits a faithful smooth real matrix representation. Let
\(\Theta\) be a smooth group automorphism with smooth inverse, whose
differential is a Cartan involution, and suppose that \(K=G^\Theta\)
is compact. Put \(\widetilde K=p^{-1}(K)\). Let \(\vartheta\)
be the automorphism of \(\widetilde{\mathfrak g}
=\operatorname{Lie}(\widetilde G)\) characterized by
\(dp\circ\vartheta=d\Theta\circ dp\).

Let \(\mathfrak a\subseteq\widetilde{\mathfrak g}\) be a split
Cartan subalgebra negated by \(\vartheta\). For each split root
\(\alpha\), fix a nonzero homomorphism
\(\phi_\alpha:\mathfrak{sl}_2(\mathbb R)
\to\widetilde{\mathfrak g}\) such that \(\phi_\alpha(E)\)
belongs to the \(\alpha\)-root space and
\(\phi_\alpha(-A^{\mathsf T})=\vartheta\phi_\alpha(A)\)
for every \(A\). Here
\[
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
\]
Put \(Z_\alpha=\phi_\alpha(E-F)\).

Let \(\mathfrak b\subseteq\widetilde{\mathfrak g}\) be a real
Lie subalgebra whose complexification is a Cartan subalgebra with root
system of type \(G_2\). A root \(\beta\) is called noncompact
imaginary here if its root space is negated by the complexification of
\(\vartheta\). For a stable real Cartan, this condition implies the
usual imaginary-root condition.

**Lemma.** For roots \(\alpha,\beta\) in a reduced root system of
type \(G_2\), the equality
\(\langle\alpha,\beta^\vee\rangle=2\) implies
\(\alpha=\beta\).

**Proof.** The opposite root has pairing \(-2\). For two
nonparallel roots of \(G_2\), the possible Cartan integers are
\(0,1,-1,3,-3\). These alternatives exclude pairing \(2\).
This proves the assertion. \(\square\)

**Proposition (Converse comparison).** For every noncompact imaginary root \(\beta\)
of \(\mathfrak b_{\mathbb C}\), there exist
\(u\in\widetilde K^0\) and a split root \(\alpha\) such that
\[
\operatorname{Ad}(u)\beta^\vee=iZ_\alpha
\quad\text{or}\quad
\operatorname{Ad}(u)\beta^\vee=-iZ_\alpha.
\]

**Proof.** The preceding lemma and the root-space decomposition give
\[
\ker\bigl(\operatorname{ad}(\beta^\vee)-2\bigr)
=\widetilde{\mathfrak g}_{\mathbb C,\beta}.
\]
Thus this eigenspace is one-dimensional, for either root length.

The normalized conjugate-root construction gives a real
\(\mathfrak{sl}_2\)-triple \((H,X,Y)\) with
\(\vartheta H=-H\), \(\vartheta X=-Y\), and
\(\beta^\vee=i(X-Y)\). Cayley conjugation carries
\(\beta^\vee\) to \(H\), so the eigenvalue-two eigenspace of
\(\operatorname{ad}H\) is also one-dimensional.

The covered compact conjugacy theorem supplies
\(u\in\widetilde K^0\) carrying \(H\) into \(\mathfrak a\).
Every element of \(\mathfrak a\) preserves the resulting
one-dimensional eigenspace. Consequently the transported \(X\)
belongs to a split root space. The transported triple retains the
negative-transpose normalization, because the compact adjoint action
commutes with \(\vartheta\). Sign uniqueness of normalized split
triples therefore identifies its compact generator with
\(Z_\alpha\) or \(-Z_\alpha\). The equality
\(\beta^\vee=i(X-Y)\) proves the required conclusion.
\(\square\)


**Proposition (Forward comparison).** Suppose that the split root system
of \(\mathfrak a\) is of type \(G_2\). Let \(\mathfrak b\)
be a \(\vartheta\)-stable real Cartan subalgebra such that
\(\mathfrak b\cap\widetilde{\mathfrak k}\) is self-centralizing
in \(\widetilde{\mathfrak k}\), where
\(\widetilde{\mathfrak k}=\widetilde{\mathfrak g}^{\vartheta}\).
For every split root \(\xi\), there exist
\(k\in\widetilde K^0\) and a noncompact imaginary root
\(\delta\) of \(\mathfrak b_{\mathbb C}\) such that
\[
\delta^\vee=\operatorname{Ad}(k)(iZ_\xi)
\quad\text{or}\quad
\delta^\vee=-\operatorname{Ad}(k)(iZ_\xi).
\]

**Proof.** Choose a short root \(v\) and a long root \(b\) with
\(\langle b,v^\vee\rangle=-3\). The twelve-root description of
\(G_2\) gives the long root \(u=3v+2b\), orthogonal to \(v\).
The roots \(u,v\) span the root space. They are strongly orthogonal:
\(u\) is of maximal length, and neither \(u+v\) nor \(u-v\)
can be a root. Thus their common root kernel in \(\mathfrak a\)
is zero.

Simultaneous Cayley conjugation along \(S=\{u,v\}\) produces a
real Cartan \(\mathfrak b_1\) equal to
\(\operatorname{span}_{\mathbb R}\{Z_u,Z_v\}\). This Cartan
is contained in \(\widetilde{\mathfrak k}\), so its fixed part
is self-centralizing there. The transported roots associated to both
members \(j\in S\) are noncompact imaginary, with coroot
\(iZ_j\).

Every root of \(G_2\) has the same length as one member \(j\)
of \(S\). By Weyl transport of the original normalized generators,
there exists \(w\in\widetilde K^0\) with
\(\operatorname{Ad}(w)Z_\xi=\pm Z_j\). The covered
fundamental-Cartan conjugacy theorem gives
\(q\in\widetilde K^0\) carrying \(\mathfrak b_1\) to
\(\mathfrak b\). Its adjoint action commutes with
\(\vartheta\), so the transported root remains noncompact
imaginary. Naturality of coroots gives the assertion with \(k=qw\).
This completes the proof.

The earlier Lean edition contains supporting arguments in [`G2NoncompactCoroot.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/G2NoncompactCoroot.lean#L51) and [`G2SplitGenerator.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/G2SplitGenerator.lean#L42).
