---
id: unitary_shimura.compact_short_coroot_at_fundamental_cartan
title: Compact short coroots at a prescribed fundamental Cartan
kind: proposition
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_short_coroot_of_cayley
  - unitary_shimura.highest_weight_spectral_comparison
verification:
  statement: accepted
  proof: accepted
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Proof of Lemma 4.18, p. 714
---

# Compact short coroots at a prescribed fundamental Cartan

Let $`p:\widetilde G\to G`$ be a smooth central double cover of
finite-dimensional real Lie groups with semisimple Lie algebras. Suppose
that $`G`$ has a faithful smooth real matrix representation. Let
$`\Theta`$ be a smooth automorphism with smooth inverse whose
differential is a Cartan involution, and suppose that $`K=G^\Theta`$
is compact. Put $`\widetilde K=p^{-1}(K)`$. Let $`\vartheta`$ be
the Lie algebra automorphism defined by
$`dp\circ\vartheta=d\Theta\circ dp`$, and write
$`\widetilde{\mathfrak k}`$ for its fixed Lie subalgebra.

Let $`\mathfrak a`$ be a split real Cartan subalgebra of
$`\mathrm{Lie}(\widetilde G)`$, negated by $`\vartheta`$.
Suppose that its root system is irreducible and not of type $`G_2`$.
For every root $`\eta`$, fix a nonzero real homomorphism
$`\varphi_\eta:\mathfrak{sl}_2(\mathbb R)\to \mathrm{Lie}(\widetilde G)`$ such that $`\varphi_\eta(E)`$
belongs to the $`\eta`$-root space and
$`\varphi_\eta(-A^{\mathsf T})=\vartheta\varphi_\eta(A)`$
for all $`A\in\mathfrak{sl}_2(\mathbb R)`$, where

$$
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$

Put $`Z_\eta=\varphi_\eta(E-F)`$. For a finite root system $`R`$,
write $`\ell_R(\eta)=\sum_{\xi\in R} \langle\eta,\xi^\vee\rangle^2`$ for the canonical squared root
length. A root is strictly short if its squared length is strictly
smaller than the maximum squared length in its root system.

Let $`S`$ be a finite strongly orthogonal family of roots, each of
maximal canonical squared length. Here strongly orthogonal means that
distinct members are neither opposite nor have a sum or difference
which is a root. Suppose that

$$
\lbrace X\in\widetilde{\mathfrak k}:[Z_j,X]=0\text{ for all }j\in S\rbrace
=\mathrm{span}_{\mathbb R}\lbrace Z_j:j\in S\rbrace.
$$

For a stable Cartan, an imaginary root is a root fixed by the involution
on its dual; an imaginary root is compact if the complexified involution
fixes its root space.

**Proposition.** Let $`\mathfrak b`$ be any $`\vartheta`$-stable
real Cartan subalgebra such that
$`\mathfrak t=\mathfrak b\cap\widetilde{\mathfrak k}`$ is
self-centralizing in $`\widetilde{\mathfrak k}`$; that is,

$$
\lbrace X\in\widetilde{\mathfrak k}:[X,\mathfrak t]=0\rbrace=\mathfrak t.
$$

For every compact imaginary strictly short root $`\delta`$ of
$`\mathfrak b_{\mathbb C}`$, there exist a root $`\alpha`$ of
$`\mathfrak a`$ and $`k\in\widetilde K^0`$ such that

$$
\ell(\alpha)=\ell(\delta),\qquad
\delta^\vee=\mathrm{Ad}(k)(iZ_\alpha)
\quad\text{or}\quad
\delta^\vee=-\mathrm{Ad}(k)(iZ_\alpha).
$$

**Proof.** Simultaneous Cayley conjugation at $`S`$ gives a real
Cartan $`\mathfrak b_1`$ whose fixed part is
$`\mathrm{span}_{\mathbb R}\lbrace Z_j:j\in S\rbrace`$. The assumed
centralizer identity makes that fixed part self-centralizing in
$`\widetilde{\mathfrak k}`$. The
[[node:unitary_shimura.highest_weight_spectral_comparison|covering-group fundamental-Cartan conjugacy theorem]]
therefore supplies $`u\in\widetilde K^0`$ carrying
$`\mathfrak b_1`$ to $`\mathfrak b`$.

The adjoint action of $`u`$ commutes with $`\vartheta`$, by
naturality under $`p`$ and the identity $`\Theta(p(u))=p(u)`$.
The root corresponding to $`\delta`$ at $`\mathfrak b_1`$ is
therefore compact imaginary and strictly short, with the same canonical
squared length. The
[[node:unitary_shimura.compact_short_coroot_of_cayley|covered converse at the Cayley Cartan]]
gives $`v\in\widetilde K^0`$ conjugating a normalized split
generator to that coroot, up to sign. Taking $`k=uv`$ and using
naturality of coroots proves the assertion. $`\square`$

The earlier Lean edition contains the proof in [`CoveredShortCorootAtFundamentalCartan.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveredShortCorootAtFundamentalCartan.lean#L35).
