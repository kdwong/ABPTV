---
id: unitary_shimura.theta_correspondence
title: The Orthogonal-Metaplectic Theta Correspondence
kind: definition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.pseudospherical_types
- unitary_shimura.distinguished_factor
- unitary_shimura.associated_linear_group
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 14, pp. 742-743, especially Lemma 14.1, p. 743
generality:
  reviewed: true
  prompt: "Are the oscillator, orthogonal character twist, and possibility of a zero theta lift made explicit?"
  verdict: "Yes. The general definition permits a zero lift. Nonvanishing in the split equal-rank pseudospherical case is a separate parameter-comparison theorem."
tags:
- unitary-shimura
- abptv
---

# The Orthogonal-Metaplectic Theta Correspondence

**Admitted prerequisite for [Theorem 14.2](https://doi.org/10.1090/S0894-0347-06-00530-3).** On 20 November 2026 the owner
explicitly requested that [Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3) be admitted. Its same-rank parameter
identification, nonvanishing, and inverse identification are therefore
retained as hypotheses. The oscillator construction and the proof of
[Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3) are not formalized in this deduction. In particular, the
formal proof of [Theorem 14.2](https://doi.org/10.1090/S0894-0347-06-00530-3) does not establish [Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3).

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 14, pp. 742-743, especially [Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 743. These passages specify the orthogonal-metaplectic correspondence and its identification on the relevant distinguished representations.

Let \(V\) be a real quadratic space of signature \((p,q)\), and let
\(W_n\) be a real symplectic space of dimension \(2n\). The tensor
product \(V\otimes_{\mathbb R}W_n\) is symplectic, with alternating
form the tensor product of the symmetric form on \(V\) and the
alternating form on \(W_n\). The commuting actions of \(O(p,q)\)
and \(\operatorname{Sp}(2n,\mathbb R)\) form a reductive dual pair in
the symplectic group of this tensor product. Here a reductive dual pair
means a pair of reductive subgroups which are mutual centralizers.
Take their inverse images in the connected metaplectic double cover of
the ambient symplectic group. If \(p+q\) is odd, the symplectic inverse
image is \(\operatorname{Mp}(2n,\mathbb R)\), while the orthogonal
inverse image \(\widetilde O(p,q)\) is a linear double cover of
\(O(p,q)\).

**Definition.** Fix a nontrivial unitary character of the center of the
Heisenberg group of \(V\otimes W_n\). The **oscillator representation**
is the representation of the ambient metaplectic group on the
Stone--von Neumann representation with that central character, obtained
by lifting the projective action of the symplectic group. Denote its
Harish-Chandra module by \(\omega\).

For an irreducible genuine representation \(\pi\) of one member of
the covered dual pair, its **full theta lift** is the multiplicity
representation of the other member in the maximal \(\pi\)-isotypic
quotient of \(\omega\). Thus this quotient has the form
\(\pi\otimes\Theta(\pi)\); its maximality means that every quotient
of \(\omega\) which is a sum of copies of \(\pi\) as a representation
of the first member factors through it. If the maximal quotient is zero,
put \(\Theta(\pi)=0\). Howe duality states that every nonzero full theta
lift has a unique irreducible quotient. This quotient is the **theta
lift** \(\theta(\pi)\); set \(\theta(\pi)=0\) when the full lift is
zero. These assertions are taken in the admissible representation
categories of the dual pair. On nonzero irreducible theta lifts the two
directions are inverse, as in Howe's duality theorem cited as [H2] by
ABPTV.

Fix a genuine unitary character \(\xi\) of \(\widetilde O(p,q)\). Tensoring
by \(\xi\) identifies representations of \(O(p,q)\) with genuine
representations of its linear cover. Following ABPTV, define the modified
theta lifts by
\[
\overline\theta_n^{(p,q)}(\pi)
=\theta_n^{(p,q)}(\pi)\otimes\xi^{-1},
\qquad
\overline\theta_{(p,q)}^n(\tau)
=\theta_{(p,q)}^n(\tau\otimes\xi).
\]
The first map has source the irreducible genuine metaplectic
representations and target the irreducible orthogonal representations
together with \(0\); the second map has the opposite direction.
The oscillator and the character \(\xi\) are part of these choices.

For the split pairs \((O(M+1,M),\operatorname{Sp}(2n,\mathbb R))\),
choose these representations compatibly so that the correspondence of
joint harmonics relates spherical orthogonal representations to the
pseudospherical metaplectic type \(\det^{1/2}\). Here joint harmonics
have their standard meaning in the polynomial realization of the
oscillator, as defined in Adams--Barbasch, *Genuine representations of the
metaplectic group*, Section 2. The required compact-type calculation is
[AB, Proposition 2.1], as cited in ABPTV, Section 14.

**Lemma ([ABPTV, Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Let \(n\geq1\), and let
\(\widetilde\delta\) be the restriction of \(\det^{1/2}\) to
\(\widetilde M\). With the preceding compatible choices, for every
\(\nu\in\mathbb C^n\),
\[
\overline\theta_{(n+1,n)}^n
\bigl(J_{O(n+1,n)}(\nu)\bigr)
\simeq J_{\operatorname{Mp}(2n,\mathbb R)}(\widetilde\delta,\nu).
\]
In particular, this theta lift is nonzero, and its inverse theta lift
is the indicated spherical orthogonal representation. The parameters are
identified by the map \(D^t\) of the
[[node:unitary_shimura.associated_linear_group|linear comparison]], which
is the identity in the usual symplectic and odd-orthogonal coordinates.

**Proof reference.** ABPTV deduces this assertion from the correspondence
of joint harmonics and Adams--Barbasch, *Genuine representations of the
metaplectic group*, [AB, Theorem 5.1], together with uniqueness of the
[[node:unitary_shimura.distinguished_factor|distinguished factor]] with
its specified pseudospherical compact type and infinitesimal character.
The compact-type and infinitesimal-character comparisons, and the
nonvanishing assertion, are external prerequisites. Equality of
infinitesimal characters alone does not define a theta correspondence.
