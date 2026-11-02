---
id: unitary_shimura.theta_unitarity_equivalence
title: Unitarity Equivalence for the Symplectic Shimura Correspondence
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.borel_cartan_comparison
- unitary_shimura.connected_double_cover_existence
- unitary_shimura.theta_correspondence
- unitary_shimura.theta_auxiliary_theorems
- unitary_shimura.classical_injection
- unitary_shimura.distinguished_factor
- unitary_shimura.associated_linear_group
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Theorem 1.5, p. 704; Lemma 14.1 and Theorem 14.2, p. 743, with proof
      through p. 750
generality:
  reviewed: true
  prompt: "Is the equivalence restricted to the pseudospherical metaplectic representations and their specified nonzero theta lifts?"
  verdict: "Yes. The theorem covers all complex parameters and every irreducible representation containing det^(1/2), with fixed compatible theta choices. It is not asserted for arbitrary metaplectic representations or other nonlinear covers."
tags:
- unitary-shimura
- abptv
---

# Unitarity Equivalence for the Symplectic Shimura Correspondence

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Theorem 1.5](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 704; [Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3) and [Theorem 14.2](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 743, with proof through p. 750. This is the symplectic unitarity equivalence, with the parameter identification supplied by [ABPTV, Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3) and the proof developed in Section 14.

Let \(n\geq1\), let \(\operatorname{Mp}(2n,\mathbb R)\) be the connected
nontrivial double cover of \(\operatorname{Sp}(2n,\mathbb R)\), and let
\(\widetilde K\) be the inverse image of \(U(n)\). Fix the genuine
character \(\det^{1/2}\) of \(\widetilde K\) whose square is the
pullback of the determinant character of \(U(n)\), and put
\(\widetilde\delta=\det^{1/2}|_{\widetilde M}\). Fix the compatible
oscillator and orthogonal character choices of the
[[node:unitary_shimura.theta_correspondence|modified theta correspondence]].

**Theorem (Adams--Barbasch--Paul--Trapa--Vogan, [ABPTV, Theorem 14.2](https://doi.org/10.1090/S0894-0347-06-00530-3)).**
For every \(\nu\in\mathbb C^n\),
\[
J_{O(n+1,n)}(\nu)\text{ is unitarizable}
\quad\Longleftrightarrow\quad
J_{\operatorname{Mp}(2n,\mathbb R)}(\widetilde\delta,\nu)
\text{ is unitarizable}.
\]
The same-rank modified theta correspondence is a bijection between the
associated spherical and pseudospherical irreducible unitary
representations. In terms of parameter sets,
\[
\operatorname{CS}(O(n+1,n))
=\operatorname{CS}(\widetilde\delta,\operatorname{Mp}(2n,\mathbb R)).
\]
The equality is in the usual coordinates, for which the
[[node:unitary_shimura.associated_linear_group|comparison map]] is the
identity.

**Proof.** Suppose first that \(J_{O(n+1,n)}(\nu)\) is unitarizable.
Choose an integer \(m\geq n+2\), and put \(N=n+m\). By the
[[node:unitary_shimura.theta_auxiliary_theorems|stability and low-rank theorems]],
\(P_{n,m}(\nu)=J_{O(N+1,N)}(\nu\mid\rho_m)\) is an irreducible low-rank
unitary representation. Li's classification, in the precise form stated
there, supplies an irreducible unitary representation \(\tau\) of
\(\operatorname{Mp}(2l,\mathbb R)\), with \(0\leq l\leq N/2\), whose
orthogonal lift is \(P_{n,m}(\nu)\), after the joint-harmonics comparison
has removed the character twist and made \(\tau\) pseudospherical.

Let \(\lambda\in\mathbb C^l\) be the infinitesimal character of
\(\tau\). The infinitesimal-character comparison gives equality of
signed-permutation orbits
\[
(\lambda\mid\rho_{N-l})=(\nu\mid\rho_m).
\]
If \(l<n\), then \(N-l>m\). The largest coordinate
\(N-l-1/2\) of \(\rho_{N-l}\) is larger than every coordinate of
\(\rho_m\). Equality of the signed-permutation orbits therefore makes
its absolute value the absolute value of a real coordinate of \(\nu\).
It is larger than \(n-1/2\), contradicting the spherical coordinate
bound. Hence \(l\geq n\).

Suppose that \(l>n\). The inequality \(2l\leq n+m\) gives \(l<m\),
while \(N-l<m\). The coordinate \(m-1/2\) of \(\rho_m\) cannot occur
among the coordinates of \(\rho_{N-l}\). Its absolute value must
therefore occur among the real coordinates of \(\lambda\). But
\(m-1/2>l-1/2\), contradicting the pseudospherical metaplectic coordinate
bound applied to the unitary representation \(\tau\). Thus \(l\leq n\),
and consequently \(l=n\).

For signed permutations, an orbit of a coordinate list is determined by
the multiset of its coordinates modulo independent change of sign.
Cancelling the common multiset supplied by \(\rho_m\) shows that
\(\lambda\) and \(\nu\) belong to the same Weyl orbit. The
[[node:unitary_shimura.distinguished_factor|uniqueness theorem for the distinguished factor]]
with its fixed pseudospherical compact type therefore identifies
\(\tau\) with
\(J_{\operatorname{Mp}(2n,\mathbb R)}(\widetilde\delta,\nu)\).
The latter is unitary, as required.

Conversely, suppose that the metaplectic distinguished factor is
unitarizable. The
[[node:unitary_shimura.classical_injection|classical inclusion theorem]]
implies unitarizability of the corresponding spherical representation
of \(SO(n+1,n)\). The linear component and local-isomorphism comparison
of [ABPTV, Lemma 4.20](https://doi.org/10.1090/S0894-0347-06-00530-3) identifies this condition with unitarizability of
\(J_{O(n+1,n)}(\nu)\). This proves the converse.

The same-rank parameter theorem identifies these two representations
under modified theta correspondence and proves nonvanishing. Howe
duality makes the two directions inverse on the resulting irreducible
representations. This proves the claimed bijection. \(\square\)

**Corollary ([ABPTV, Theorem 1.5](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Let \(\pi\) be an irreducible
admissible genuine representation of \(\operatorname{Mp}(2n,\mathbb R)\)
containing \(\det^{1/2}\). Its Howe correspondent \(\theta(\pi)\) in
the split odd-orthogonal group is nonzero, and
\[
\pi\text{ is unitarizable}
\quad\Longleftrightarrow\quad
\theta(\pi)\text{ is unitarizable}.
\]

**Proof.** The distinguished-factor theorem gives
\(\pi\simeq J_{\operatorname{Mp}(2n,\mathbb R)}(\widetilde\delta,\nu)\)
for some \(\nu\in\mathbb C^n\). The same-rank theta comparison
identifies its correspondent with the corresponding spherical
orthogonal representation, up to the fixed genuine character twist.
That character is unitary, so the twist preserves unitarizability.
The theorem proves the equivalence. Restriction from \(O(n+1,n)\) to
\(SO(n+1,n)\) preserves the spherical distinguished factor and its
unitarizability condition: both are compared through the common identity
component \(SO(n+1,n)^0\), using [ABPTV, Lemma 4.20](https://doi.org/10.1090/S0894-0347-06-00530-3). This gives the
\(SO(n+1,n)\) formulation of [ABPTV, Theorem 1.5](https://doi.org/10.1090/S0894-0347-06-00530-3), without an assumption
that the full real special orthogonal group is connected. \(\square\)
