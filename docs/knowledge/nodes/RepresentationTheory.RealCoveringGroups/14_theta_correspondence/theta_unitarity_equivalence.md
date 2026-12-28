---
id: unitary_shimura.theta_unitarity_equivalence
title: Unitarity Equivalence for the Symplectic Shimura Correspondence
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.borel_cartan_comparison
- unitary_shimura.connected_double_cover_existence
- unitary_shimura.theta_correspondence
- unitary_shimura.theta_auxiliary_theorems
- unitary_shimura.distinguished_factor
- unitary_shimura.associated_linear_group
- unitary_shimura.theta_parameter_comparison
- unitary_shimura.metaplectic_coordinate_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.ThetaUnitarity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaMetaplecticUnitarity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaOriginalMetaplecticUnitarity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.Theorem15
  declarations:
  - Langlands.RealCoveringGroups.JointRepresentation.IsUnitarizable
  - Langlands.RealCoveringGroups.JointRepresentation.IsUnitarizableClass
  - Langlands.RealCoveringGroups.theorem142_unitarizable_of_lemma148
  - Langlands.RealCoveringGroups.theorem142_of_lemma148
  - Langlands.RealCoveringGroups.theorem142_original_unitarizable
  - Langlands.RealCoveringGroups.theorem142_original
  - Langlands.RealCoveringGroups.theorem15
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Theorem 1.5, p. 704; Lemma 14.1 and Theorem 14.2, p. 743, with proof
      through p. 750
generality:
  reviewed: true
  prompt: "Does the formal deduction cover Theorem 14.2 on the specified distinguished families, and are all admitted results and the further parametrization needed for Theorem 1.5 distinguished?"
  verdict: "Yes. Both implications and the theta bijection cover all complex parameters on the supplied original distinguished isomorphism classes. Lemma 14.1, Facts 1–2, and the named external theta theorems are admitted. The ordered-coordinate bound is the proved Lemma 14.8. Signed normalization gives its absolute real-coordinate consequence; an auxiliary rank chosen above the fixed parameter removes the need for the orthogonal bound of Lemma 14.6. Theorem 1.5 additionally uses the parametrization of all irreducibles containing det^(1/2), as stated in its separate corollary."
tags:
- unitary-shimura
- abptv
---

# Unitarity Equivalence for the Symplectic Shimura Correspondence

**Scope of the formal deduction.** [Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3) and Facts 1 and 2
are explicitly admitted. Adams–Barbasch's induction principle,
Li's stable-range and low-rank theorems, Przebinda's infinitesimal-character
correspondence, and the joint-harmonics comparison are also explicitly
admitted, as authorized by the owner on 20 November 2026. Their proofs
are not formalized. Every admission remains a theorem hypothesis.

The Lean declaration `h148` proves the ordered-coordinate bound on the
chosen distinguished classes by applying
[[node:unitary_shimura.metaplectic_coordinate_bound|Lemma 14.8]].
Its realization retains the original Section 8 reduction and Section 13
intertwiner comparisons. Every complex parameter is signed-permutation equivalent to
one with its real coordinates nonnegative and weakly decreasing, followed
by its nonreal coordinates. Applying [[node:unitary_shimura.metaplectic_coordinate_bound|Lemma 14.8]] to this real block proves
that each real coordinate of a unitary rank-$l$ metaplectic constituent
has absolute value at most $l-1/2$. The normalization preserves repeated
and zero coordinates. Choosing the auxiliary rank above the fixed
orthogonal parameter then proves the rank equality without the orthogonal
bound of [Lemma 14.6](https://doi.org/10.1090/S0894-0347-06-00530-3). The original-family declarations invoke the resulting
`metaplectic_fact0b`.

The spherical orthogonal and specified pseudospherical metaplectic
distinguished families, with their usual parametrization up to signed
permutation, are supplied for all ranks. Their values are isomorphism
classes of the compact and complexified Lie algebra actions. In [Theorem 1.5](https://doi.org/10.1090/S0894-0347-06-00530-3)
the metaplectic module is an irreducible
[[node:unitary_shimura.harish_chandra_modules|algebraic Harish-Chandra module]].
The half-determinant type is tested on the inverse image of $U(n)$ in the
double cover. Unitarizability requires a positive definite form invariant
under that compact real form and infinitesimally invariant under the real
Lie algebra.
The same-rank theta map is supplied on the ranges of these families.
Its values and injectivity are the hypotheses `h14_1` and `h14_1_inj`.
No total theta lift is asserted on representations for which the lift vanishes.

The new mathematical argument proves the rank equality, cancellation with
multiplicities, both unitarity implications, and bijectivity of the restriction.
It covers all complex parameters. The reverse implication uses the admitted
induction principle and stable-range theorem directly, without invoking
[Theorem 13.24](https://doi.org/10.1090/S0894-0347-06-00530-3) or a real-infinitesimal-character restriction.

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
Choose an integer \(m\geq n+2\) such that
\[
|\operatorname{Re}\nu_i|\leq m-1/2\qquad(1\leq i\leq n).
\]
Such an integer exists because the parameter has finitely many coordinates.
Put \(N=n+m\). By the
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
It is larger than \(m-1/2\), contradicting the choice of \(m\).
Hence \(l\geq n\).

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
unitarizable. Choose \(m=n+2\). The admitted induction principle (14.3)
identifies its larger orthogonal lift with \(P_{n,m}(\nu)\).
Because \(m\geq n\), the admitted stable-range theorem makes this lift
unitarizable. Fact 1 then implies that \(J_{O(n+1,n)}(\nu)\) is
unitarizable. This proves the converse for every complex parameter.

The same-rank parameter theorem identifies these two representations
under modified theta correspondence and proves nonvanishing. Howe
duality makes the two directions inverse on the resulting irreducible
representations. This proves the claimed bijection. \(\square\)

**Corollary ([ABPTV, Theorem 1.5](https://doi.org/10.1090/S0894-0347-06-00530-3), a further mathematical consequence).** Let \(\pi\) be an irreducible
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

**Scope of the formal deduction.** The theorem `theorem15` takes as hypotheses
the parametrization of the simple Harish-Chandra modules containing the
half-determinant type, the same-rank identification in
[ABPTV, Lemma 14.1](https://doi.org/10.1090/S0894-0347-06-00530-3),
the unitarity equivalence in
[ABPTV, Theorem 14.2](https://doi.org/10.1090/S0894-0347-06-00530-3)
and the determinant-one restriction comparison.
The first hypothesis is established separately by
`exists_metaplectic_normalized_parameter` for the specified complexification,
normalized principal series and genuine half-determinant character. The
restriction comparison follows from
`JointRepresentation.isUnitarizableClass_iff_comp_of_finiteIndex` for the
determinant-one subgroup. The same-rank identification remains an assumption.
