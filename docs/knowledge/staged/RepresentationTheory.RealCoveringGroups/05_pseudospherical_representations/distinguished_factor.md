---
id: unitary_shimura.distinguished_factor
title: The Distinguished Pseudospherical Constituent
kind: definition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_extension
- unitary_shimura.notation
- unitary_shimura.pseudospherical_types
- unitary_shimura.simply_connected_subgroup_lift
- unitary_shimura.compact_induction_multiplicity_one
- unitary_shimura.smooth_compact_realization
- unitary_shimura.smooth_cover_product_factors
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
- unitary_shimura.distinguished_induced_constituent
- unitary_shimura.normalized_principal_series
- unitary_shimura.differentiated_induction
- unitary_shimura.compact_intertwiner_lifting
- unitary_shimura.composition_factor_multiplicity_one
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 5.5 and its following discussion, p. 718; Proposition 5.6,
      pp. 718-719
generality:
  reviewed: true
  prompt: "Is the distinguished constituent defined at all complex parameters, including reducibility parameters?"
  verdict: "The definition uses the unique composition factor containing the multiplicity-one pseudospherical compact type, without assuming the principal series to be irreducible."
tags:
- unitary-shimura
- abptv
---

# The Distinguished Pseudospherical Constituent

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 5.5](https://doi.org/10.1090/S0894-0347-06-00530-3) and its following discussion, p. 718; [Proposition 5.6](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 718-719. The distinguished irreducible constituent is defined by occurrence of the specified pseudospherical compact type. The discussion also identifies its Langlands subquotient and infinitesimal-character characterization.

Use the [[node:unitary_shimura.notation|fixed split-group conventions]]. Fix an irreducible genuine [[node:unitary_shimura.pseudospherical_types|pseudospherical representation]] \(\widetilde\delta\) of \(\widetilde M\), on a complex vector space \(F_{\widetilde\delta}\), and write \(\mu_0=\mu(\widetilde\delta)\) for its pseudospherical extension to \(\widetilde K\).

**Lemma.** The covering restricts to isomorphisms from the identity components of \(p^{-1}(A^0)\) and \(p^{-1}(N)\) onto \(A^0\) and \(N\), respectively. These identity components give canonical lifts of \(A^0\) and \(N\), and
\[
\widetilde B=\widetilde M A^0N.
\]

**Proof.** The groups \(A^0\) and \(N\) are connected and simply connected. A covering of either group is therefore trivial on each connected component. The identity component gives the unique lift of the identity-preserving group map; uniqueness of lifts shows that it respects multiplication. The decomposition follows from \(B=MA^0N\). \(\square\)

**Definition.** For \(\nu\in\mathfrak a_\mathbb C^*\), let \(e^\nu:A^0\to\mathbb C^\times\) be the character determined by
\[
e^\nu(\exp H)=\exp(\nu(H))\qquad(H\in\mathfrak a).
\]
Put
\[
\rho=\frac12\sum_{\alpha\in\Delta^+}\alpha.
\]
Extend \(\widetilde\delta\otimes e^\nu\) trivially across \(N\), and define the smooth normalized principal series to be the space of smooth functions
\(f:\widetilde G\to F_{\widetilde\delta}\) satisfying
\[
f(mang)=
\exp\bigl((\nu+\rho)(\log a)\bigr)\widetilde\delta(m)f(g)
\]
for every \(m\in\widetilde M\), \(a\in A^0\), \(n\in N\), and \(g\in\widetilde G\).
The action is right translation, \((h\cdot f)(g)=f(gh)\).
The factor \(\exp(\rho(\log a))\) is the square root of the parabolic modular character
\(\delta_B(man)=|\det(\operatorname{Ad}(ma)|_{\operatorname{Lie}(N)})|
=\exp(2\rho(\log a))\); all restricted root multiplicities are one because \(G\) is split. Write
\[
I_{\widetilde G}(\widetilde\delta,\nu)
=\operatorname{Ind}_{\widetilde B}^{\widetilde G}
(\widetilde\delta\otimes e^\nu)
\]
for its associated Harish-Chandra module: the subspace of \(\widetilde K\)-finite smooth vectors, with its compatible actions of \(\mathfrak g\) and \(\widetilde K\). The real Lie algebra is \(\mathfrak g_0\), and \(\mathfrak g\) already denotes its complexification.

The [[node:unitary_shimura.normalized_principal_series|smooth normalized principal series]]
is formalized for supplied component homomorphisms of the inducing subgroup.

**Lemma.** The representation \(\mu_0\) occurs with multiplicity one in \(I_{\widetilde G}(\widetilde\delta,\nu)\) for every \(\nu\in\mathfrak a_\mathbb C^*\).

**Proof.** Restriction of the induced representation to \(\widetilde K\) is compact induction from \(\widetilde M\) and does not depend on \(\nu\). Frobenius reciprocity gives
\[
\operatorname{Hom}_{\widetilde K}
\bigl(\mu_0,I_{\widetilde G}(\widetilde\delta,\nu)\bigr)
\simeq
\operatorname{Hom}_{\widetilde M}
\bigl(\mu_0|_{\widetilde M},\widetilde\delta\bigr)
=
\operatorname{End}_{\widetilde M}(\widetilde\delta).
\]
The final space has dimension one by Schur's lemma, since
\(\mu_0|_{\widetilde M}=\widetilde\delta\). \(\square\)

**Proposition.** For every \(\nu\in\mathfrak a_\mathbb C^*\), exactly one irreducible composition factor of \(I_{\widetilde G}(\widetilde\delta,\nu)\) contains \(\mu_0\), and \(\mu_0\) has multiplicity one in that factor.

**Proof.** The principal series Harish-Chandra module has finite length. The operation of taking the \(\mu_0\)-multiplicity space is exact because finite-dimensional representations of a compact group are completely reducible. Along a composition series, the multiplicity of \(\mu_0\) is consequently the sum of its multiplicities in the successive irreducible factors. The preceding lemma states that this sum is one. Exactly one factor therefore contributes, and its contribution is one. The Jordan–Hölder theorem implies that the isomorphism class of this factor is independent of the composition series. \(\square\)

**Definition ([ABPTV, Definition 5.5](https://doi.org/10.1090/S0894-0347-06-00530-3)).** The **distinguished pseudospherical constituent**
\[
J_{\widetilde G}(\widetilde\delta,\nu)
\]
is the unique irreducible composition factor in the preceding proposition. Define
\[
CS(\widetilde\delta,\widetilde G)
=\{\nu\in\mathfrak a_\mathbb C^*:
J_{\widetilde G}(\widetilde\delta,\nu)\text{ is unitarizable}\}.
\]
Here **unitarizable** has the [[node:unitary_shimura.notation|fixed invariant-form meaning]]: the Harish-Chandra module admits a positive definite invariant Hermitian form. Its equivalence with infinitesimal equivalence to a unitary group representation is supplied by the standard unitarization theorem, retained as a separate prerequisite. This comparison relates the definition above to ABPTV's use of “unitary.”

For a split linear group, the same definition applies to a pseudospherical character of \(M\). In particular, the trivial character gives the usual spherical constituent.

**Remark.** This definition selects an irreducible composition factor, rather than asserting that the entire principal series is irreducible or unitary. When the real part of \(\nu\) is dominant, ABPTV realizes this factor as the image of the normalized long intertwining operator. The relation between that image, the radical of the associated Hermitian form, and the quotient is part of the [[node:unitary_shimura.distinguished_unitarity_criterion|unitarity criterion]].

**Remark.** Harish-Chandra's subquotient theorem, together with the Weyl invariance of \(\widetilde\delta\), implies that this is the unique irreducible representation containing \(\mu_0\) and having the infinitesimal character specified by the orbit \(W\nu\). Thus the parameter is specified modulo the Weyl group. This uniqueness theorem is an additional representation-theoretic input; multiplicity one inside a single principal series does not by itself prove uniqueness among all irreducible representations.

**Formalization status.** The
[[node:unitary_shimura.simply_connected_subgroup_lift|covering-section lemma]]
provides canonical lifts under the simply connected and locally path-connected
hypotheses on the subgroups. The
[[node:unitary_shimura.smooth_cover_product_factors|covering factor theorem]]
lifts smooth product factors once the base factors and the restricted local
diffeomorphisms are given. On the base group, multiplication of a closed
subgroup and a compact subgroup with trivial intersection is a global
diffeomorphism if the sum of the inclusion differentials is bijective.
For a regular element of the split Cartan, the Cartan and positive root
spaces together complement the fixed Lie algebra. Applying the product
theorem still requires identifying the original closed subgroup and its
differential image. Under the smooth factor hypotheses, the
[[node:unitary_shimura.smooth_compact_realization|compact realization]]
identifies the smooth \(K\)-finite equivariant function spaces and proves
multiplicity one for a smooth compact extension with irreducible restriction.
The [[node:unitary_shimura.distinguished_induced_constituent|distinguished subquotient theorem]]
constructs the irreducible subquotient of the actual smooth equivariant
function space under these factor hypotheses and a supplied complex Lie
algebra action. The subquotient contains the compact type with multiplicity
one and is unique up to isomorphism among the irreducible subquotients
containing that type. This construction applies to an ambient module of
arbitrary length.

For the [[node:unitary_shimura.normalized_principal_series|normalized principal series]],
the complex Lie action is the complexification of differentiated right
translation. The [[node:unitary_shimura.differentiated_induction|differentiation theorem]]
gives adjoint covariance and identifies the derivative of each smooth
finite-dimensional compact orbit with the restriction of the Lie action.
The inducing action is smooth if the compact Cartan projection
is continuous with discrete target and the logarithm of the split component
is smooth. Under \(G=BK\), evaluation at the identity gives finite
compact multiplicities. Every simple subquotient then satisfies the
Harish-Chandra conditions for the induced compact and Lie algebra actions.

Application to the original principal series requires the geometric Iwasawa
decomposition and its component homomorphisms. Finite generation of the
full induced module remains to be established. The formulation by a
composition series uses finite length of the original module. The Langlands
subquotient comparison and the classification at a fixed infinitesimal
character in [ABPTV, Proposition 5.6](https://doi.org/10.1090/S0894-0347-06-00530-3)
remain separate.
