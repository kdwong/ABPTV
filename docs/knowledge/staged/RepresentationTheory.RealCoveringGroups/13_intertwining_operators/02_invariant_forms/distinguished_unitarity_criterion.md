---
id: unitary_shimura.distinguished_unitarity_criterion
title: Unitarity and the Long Intertwining Operator
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.pseudospherical_types
- unitary_shimura.distinguished_factor
- unitary_shimura.multiplicity_weyl_action
- unitary_shimura.hermitian_quotient
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equations (13.8)-(13.9) and Theorem 13.10, p. 738
generality:
  reviewed: true
  prompt: "Are real dominance, the Hermitian condition, normalization, and reducibility parameters retained?"
  verdict: "Yes. The parameter is real dominant; the principal-series forms are allowed to have a radical. The same statement applies to the linear setting with a pseudospherical character."
tags:
- unitary-shimura
- abptv
---

# Unitarity and the Long Intertwining Operator

**Accepted paper input.** [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) is explicitly admitted by the owner,
with the same status as [Theorem 13.23](https://doi.org/10.1090/S0894-0347-06-00530-3). The invariant-form criterion,
Hermitian-dual parameter comparison, distinguished-image identification,
and normalization of the resulting form are retained as hypotheses in
subsequent formal deductions. Their proofs are not formalized here.
The separately verified results on invariant forms and radical quotients
do not change the admitted status of this theorem.

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equations (13.8)-(13.9) and [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 738. This is the invariant-form criterion for real dominant parameters. The theorem concerns the distinguished constituent and positivity of the long intertwining operator on every compact type.

Use the [[node:unitary_shimura.notation|split-group notation]] and fix an
irreducible genuine [[node:unitary_shimura.pseudospherical_types|pseudospherical]]
representation \(\widetilde\delta\) of \(\widetilde M\). Let
\(\mu_0\) be its unique pseudospherical extension to \(\widetilde K\), and write
\(I(\widetilde\delta,\nu)\) and \(J(\widetilde\delta,\nu)\) for the
[[node:unitary_shimura.distinguished_factor|principal series and distinguished irreducible factor]].
Unitarizability has the meaning fixed in the notation node. The standard
unitarization theorem relating a positive definite invariant Hermitian
form to infinitesimal equivalence to a unitary group representation is a
separate external prerequisite.

For \(w\in W\), the standard intertwining operators have a meromorphic
continuation
\[
T(w,\widetilde\delta,\nu):I(\widetilde\delta,\nu)
\longrightarrow I(w\widetilde\delta,w\nu).
\]
Normalize these operators to be the identity on \(\mu_0\), using the
extension \(\mu_0\) to identify the copies of the inducing representation.
This normalization concerns the operators obtained by meromorphic
continuation of the standard integrals; it does not assert the existence
of operators merely from the prescribed value on one compact type.
Let \(w_0\) be the longest Weyl group element. For an irreducible
\(\widetilde K\)-representation \(\mu\), use the
[[node:unitary_shimura.multiplicity_weyl_action|multiplicity space]]
\[
E_\mu=\operatorname{Hom}_{\widetilde M}(V_\mu,V_{\mu_0}),
\qquad
T_\mu(\nu)=T(w_0,\mu,\widetilde\delta,\nu)\in\operatorname{End}(E_\mu).
\]
The compact-group invariant positive definite forms on \(V_\mu\) and
\(V_{\mu_0}\) give the usual Hilbert space form on \(E_\mu\).

**Theorem ([ABPTV, Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Suppose that
\(\nu\in\mathfrak a^*\) is real and dominant. Then
\(J(\widetilde\delta,\nu)\) admits a nonzero invariant Hermitian form if
and only if \(w_0\nu=-\nu\). When this condition holds, normalize the form
to be positive on \(\mu_0\). Then the following conditions are equivalent:

1. \(J(\widetilde\delta,\nu)\) is unitarizable.
2. For every irreducible \(\widetilde K\)-representation \(\mu\),
   \(T_\mu(\nu)\) is positive semidefinite.

The assertion also holds for a linear split group and a pseudospherical
character of \(M\), with the corresponding linear notation.

**Proof.** The standard Hermitian duality theorem for principal series
identifies the Hermitian dual of the distinguished factor with the
distinguished factor at parameter \(-\nu\), for real \(\nu\).
The uniqueness and Weyl-orbit characterization of distinguished factors
then give the Hermitian condition \(w_0\nu=-\nu\) when \(\nu\) is
dominant. These principal-series duality assertions are the external
representation-theoretic results used in [ABPTV, Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3); ABPTV cites
Knapp, *Representation Theory of Semisimple Groups*, Chapter VII, and
Barbasch's spherical-unitarity results for the linear case and the same
argument for the cover.

Assume the Hermitian condition. In the compact realization of the principal
series, the long normalized operator defines its invariant Hermitian
form. The standard image theorem identifies the image of this operator
with \(J(\widetilde\delta,\nu)\). Its kernel is the radical of the form.
On the \(\mu\)-isotypic summand the form is the tensor product of the
form defined by \(T_\mu(\nu)\) with a positive definite form on \(V_\mu\).
By the [[node:unitary_shimura.hermitian_quotient|Hermitian quotient lemma]],
positive semidefiniteness on this summand is equivalent to positive
definiteness on its quotient by the radical. Every vector of the
Harish-Chandra module belongs to a finite sum of compact isotypic
summands. Consequently the induced form on the distinguished factor is
positive definite if and only if every \(T_\mu(\nu)\) is positive
semidefinite. The normalization on \(\mu_0\) fixes the positive sign.
This proves the equivalence. \(\square\)

**Remark.** The kernel may be nonzero at a reducibility parameter. Thus
positive definiteness of \(T_\mu(\nu)\) is not the asserted condition.
The proof uses the actual radical and the actual distinguished factor;
positivity for an unrelated quotient is insufficient.
