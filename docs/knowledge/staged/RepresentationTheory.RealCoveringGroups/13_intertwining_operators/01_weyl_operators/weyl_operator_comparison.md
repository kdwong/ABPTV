---
id: unitary_shimura.weyl_operator_comparison
title: "Equality of the Weyl operators under the parameter comparison"
kind: lemma
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.rank_one_weyl_operator
  - unitary_shimura.associated_linear_group
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 13.7, p. 737
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The statement retains the specified assumptions; no Lean proof or independent statement review is asserted."
tags:
  - unitary-shimura
  - abptv
---

# Equality of the Weyl operators under the parameter comparison

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 13.7](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 737. This is the equality of the Weyl-operator expressions under the torus parameter comparison.

Use the root correspondence \(\alpha\leftrightarrow\alpha^\sharp\) and
the Weyl-equivariant isomorphism \(D=d\Psi:\mathfrak a^\sharp\to\mathfrak a\)
of [[node:unitary_shimura.associated_linear_group|the associated linear group]].
Put \(D^t\nu=\nu\circ D\). Let \(\sigma\) be any finite-dimensional
unitary representation of the common Weyl group, and fix one reduced
expression \(\underline w\). For every parameter \(\nu\) for which the
ordered products are defined,
\[
A_{\sigma,\tau}(\underline w,\nu)
=A_{\sigma,1}(\underline w,D^t\nu).
\]

*Proof.* For every simple root \(\alpha\), the coroot identity gives
\[
\langle D^t\nu,(\alpha^\sharp)^\vee\rangle
=\nu(D((\alpha^\sharp)^\vee))
=\tau_\alpha\langle\nu,\alpha^\vee\rangle.
\]
Weyl equivariance gives \(D^t(w_i\nu)=w_i(D^t\nu)\), so the same equality
holds for every factor in the ordered products. Thus corresponding
denominators, numerators, and factors coincide. Composing the equalities
in the specified order proves the assertion. \(\square\)

## Remarks

The proof applies to arbitrary complex parameters on the common domain of
definition. Assertions about adjoints or positivity require the additional
real-parameter and Hermitian hypotheses stated in
[[node:unitary_shimura.distinguished_unitarity_criterion|the unitarity criterion]].
