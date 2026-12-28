---
id: unitary_shimura.weyl_operator_comparison
title: "Equality of the Weyl operators under the parameter comparison"
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.rank_one_weyl_operator
  - unitary_shimura.associated_linear_group
  - unitary_shimura.associated_root_datum_and_cartan_image
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedWeylOperators
  declarations:
    - Langlands.RealCoveringGroups.weylWordOperator_comp
    - Langlands.RealCoveringGroups.associated_weylWordOperator_eq
    - Langlands.RealCoveringGroups.associatedDual_weylWordOperator_eq
    - Langlands.RealCoveringGroups.associatedDual_weylWordOperator_eq_metaplectic
    - Langlands.RealCoveringGroups.associated_complex_weylWordOperator_eq
    - Langlands.RealCoveringGroups.associatedDual_complex_weylWordOperator_eq
    - Langlands.RealCoveringGroups.associated_rational_weylWordOperator_eq
    - Langlands.RealCoveringGroups.associatedDual_rational_weylWordOperator_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 13.7, p. 737
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The comparison is for every representation of the common Weyl group and every fixed word. Coroot scaling and reflection intertwining are discharged for both prescribed associated Cartan maps. The ordinary domains and the rational identity are distinguished."
tags:
  - unitary-shimura
  - abptv
---

# Equality of the Weyl operators under the parameter comparison

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 13.7](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 737. This is the equality of the Weyl-operator expressions under the torus parameter comparison.

Use the root correspondence $`\alpha\leftrightarrow\alpha^\ell`$ and
the Weyl-equivariant isomorphism $`D=d\Psi:\mathfrak a^\ell\to\mathfrak a`$
of [[node:unitary_shimura.associated_linear_group|the associated linear group]].
Put $`D^t\nu=\nu\circ D_\mathbb C`$, where $`D_\mathbb C`$ is the complex
scalar extension. Let $`\sigma`$ be any complex representation of the common
Weyl group, and fix a word $`\underline w`$ in roots, in particular any
reduced expression of any $`w\in W`$. Corresponding ordinary domains are
equal, and on that domain

$$
A_{\sigma,\tau}(\underline w,\nu)
=A_{\sigma,1}(\underline w,D^t\nu).
$$

The equality also holds as an identity of rational operator-valued functions
of $`\nu`$, without finite-dimensionality or unitarity assumptions.

*Proof.* For every simple root $`\alpha`$, the coroot identity gives

$$
\langle D^t\nu,(\alpha^\ell)^\vee\rangle
=\nu(D((\alpha^\ell)^\vee))
=\tau_\alpha\langle\nu,\alpha^\vee\rangle.
$$

Weyl equivariance gives $`D^t(w_i\nu)=w_i(D^t\nu)`$, so the same equality
holds for every factor in the ordered products. Thus corresponding
denominators, numerators, and factors coincide. Composing the equalities
in the specified order proves the ordinary-operator assertion.

For the rational assertion, choose a rational basis $`(b_j)`$ of the coroot
space, put $`F=\mathrm{Frac}(\mathbb C[X_j])`$, and extend $`\sigma`$ to
$`F\otimes_\mathbb C E`$. Apply the same argument to the universal parameter
$`b_j\mapsto X_j`$. Every denominator is a polynomial with constant term
$`1`$, hence is nonzero. This proves the identity in the rational-function
field. $`\square`$

The reflection identities are explicit in both constructions of the associated
datum: the retained-system map is $`2I`$, and the dual-system map is $`2\Gamma`$,
where the normalized invariant-form isomorphism $`\Gamma`$ intertwines the
corresponding reflections. Its coroot multiplier is twice the relative squared
root length, which the preceding root-length results identify with the
metaplectic multiplier. Thus the specialized conclusions assume no additional
operator comparison or Weyl-equivariance assertion.

## Remarks

The proof applies to arbitrary complex parameters on the common domain of
definition. Assertions about adjoints or positivity require the additional
real-parameter and Hermitian hypotheses stated in
[[node:unitary_shimura.distinguished_unitarity_criterion|the unitarity criterion]].
