---
id: unitary_shimura.real_classical_injection
title: Classical Complementary-Series Inclusion at Real Parameters
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.linear_pseudospherical_types
- unitary_shimura.associated_linear_group
- unitary_shimura.distinguished_unitarity_criterion
- unitary_shimura.petite_weyl_constituents
- unitary_shimura.petite_positivity_transfer
- unitary_shimura.spherical_unitarity_detection
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Corollary 13.22 and Theorem 13.24, p. 741
generality:
  reviewed: true
  prompt: "Does the proof claim only the direction and parameter range supplied by petite positivity and linear detection?"
  verdict: "Yes. It gives nonlinear-to-linear unitarity for all real parameters of classical type. The converse and complex parameters require separate results."
tags:
- unitary-shimura
- abptv
---

# Classical Complementary-Series Inclusion at Real Parameters

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Corollary 13.22](https://doi.org/10.1090/S0894-0347-06-00530-3) and [Theorem 13.24](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 741. This is the real-parameter implication proved in Section 13. The reduction in [ABPTV, Proposition 8.1](https://doi.org/10.1090/S0894-0347-06-00530-3) is required for the full complex-parameter injection.

Let \(G\) be the split real form of a simple simply connected complex
algebraic group of classical type. Let \(\widetilde G\to G\) be its
connected nontrivial double cover. Fix an irreducible genuine
[[node:unitary_shimura.pseudospherical_types|pseudospherical]]
representation \(\widetilde\delta\) of \(\widetilde M\), and let
\(G^\sharp\) and \(D^t=(d\Psi)^t\) be the
[[node:unitary_shimura.associated_linear_group|associated linear group and parameter comparison]].

**Theorem (ABPTV, real-parameter assertion of [ABPTV, Theorem 13.24](https://doi.org/10.1090/S0894-0347-06-00530-3)).** For every
\(\nu\in\mathfrak a^*\),
\[
J_{\widetilde G}(\widetilde\delta,\nu)\text{ unitarizable}
\quad\Longrightarrow\quad
J_{G^\sharp}(1,D^t\nu)\text{ unitarizable}.
\]

**Proof.** The distinguished representations depend on the parameter
through its Weyl orbit. The comparison \(D^t\) is Weyl equivariant.
Consequently it suffices to consider a dominant real parameter \(\nu\).
Suppose that \(J_{\widetilde G}(\widetilde\delta,\nu)\) is unitarizable.
Its invariant positive definite form is in particular Hermitian, and the
[[node:unitary_shimura.distinguished_unitarity_criterion|Hermitian criterion]]
gives \(w_0\nu=-\nu\). The comparison \(D^t\) preserves dominance and
the Hermitian condition. Thus \(J_{G^\sharp}(1,D^t\nu)\) is Hermitian.

The form on the nonlinear representation is positive on every compact
isotypic component, hence on every petite compact type. The
[[node:unitary_shimura.petite_weyl_constituents|classical Weyl-constituent theorem]]
identifies both sets of Weyl constituents with the set of petite Weyl
representations. The
[[node:unitary_shimura.petite_positivity_transfer|positivity-transfer proposition]]
therefore makes the linear representation positive on its petite compact
types. Barbasch's
[[node:unitary_shimura.spherical_unitarity_detection|detection theorem]]
implies that the linear representation is unitarizable. \(\square\)

**Remark.** A pseudospherical character \(\delta^\sharp\) of \(M^\sharp\)
may replace the trivial character in the conclusion: the corresponding
linear distinguished representations have the same spherical restriction
to the identity component and the same unitarizability condition.
