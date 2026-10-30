---
id: unitary_shimura.classical_injection
title: The Classical Unitary Shimura Injection
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.associated_linear_group
- unitary_shimura.real_classical_injection
- unitary_shimura.complex_parameter_reduction
- unitary_shimura.distinguished_factor
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: "Theorem 1.4, page 703; Proposition 8.1, pages 724-726; Theorem 13.24, page 741"
    format: section
    note: "J. Adams, D. Barbasch, A. Paul, P. Trapa and D. A. Vogan Jr., Unitary Shimura correspondences for split real groups, JAMS 20 (2007), 701-751; https://doi.org/10.1090/S0894-0347-06-00530-3."
generality:
  reviewed: true
  prompt: "Does the main inclusion cover arbitrary complex parameters while keeping the classical-type and pseudospherical hypotheses?"
  verdict: "Yes. All simple root subsystems of a classical root system are classical; the real inclusion and Levi reduction give the full complex statement. Surjectivity is not asserted."
tags:
- unitary-shimura
- abptv
---

# The Classical Unitary Shimura Injection

Let \(G\) be the split real form of a simple simply connected complex
algebraic group of classical type. Let \(\widetilde G\to G\) be its
connected nontrivial double cover. Fix an irreducible genuine
[[node:unitary_shimura.pseudospherical_types|pseudospherical]]
representation \(\widetilde\delta\) of \(\widetilde M\). Let
\(G^\sharp\) be the [[node:unitary_shimura.associated_linear_group|associated linear group]]
and let \(D^t=(d\Psi)^t:\mathfrak a_{\mathbb C}^*
\longrightarrow(\mathfrak a^\sharp)_{\mathbb C}^*\) be the complexified
transpose of the Cartan comparison.

Define the complementary-series sets by
\[
\operatorname{CS}(\widetilde\delta,\widetilde G)
=\{\nu\in\mathfrak a_{\mathbb C}^*:
J_{\widetilde G}(\widetilde\delta,\nu)\text{ is unitarizable}\},
\]
and, for a
[[node:unitary_shimura.pseudospherical_types|linear pseudospherical character]]
\(\delta^\sharp\) of \(M^\sharp\),
\[
\operatorname{CS}(\delta^\sharp,G^\sharp)
=\{\lambda\in(\mathfrak a^\sharp)_{\mathbb C}^*:
J_{G^\sharp}(\delta^\sharp,\lambda)\text{ is unitarizable}\}.
\]
The distinguished factors are those of the
[[node:unitary_shimura.distinguished_factor|distinguished-factor theorem]].

**Theorem (Adams--Barbasch--Paul--Trapa--Vogan, [ABPTV, Theorem 1.4]).**
For every pseudospherical \(\delta^\sharp\), the restriction of \(D^t\)
is an injection
\[
\operatorname{CS}(\widetilde\delta,\widetilde G)
\longrightarrow\operatorname{CS}(\delta^\sharp,G^\sharp).
\]
Equivalently, for every complex parameter \(\nu\),
\[
J_{\widetilde G}(\widetilde\delta,\nu)\text{ unitarizable}
\quad\Longrightarrow\quad
J_{G^\sharp}(\delta^\sharp,D^t\nu)\text{ unitarizable}.
\]

**Proof.** The
[[node:unitary_shimura.real_classical_injection|real-parameter inclusion]]
holds for every classical simple factor. Every connected root subsystem
spanned by simple roots of a classical root system is again classical.
Thus every nontrivial restricted cover appearing in the
[[node:unitary_shimura.complex_parameter_reduction|complex-parameter reduction]]
satisfies its real-parameter hypothesis. The reduction proves the
displayed implication for every complex parameter and every
pseudospherical linear inducing character. Finally, \(D\) is a real
linear isomorphism, so its complexified transpose \(D^t\) is injective.
Its restriction to the nonlinear complementary-series set is therefore
an injection into the stated linear complementary-series set.
\(\square\)

## Remarks

This theorem proves one inclusion. Equality in this
generality is the proposed
[[node:unitary_shimura.conjectural_correspondence|unitary Shimura correspondence]].
The additional symplectic equality is a separate theorem proved using
theta correspondence.
