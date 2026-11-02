---
id: unitary_shimura.linear_pseudospherical_types
title: Pseudospherical types of possibly disconnected split linear groups
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_types
- unitary_shimura.distinguished_factor
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 4.19, p. 714, and Lemma 4.20, p. 715
generality:
  reviewed: true
  prompt: Are all source restrictions retained, without claiming these geometric or analytic assertions follow from the spectral definitions?
  verdict: The original statement and its source proof discussion are retained; no Lean witness is supplied.
verification: {}
---

# Pseudospherical types of possibly disconnected split linear groups

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 4.19](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 714, and [Lemma 4.20](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 715. These are the paper's assertions for possibly disconnected split linear groups and their pseudospherical representations.

**Proposition (linear groups; ABPTV, Lemmas 4.19-4.20).** Let \(H\) be the group of real points of a connected reductive algebraic group split over \(\mathbb R\); the real Lie group \(H\) need not be connected. Fix a split Cartan subgroup \(A_H\), a compatible maximal compact subgroup \(K_H\), and put \(M_H=A_H\cap K_H\). A character \(\delta:M_H\to\mathbb C^\times\) is pseudospherical if and only if
\[
\delta|_{M_H\cap H^0}=1.
\]
Equivalently, \(\delta\) is the restriction of a character of the finite component group \(H/H^0\). An irreducible representation of \(K_H\) is pseudospherical if and only if it is trivial on \(K_H\cap H^0=K_H^0\).

Put $\mathfrak a_H=\operatorname{Lie}(A_H)$. For every
$\nu\in\operatorname{Hom}_{\mathbb R}(\mathfrak a_H,\mathbb C)$,
let $I_H(\delta,\nu)$ and $J_H(\delta,\nu)$ denote the normalized
principal series and its distinguished constituent, with the
[[node:unitary_shimura.distinguished_factor|normalized-induction and distinguished-constituent conventions]]. One has
\[
I_H(\delta,\nu)|_{H^0}\simeq I_{H^0}(1,\nu),
\qquad
J_H(\delta,\nu)|_{H^0}\simeq J_{H^0}(1,\nu).
\]
In particular, unitarizability of \(J_H(\delta,\nu)\) is independent of the pseudospherical character \(\delta\). These assertions apply to the possibly disconnected associated linear group \(G^\sharp\).

**Proof.** In a linear group, the operators corresponding to \(iZ_\alpha\) have integral eigenvalues, and the elements \(m_\alpha=\alpha^\vee(-1)\) generate \(M_H\cap H^0\). The pseudospherical condition on a character is therefore equivalent to being trivial on that subgroup. The natural map \(M_H\to H/H^0\) is surjective and has kernel \(M_H\cap H^0\), which gives the character formulation. For a compact representation, the level bound \(1/2\) forces all these integral eigenvalues to vanish. The \(Z_\alpha\) span the semisimple compact Lie algebra; a split central torus contributes no nonzero compact Lie algebra. Thus the representation is trivial on \(K_H^0\), and the converse is immediate.

The identity \(H=H^0A_H\) identifies the restriction of the normalized principal series with the spherical principal series of \(H^0\). For the distinguished constituent, the restriction theorem is [ABPTV, Lemma 4.20](https://doi.org/10.1090/S0894-0347-06-00530-3); its irreducibility uses the multiplicity-one spherical compact type. Alternatively, the independence of unitarizability follows by tensoring with the relevant character of \(H/H^0\). That group is finite, so the character has absolute value one and the tensor operation preserves positive definite invariant forms. \(\square\)

This remains a separate theorem goal. The written proof discussion does not constitute a completed Lean proof. Formalization of the spectral definitions does not establish this assertion.
