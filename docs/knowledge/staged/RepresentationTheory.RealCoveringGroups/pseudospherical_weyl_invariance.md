---
id: unitary_shimura.pseudospherical_weyl_invariance
title: Metaplectic roots, centrality, and Weyl invariance of pseudospherical types
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.root_rotation_structure
- unitary_shimura.pseudospherical_types
- unitary_shimura.finite_central_character
- unitary_shimura.metaplectic_roots
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 4.5, p. 710, and Lemma 4.11, pp. 712-713
generality:
  reviewed: true
  prompt: Are all source restrictions retained, without claiming these geometric or analytic assertions follow from the spectral definitions?
  verdict: The original statement and its source proof discussion are retained; no Lean witness is supplied.
verification: {}
---

# Metaplectic roots, centrality, and Weyl invariance of pseudospherical types

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 4.5](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 710, and [Lemma 4.11](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 712-713. The first lemma gives the root-length criterion for metaplecticity in its simple simply connected scope. The second gives centrality, the pseudospherical central-character condition, and Weyl invariance in the broader setting specified there.

**Lemma.** Suppose that \(G\) is the split real form of a simple simply connected algebraic group and that \(\widetilde G\) is its nontrivial connected double cover.

1. If the root system is not of type \(G_2\), a root is metaplectic if and only if it is long. In type \(G_2\), every root is metaplectic.
2. For every nonmetaplectic root \(\beta\), the element \(\widetilde m_\beta\) is central in \(\widetilde M\).
3. An irreducible genuine representation \(\widetilde\delta\) is pseudospherical if and only if \(\widetilde\delta(\widetilde m_\beta)=\operatorname{id}\) for every nonmetaplectic root \(\beta\).
4. The Weyl group fixes the isomorphism class of every irreducible genuine pseudospherical representation of \(\widetilde M\).

**Proof.** The first assertion is the covering-group theorem cited in [ABPTV, Lemma 4.5](https://doi.org/10.1090/S0894-0347-06-00530-3). For \(m\in\widetilde M\), conjugation sends \(Z_\beta\) to \(Z_\beta\) or \(-Z_\beta\). Since \(\widetilde m_\beta^{-1}=\widetilde m_\beta\) for a nonmetaplectic root, exponentiation proves the second assertion. The operator \(\widetilde\delta(\widetilde m_\beta)\) then has eigenvalues in \(\{\pm1\}\), so excluding \(-1\) is equivalent to its being the identity. For a metaplectic root, genuineness gives
\(\widetilde\delta(\widetilde m_\alpha)^2=-\operatorname{id}\); its eigenvalues are therefore \(\pm i\), and the pseudospherical condition is automatic.

For the last assertion, irreducible genuine representations of \(\widetilde M\) are determined by their central characters, by the [[node:unitary_shimura.finite_central_character|finite central-character theorem]] ([ABPTV, Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3)). Conjugation by a representative \(\exp(\pi Z_\alpha/2)\) fixes that character: for a nonmetaplectic root the possible additional factor is \(\widetilde m_\alpha\), on which the character is trivial; for a metaplectic root the centrality of the element being conjugated forces the relevant root character to equal \(1\). This is the calculation of equations (4.12)-(4.16). Thus every simple reflection fixes the central character, and hence the isomorphism class. \(\square\)

This remains a separate theorem goal. The written proof discussion does not constitute a completed Lean proof. Formalization of the spectral definitions does not establish this assertion.
