---
id: unitary_shimura.pseudospherical_central_character_exceptions
title: Exceptional global central characters of pseudospherical types
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_types
- unitary_shimura.finite_central_character
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 5.1(2), p. 715, with proof on p. 716; Proposition 5.6, pp. 718-719
generality:
  reviewed: true
  prompt: Are all source restrictions retained, without claiming these geometric or analytic assertions follow from the spectral definitions?
  verdict: The original statement and its source proof discussion are retained; no Lean witness is supplied.
verification: {}
---

# Exceptional global central characters of pseudospherical types

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 5.1(2)](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 715, with proof on p. 716; [Proposition 5.6](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 718-719. This is the exceptional global-central-character classification in [ABPTV, Lemma 5.1(2)](https://doi.org/10.1090/S0894-0347-06-00530-3), used in the final qualification of [ABPTV, Proposition 5.6](https://doi.org/10.1090/S0894-0347-06-00530-3). It is supplementary to the root-rotation argument.

Let $n\geq1$. Suppose that $G$ is the split real form of a simple
algebraically simply connected group, and that $\widetilde G\to G$
is its connected nontrivial double cover. The following assertion is
under these Section 5 hypotheses; it does not concern a trivial cover.

**Claim.** In the two families \(G\simeq\operatorname{Spin}(2n+1,2n)\) and \(G\simeq\operatorname{Sp}(4n,\mathbb R)\), there are two genuine pseudospherical \(\widetilde M\)-representations having the same character on \(Z(\widetilde G)\). A character of \(Z(\widetilde G)\) therefore does not specify \(\widetilde\delta\) in these families. The negation in the hypothesis of [ABPTV, Lemma 5.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 715, is essential.

This remains a separate theorem goal. The written proof discussion does not constitute a completed Lean proof. Formalization of the spectral definitions does not establish this assertion.
