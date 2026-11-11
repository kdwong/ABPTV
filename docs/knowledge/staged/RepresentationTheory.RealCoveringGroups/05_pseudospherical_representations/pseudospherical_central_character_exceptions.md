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
- unitary_shimura.central_character_extension_count
- unitary_shimura.connected_cover_center
- unitary_shimura.exceptional_coroot_parity_quotients
- unitary_shimura.pseudospherical_class_count
- unitary_shimura.transported_root_rotations
- unitary_shimura.symplectic_center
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

**Claim.** In the two families \(G\simeq\operatorname{Spin}(2n+1,2n)\) and \(G\simeq\operatorname{Sp}(4n,\mathbb R)\), there are exactly two isomorphism classes of irreducible genuine pseudospherical representations of \(\widetilde M\). Their central characters have equal restrictions to \(Z(\widetilde G)\). The negation in the hypothesis of [ABPTV, Lemma 5.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 715, is essential.

This remains a separate theorem goal. The written proof discussion does not constitute a completed Lean proof. Formalization of the spectral definitions does not establish this assertion.

**Formalization status.** The
[[node:unitary_shimura.pseudospherical_class_count|class-count theorem]]
gives the cardinality of the actual isomorphism classes from the projected
endpoint quotient, provided that the lifted endpoints generate a subgroup
omitting the nontrivial kernel element. It also proves agreement on the
global center when the projected endpoints generate a subgroup containing
\(Z(G)\). The
[[node:unitary_shimura.transported_root_rotations|rotation-transport theorem]]
proves the kernel exclusion if the compact normalizer acts transitively
on the nonmetaplectic roots and one such endpoint projects to a nonidentity
global central element. The actual projected quarter rotations act on the
Cartan by the root reflections in a faithful smooth realization.

The
[[node:unitary_shimura.exceptional_coroot_parity_quotients|integer-coordinate quotients]]
give index two for the images of the coroot generators under a surjective
evaluation map whose kernel lies in the subgroup they generate. In the
[[node:unitary_shimura.symplectic_center|real symplectic matrix group]],
the evaluated coroots of the short roots generate a subgroup containing
the global center in even rank and having index two in the diagonal sign
subgroup. Application to the original covers requires identifying the
projected covering-Cartan centers with the respective lattice images,
comparing the coroot values with the projected nonmetaplectic endpoints,
and establishing kernel exclusion. The spin case also requires identifying
the base center and the root transport in its compact normalizer.
