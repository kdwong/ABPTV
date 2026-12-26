---
id: unitary_shimura.pseudospherical_central_character_exceptions
title: Exceptional global central characters of pseudospherical types
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.spin_pseudospherical_central_characters
- unitary_shimura.symplectic_pseudospherical_central_characters
- unitary_shimura.original_pseudospherical_central_character_bijection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSpinPseudosphericalClasses
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSymplecticPseudosphericalClasses
  declarations:
  - Langlands.RealCoveringGroups.exists_original_pseudospherical_classes_of_typeB
  - Langlands.RealCoveringGroups.map_center_original_symplectic_coveringCartan
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 5.1(2), p. 715, with proof on p. 716; Proposition 5.6, pp. 718-719
verification:
  alignment: aligned
---

# Exceptional global central characters of pseudospherical types

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 5.1(2)](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 715, with proof on p. 716; [Proposition 5.6](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 718-719. This is the exceptional global-central-character classification in [ABPTV, Lemma 5.1(2)](https://doi.org/10.1090/S0894-0347-06-00530-3), used in the final qualification of [ABPTV, Proposition 5.6](https://doi.org/10.1090/S0894-0347-06-00530-3). It is supplementary to the root-rotation argument.

Let $n\geq1$. Suppose that $G$ is the split real form of a simple
algebraically simply connected group, and that $\widetilde G\to G$
is its connected nontrivial double cover. The following assertion is
under these Section 5 hypotheses; it does not concern a trivial cover.

**Claim.** In the two families \(G\simeq\operatorname{Spin}(2n+1,2n)\) and \(G\simeq\operatorname{Sp}(4n,\mathbb R)\), there are exactly two isomorphism classes of irreducible genuine pseudospherical representations of \(\widetilde M\). Their central characters have equal restrictions to \(Z(\widetilde G)\). The bijective comparison in part (4) of [[result:5.6]] uses the exclusions in the [[node:unitary_shimura.original_pseudospherical_central_character_bijection|corrected Lemma 5.1(1)]], which also exclude the odd-rank split spin groups of rank at least three.

**Proof.** In the spin case the calculation for a root system of type
$B_{2n}$ gives the class count and the common global character.
The [[node:unitary_shimura.spin_pseudospherical_central_characters|Spin comparison]]
identifies this calculation with the one for the given real group.
In the symplectic case the center of the covering Cartan projects onto
the full finite Cartan subgroup. The
[[node:unitary_shimura.symplectic_pseudospherical_central_characters|symplectic comparison]]
then gives the count and the equality on the global center. $\square$
