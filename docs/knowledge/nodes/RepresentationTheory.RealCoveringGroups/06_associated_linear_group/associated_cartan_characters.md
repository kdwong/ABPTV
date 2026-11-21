---
id: unitary_shimura.associated_cartan_characters
title: Characters of the Associated Compact Cartan
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.associated_linear_group
  - unitary_shimura.associated_root_datum_and_cartan_image
  - unitary_shimura.linear_pseudospherical_types
  - unitary_shimura.metaplectic_roots
  - unitary_shimura.pseudospherical_weyl_invariance
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAssociatedCartanCharacters
  declarations:
    - Langlands.RealCoveringGroups.OriginalAssociatedCartanCharacterComparison
    - Langlands.RealCoveringGroups.OriginalAssociatedCartanCharacterCases
    - Langlands.RealCoveringGroups.exists_original_geometric_associated_cartan_characters
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Lemma 6.4, pp. 720–721
tags:
  - unitary-shimura
  - abptv
---

# Characters of the Associated Compact Cartan

The four assertions and their mathematical proof appear in [[result:6.4]].
[ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3)

For a chosen realization of the associated root datum, the compact Cartan
map is induced by the algebraic torus homomorphism with the prescribed
cocharacter map. Its target is the image of the centre of the original
covering compact Cartan. The character comparison uses the same coroot
indexing for the torus homomorphism, the endpoint formulas, and the
metaplectic root criterion.

The combined declaration constructs the original coroot-lattice lift by
the differential of the actual split torus. It proves the compact Cartan
comparison for each associated root datum, including the character action
on genuine pseudospherical isomorphism classes. The axiom check reports
`propext`, `Classical.choice`, and `Quot.sound`.
