# B. Compact types and subsequent theorems

[Section 4 overview](../topics.md)

Part A constructs the prescribed root elements and compact generators from the original group. The definitions below can also be stated conditionally on such a family; formalizing those definitions does not prove that the family exists.

## Definitions and obtained spectral consequences

- [Eigenvalues of root elements in a central double cover](root_element_spectral_lemmas.md) — proved under its stated hypotheses. Applies to the endpoint-square identities of Theorem III.
- [Spectral level of compact types](compact_type_level.md) — definition formalized. Defines spectral bounds for compact representation classes and proves invariance under sign.
- [Pseudospherical and Petite Compact Types](pseudospherical_types.md) — definition formalized. Defines pseudospherical, fine, and petite types for the prescribed family.

## Subsequent theorem goals

The following comparisons have separate Lean proofs under the hypotheses
stated in their entries.

- [The prescribed endpoint commutator and generation of Weyl invariance](root_endpoint_and_weyl_comparisons.md).
- [Highest-weight inequalities and the spectral bound](highest_weight_spectral_comparison.md).
- [Linear compact types and finite-index unitarity criteria](linear_pseudospherical_criteria.md).

- [Metaplectic roots, centrality, and Weyl invariance of pseudospherical types](pseudospherical_weyl_invariance.md) — the original normalized rank-one maps satisfy the root-length criterion of Lemma 4.5. The commutator formula and all four assertions of Lemma 4.11 are proved for the original split Cartan.
- [Highest-weight characterization of the level of a compact type](../../../../staged/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/02_compact_types/highest_weight_level.md) — the written proof includes the comparison with the prescribed imaginary coroots in both directions. The comparison remains to be formalized in Lean.
- [Pseudospherical types of possibly disconnected split linear groups](../../../../staged/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/02_compact_types/linear_pseudospherical_types.md) — Lemma 4.19 is proved for the original compact groups. Lemma 4.20 remains staged.

These subsequent theorems are not prerequisites for Part A. The extension of pseudospherical types and the distinguished constituent are treated in Section 5.
