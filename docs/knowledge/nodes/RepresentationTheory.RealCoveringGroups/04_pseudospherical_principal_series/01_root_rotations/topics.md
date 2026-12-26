# A. Four root-rotation results

[Section 4 overview](../topics.md)

[Proof overview and complete coverage of the former statement](root_rotation_structure.md).

The labels I–IV name the four results. A1–A7 name the existing groups of comparison assertions and supporting lemmas.

## I. Root homomorphisms and the coroot identity

[Theorem I](02_normalization/algebraic_root_homomorphisms.md) constructs the normalized Lie map, its unique smooth integration, the original coroot identity, and the covering lift. Comparison A1.1 supplies the original Cartan and roots. Comparison A1.2 identifies the differential of the original algebraic coroot.

- [Normalization lemmas](02_normalization/topics.md).
- [Smooth integration lemmas](03_integration/topics.md).
- [The all-parameter coroot comparison](06_coroot_endpoints/topics.md).
- [Smooth lifting through the given double cover](04_coverings_and_periods/rank_one_cover_factorization.md).

## II. Compact rotations and sign uniqueness

[Theorem II](05_compact_rotations/compact_root_rotation_construction.md) is proved in the earlier edition under the stated hypotheses. It constructs the curve in the original compact subgroup, identifies its exponential and endpoint, and compares different normalizations. A1.3 supplies the compact subgroup Lie structures, and A1.1 supplies the root comparison required by the sign theorem. The assumed original coroot differential identity gives the endpoint directly. Theorem I supplies the normalized maps when applying II to every root, but is not a dependency of II.

- [Compact-rotation existence and sign lemmas](05_compact_rotations/topics.md).
- [Endpoint membership and covering-lift comparison](06_coroot_endpoints/topics.md).

## III. Periods and endpoint squares

Use the existing [constructed-lift and period theorem](04_coverings_and_periods/integrated_root_rotation_periods.md). Its source-period and factorization lemmas establish the square dichotomy; the maps constructed in I and the identification in II supply its hypotheses.

- [The period theorem and its constituent lemmas](04_coverings_and_periods/topics.md).

## IV. The spectral corollary

Apply the existing [periodic-spectrum theorem](../../00_prerequisites/02_representations/periodic_compact_spectrum.md) to the smooth compact curve from II and its periods from III.

- [The spectral implication and its application](07_spectra/topics.md).

## Status of the comparisons

- [A1.1. Algebraic Cartan and Lie roots](01_algebraic_comparisons/algebraic_cartan_lie_comparison.md) — proved and required for I and the sign assertion in II.
- [A1.2. The original coroot differential](01_algebraic_comparisons/algebraic_coroot_differential.md) — proved and required for I.
- [A1.3. The compact subgroup Lie structures](01_algebraic_comparisons/cartan_fixed_lie_structure.md) — proved and used in II.
