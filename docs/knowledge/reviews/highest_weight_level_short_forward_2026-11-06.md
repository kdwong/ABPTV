# Highest-weight level: forward short-root comparison at a prescribed Cartan

The full characterization remains staged and incomplete. The forward short-root comparison is now proved in the original semisimple smooth central double cover under the stated self-centralizing maximal-length-family hypothesis. Together with the previously verified converse, this establishes both short-root comparisons under that hypothesis.

## Exact scope and remaining assertions

The base group has a faithful smooth real matrix representation and a smooth automorphism whose differential is a Cartan involution and whose fixed subgroup is compact. The original covering differential identifies the corresponding Cartan involution upstairs. The original split Cartan is negated by that involution, and the prescribed nonzero normalized root homomorphisms have the negative-transpose compatibility. The split root system is irreducible and not of type G2. A supplied strongly orthogonal family of maximal canonical squared length has compact span containing its common centralizer in the fixed Lie algebra.

Every strictly short original split generator is conjugate up to sign, under the identity component of the original inverse-image fixed subgroup, to a compact imaginary strictly short coroot of the same canonical squared length at every prescribed stable real Cartan whose fixed part is self-centralizing. The proof constructs the selected long-root plane from the family hypothesis. No per-root plane, short-root representative, faithful representation upstairs, or group involution upstairs is assumed.

The remaining original assertions are existence of the required long-root families in the nonexceptional nonsimply laced components, the exceptional noncompact short-coroot comparisons in odd-rank type B and type G2, the componentwise reductive reduction, and the highest-weight application to the actual irreducible identity-component constituent. The original full theorem statement and written proof are unchanged verbatim, as checked against the preserved cover-progress checkpoint.

## Verified declarations

- `Langlands.RootData.exists_signed_half_sum_in_orthogonal_family`, in `LongRootFamily.lean`.
- `Langlands.RealCoveringGroups.exists_nonorthogonal_member_of_selfCentralizing_maximal_family`, in `SelfCentralizingRootDetection.lean`.
- `Langlands.RealCoveringGroups.exists_short_string_in_selfCentralizing_maximal_family`, in `SelectedShortRootPlane.lean`.
- `Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_short_generator_at_fundamentalCartan`, in `CoveredShortGeneratorAtFundamentalCartan.lean`.

The first assertion is a root-system proposition and uses an orthogonal family, not a Lie algebra. The second proves root detection from the centralizer hypothesis. The third constructs the two selected long ends and both short directions. The fourth proves the original covering-group comparison, including strict shortness of the resulting root. The four mathematical entries have accepted statements and proofs and aligned declaration references.

## Verification

The accepted source and object reports are `tmp/highest-weight-selected-short-plane-final-source-20261106.log`, `tmp/highest-weight-self-centralizing-root-detection-object-20261106.log`, `tmp/highest-weight-selected-short-string-source-20261106.log`, and `tmp/highest-weight-covered-short-forward-corrected-source-20261106.log`. The root-system source retains two unused section-hypothesis warnings; the covering-group source retains an unused stability-hypothesis warning. No statement was weakened to resolve a proof error.

`tmp/highest-weight-short-forward-final-axioms-20261106.log` reports only `propext`, `Classical.choice`, and `Quot.sound` for all four declarations. There is no `sorryAx` or additional custom axiom. Objects were written afresh and then replaced only inside the isolated library; shared hardlinked outputs were not overwritten in place.

The knowledge check reports zero errors and 28 existing warnings. The reverse-reference check reports 1656 matching references, 76 Markdown-only references, five Lean-only references, and zero cross-mismatch. The respective reports are `tmp/highest-weight-short-forward-knowledge-20261106.log` and `tmp/highest-weight-short-forward-reverse-20261106.log`. No new warning concerns the four admitted entries.

The local preview is `tmp/highest-weight-short-forward-preview-20261106`. The four new entries and the full staged theorem have respectively 30, 35, 28, 60, and 315 mathematical expressions, with zero mathematical rendering errors and no reported issues. The new covering-group statement and the root-system proof were inspected visually. The report is `tmp/highest-weight-short-forward-render-20261106.json`.

The umbrella imports, catalogues, full-theorem formal-status discussion, dated progress, and offline progress page were updated. All new source files are below the file-size and line-width limits and contain no proof placeholders. No full project build, commit, push, or remote publication is asserted. The goal remains active; this is not a pause or a claim that the full theorem is proved. Temporary paths are relative to `C:/Users/kayue/Desktop/ABPTV`.
