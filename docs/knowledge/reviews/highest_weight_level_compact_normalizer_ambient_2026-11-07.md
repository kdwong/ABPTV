# Review: the original compact projection and ambient Cartan preservation

The complete highest-weight level criterion remains staged and unproved.
The original theorem and written proof remain unchanged verbatim. This
review adds one proved original-cover assertion to the thirteen compact
root, reflection, positivity, and root-sign assertions recorded in
`highest_weight_level_compact_root_reflections_2026-11-07.md`.

## Scope and alignment

`CompactNormalizerAmbient.lean` uses the original compact projection
from the inverse image of the base fixed subgroup. Its actual differential
has range equal to the fixed Lie algebra by the existing covering tangent
theorem. The real compact Cartan is the original inverse image of the
ambient fundamental Cartan under that same differential.

If the actual compact adjoint action normalizes the complexification of
that inverse-image Cartan, real parts give preservation of the real
inverse image. Equality follows by dimension. The actual adjoint
differential naturality identity then gives preservation of the compact
fixed part of the ambient Cartan. The established centralizer
characterization gives preservation of the whole original real Cartan.
Its complexification is preserved by the same actual adjoint map.

The projected group element is fixed by the original group involution.
Differentiating conjugation therefore proves commutation of the ambient
adjoint map with the differential involution. Complexification gives the
required commutation on the whole original complexified ambient algebra.
Neither a separate equivariance map nor ambient Cartan normalization is
assumed. No faithful representation of the cover is required.

The ambient Lie algebra remains semisimple in this assertion. The
prescribed maximal-torus identification and self-centralizing fixed-part
hypothesis, the compatible positive element, original root-system
recognition, componentwise reductive reduction, and final highest-weight
application remain necessary for the complete theorem. The new assertion
discharges the original projection-equivariance obligation identified in
the preceding review; it does not discharge those other obligations.

The source has one mathematical home node and one principal declaration
witness. No new mathematical definition or altered theorem statement is
introduced. The design-ledger entry and staged mathematical statement
preceded the source. The final admission preserves the original full
theorem's staged status and mathematical body.

## Verification

The complete 155-line source passed a fresh isolated source check,
retained in `tmp/highest-weight-compact-normalizer-ambient-source-20261107.log`.
Every source line has at most 100 characters; the source has no proof
placeholder or added axiom. Final local diagnostics have version 3,
zero diagnostics, and no remaining processing, retained in
`tmp/highest-weight-compact-normalizer-ambient-lsp-final-20261107.json`.

`tmp/highest-weight-compact-normalizer-ambient-axioms-20261107.log` checks
the new declaration together with the preceding forty-one assertions.
All forty-two use only `propext`, `Classical.choice`, and `Quot.sound`.
The isolated object was written to a new file before replacement.
All preceding Lean sources and isolated objects retain their hashes,
apart from the authorized umbrella import addition.

The final knowledge check reports zero errors and 28 warnings. The
reverse-reference check reports 1798 aligned declarations, 76 Markdown-only
entries, five Lean-only declarations, and zero cross-mismatches. None
concerns this new node. The change from 1793 aligned and nine Lean-only
declarations includes four unrelated concurrent admissions. The design
linter still reports fifteen existing findings, none in the new source.
The focused diff whitespace check passes.

The fresh preview is
`tmp/highest-weight-compact-normalizer-ambient-preview-20261107`.
The new original-cover statement and full staged theorem have respectively
23 and 317 mathematical expressions, with zero rendering errors or
reported issues. The new statement and proof were inspected visually;
neither page contains unresolved node-reference text. The report is
`tmp/highest-weight-compact-normalizer-ambient-render-20261107.json`.

The final source and object hashes are retained in
`tmp/highest-weight-compact-normalizer-ambient-source-manifest-20261107.json`.
No whole-project build, commit, staging, push, or remote publication is
asserted. Concurrent unrelated sources and processes are preserved.
Temporary paths are relative to `C:/Users/kayue/Desktop/ABPTV`.
