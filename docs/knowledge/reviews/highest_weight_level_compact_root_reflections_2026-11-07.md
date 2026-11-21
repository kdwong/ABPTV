# Review: original compact-root reflections and tested-coroot invariance

The complete highest-weight level characterization remains staged and
unproved. Its original theorem statement and written proof are unchanged,
as compared verbatim with the preserved original body. Thirteen new
principal declarations prove the four assertions described below.

## Mathematical scope

`CompactCartanRootReality.lean` derives purely imaginary eigenvalues of
real adjoint operators from a negative definite symmetric invariant form.
It proves opposite ordinary root-space membership under real conjugation.
The application uses the actual ambient Killing pullback through the
injective map to the fixed algebra. The compact algebra may have a center.

`CompactRootTriple.lean` constructs the conjugate normalized root triple
for each nonzero root of the complexified real compact Cartan. The bracket
of a nonzero root vector with its negative real conjugate lies in the zero
root space, is nonzero, and has positive real root value. A positive real
rescaling gives the rank-one brackets and the positive coroot-pairing
identity. The fixed-range application derives the negative invariant
form and ordinary root spaces from the actual ambient map and Cartan.

`CompactRootReflection.lean` derives the cubic adjoint identity from those
normalized brackets. The original exponential at pi times the real part
of the normalized positive root vector realizes the reflection on the
whole complexified compact Cartan. The coefficient is the complex root
evaluation on that whole Cartan. The exponential belongs to the original
identity component by a continuous real exponential curve. The same map
normalizes the Cartan since the reflection is an involution. For a family
of roots positive in real evaluation on a Cartan element, the actual
ambient Killing pullback gives one real linear functional positive on
all the same constructed coroots. No independent representatives or
positive functional are assumed in this application.

`FundamentalCartanNormalizer.lean` uses the established centralizer theorem
to deduce preservation of the full real fundamental Cartan from
preservation of its compact fixed part. Its complex assertion reuses the
existing root equivalence under the original Cartan transport. If that
transport commutes with the involution, it preserves every scalar by
which the involution acts on a root space. The same equivalence preserves
coroots and canonical squared root lengths. Under normalization it acts
on the original root set, and consequently preserves both tested coroot
sets: the noncompact coroots, and the union of noncompact maximal-length
coroots with compact strictly shorter coroots. This set assertion is
applied componentwise in the full criterion; root-system recognition
and preservation of the original components still belong to that final
application.

The four nodes have been admitted with individual declaration witnesses.
No mathematical definition has been replaced or added. All sources use
the existing root spaces, coroots, scalar extensions, inverse-image
Cartans, Lie equivalences, and group exponential. The ledger precedes the
new constructions and the common-functional and tested-set assertions.

## Verification

All four complete sources passed fresh isolated source checks. The final
reports are `tmp/highest-weight-compact-root-reality-source-20261107.log`,
`tmp/highest-weight-compact-root-triple-source-20261107.log`,
`tmp/highest-weight-original-compact-reflection-positive-source-20261107.log`,
and `tmp/highest-weight-fundamental-normalizer-final-source-20261107.log`.
Their line counts are 188, 287, 273, and 172; every line has at most 100
characters. No source has a proof placeholder or an added axiom. Final
local diagnostics for the latter two sources have version 7, zero
diagnostics, and no remaining processing. Earlier unsuccessful local
checks are superseded by the final complete-source reports.

`tmp/highest-weight-compact-root-reflections-axioms-20261107.log` checks
all thirteen new principal declarations and twenty-eight earlier
assertions together. All forty-one depend only on `propext`,
`Classical.choice`, and `Quot.sound`. The report has no errors. New
isolated objects were written to separate files before replacement,
preserving shared hardlinked objects. Earlier source and object hashes
in the normalizer manifest remain unchanged except the authorized
umbrella import additions.

The knowledge check reports zero errors and 28 warnings. The reverse
check reports 1793 aligned declarations, 76 Markdown-only entries, nine
Lean-only declarations, and zero cross-mismatches. None of those warnings
concerns the four new nodes. Concurrent unrelated declarations account
for the change in the remaining Lean-only count. The design linter
reports fifteen existing findings, none in the four new sources.

The separate local preview is
`tmp/highest-weight-compact-root-reflections-preview-20261107`.
The four new pages and the full original staged theorem contain
respectively 42, 47, 40, 43, and 317 mathematical expressions, with zero
rendering errors or reported issues. All four new mathematical pages
were inspected visually. No page contains unresolved node-reference
text. The report is
`tmp/highest-weight-compact-root-reflections-render-20261107.json`.

The final source and object hashes are retained in
`tmp/highest-weight-compact-root-reflections-source-manifest-20261107.json`.
No whole-project build, commit, staging, push, or remote publication is
asserted. Concurrent unrelated sources and processes are preserved.
Temporary paths are relative to `C:/Users/kayue/Desktop/ABPTV`.

## Remaining original-theorem application

Apply the new compact reflection representatives and positive functional
to the prescribed original maximal torus and positive system. Derive
the compatibility with the ambient adjoint action from the original
group homomorphism and its differential, so preservation of the compact
Cartan implies preservation of the ambient fundamental Cartan and the
actual tested coroot set. In unequal rank these are distinct root
systems and are not identified by definition.

Complete the original root-system recognition with its canonical form,
the componentwise reductive reduction, the identity-component
representation identifications, and the final application of the
established spectral and highest-weight assertions. The original full
theorem has not been admitted or relabelled as proved.
