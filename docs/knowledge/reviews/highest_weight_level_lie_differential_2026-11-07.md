# Lie brackets of the actual representation differential

## Scope and alignment

The admitted entry `unitary_shimura.finite_representation_lie_differential`
proves that the original real orbit differential and its existing
complex-linear extension preserve Lie brackets. The group is a
finite-dimensional real Lie group and the representation is the given
smooth finite-dimensional complex representation. Compactness and
faithfulness of the representation are not assumed.

In a finite complex basis, the original representation determines a
homomorphism into the units of the existing continuous endomorphism
algebra. Its values are finite sums of rank-one operators applied to
the orbit maps of basis vectors, so the homomorphism is smooth. The
established differential comparison with such a homomorphism identifies
its Lie algebra differential with the original orbit differential.
Bracket preservation is then transported through the same basis
equivalence. On the complexification, the identity on pure tensors
follows from the scalar-extension bracket and complex bilinearity;
tensor induction gives the complete assertion.

The original differential definitions and all earlier public statements
are preserved. No replacement infinitesimal action, additional
mathematical definition, or custom axiom is introduced. These assertions
are prerequisites for applying Lie algebra weight theory to the actual
compact constituent. They do not yet supply its highest weight,
dominance properties, or the original compact Cartan identifications.
The original reductive and root-system comparisons also remain necessary.
ABPTV Lemma 4.18 remains staged. Its complete mathematical statement and
written proof are unchanged against the saved 2026-11-06 checkpoint.

## Verification

`FiniteRepresentationLieDifferential.lean` has 138 lines, each at most
95 characters. Both public assertions have individual Blueprint
references to their mathematical home. The complete source passed Lean
diagnostics without errors or warnings and was compiled afresh into the
isolated library. Its report is
`tmp/highest-weight-lie-differential-source-20261107.log`.
The object was written to a separate file before replacement, preserving
the existing hardlinked objects.

`tmp/highest-weight-lie-differential-axioms-20261107.log` checks both new
assertions together with all four preceding actual adjoint-differential
and spectral assertions, the highest-weight spectral criterion, and the
odd-rank B converse. All eight depend only on `propext`, `Classical.choice`,
and `Quot.sound`.

The knowledge check has zero errors and 28 warnings; none concerns the
new entry. The reverse-reference check has 1713 matching references,
76 Markdown-only references, five Lean-only references, and zero
cross-mismatch. Reports are
`tmp/highest-weight-lie-differential-knowledge-20261107.log` and
`tmp/highest-weight-lie-differential-reverse-20261107.log`.

The separate preview is
`tmp/highest-weight-lie-differential-preview-20261107`.
The new proposition and the full staged theorem render respectively
13 and 316 mathematical expressions, with zero mathematical rendering
errors or reported issues. The new page was inspected visually and has
no unresolved node reference. Its render report is
`tmp/highest-weight-lie-differential-render-20261107.json`.
The source and object manifest is
`tmp/highest-weight-lie-differential-source-manifest-20261107.json`.

No whole-project build, commit, staging, push, or remote publication is
asserted. Unrelated concurrent changes and publication history are
preserved.
