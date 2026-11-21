# Adjoint equivariance of the actual representation differential

## Mathematical scope

The admitted entry is `unitary_shimura.adjoint_differential_spectra`.
It proves adjoint equivariance of the existing real orbit differential
and its existing complex-linear extension, preservation of every
eigenvalue under adjoint conjugacy, and equivalence of the actual level
condition with the absolute eigenvalue bounds on a prescribed set of
complex directions under two-sided adjoint comparisons up to sign.

The representation and its differential are the original objects;
neither a replacement infinitesimal action nor an assumed spectral
identity occurs. The real equivariance proof differentiates the actual
representation identity for conjugation after a finite-dimensional
linear identification. The complex result follows by tensor induction.
The original represented group element and its inverse identify the
eigenspaces. Negation preserves absolute eigenvalue bounds, and the two
geometric comparisons give both directions of the level equivalence.

The statements apply to the Lie algebra of the represented group itself.
They do not yet identify the original ambient coroots with elements of
the compact subgroup's complexified Lie algebra. They also do not prove
the actual highest-weight decomposition, compact Weyl dominance, or
the reductive and original-root identifications. Those assertions remain
necessary for ABPTV Lemma 4.18. Its full statement and written proof are
unchanged against the 2026-11-06 checkpoint, and its status remains staged.

## Verification

`FiniteRepresentationAdjoint.lean` has 205 lines, each at most 100
characters. The four public declarations have individual Blueprint
references to the same mathematical home. The existing definitions are
reused, and no new mathematical definition or custom axiom is introduced.
The complete source passed Lean diagnostics and was compiled afresh into
the isolated library. The report is
`tmp/highest-weight-adjoint-differential-source-20261107.log`.
There is one unused-section-variable suggestion for the real equivariance
theorem and no reported proof error. The isolated object was written to
a separate file before replacement.

`tmp/highest-weight-adjoint-differential-axioms-20261107.log` checks the
four new assertions together with the preceding highest-weight spectral
criterion, odd-rank B converse, and type-G2 forward comparison. All seven
depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The knowledge check has zero errors and 29 warnings. No warning concerns
the new entry. The reverse-reference check has 1704 matching references,
76 Markdown-only references, ten Lean-only references, and zero
cross-mismatch. Reports are
`tmp/highest-weight-adjoint-differential-knowledge-20261107.log` and
`tmp/highest-weight-adjoint-differential-reverse-20261107.log`.

The separate preview is
`tmp/highest-weight-adjoint-differential-preview-20261107`.
The new proposition and the full staged theorem render respectively
37 and 316 mathematical expressions, with zero mathematical rendering
errors or reported issues. The new mathematical page was inspected
visually, and its rendered text has no unresolved node reference.
The render report is
`tmp/highest-weight-adjoint-differential-render-20261107.json`.
The source and object manifest is
`tmp/highest-weight-adjoint-differential-source-manifest-20261107.json`.

No whole-project build, commit, staging, push, or remote publication is
asserted. Unrelated concurrent changes and the original publication
history are preserved.
