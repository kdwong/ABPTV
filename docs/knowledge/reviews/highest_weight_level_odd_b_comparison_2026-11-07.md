# Odd-rank B comparisons for the highest-weight level criterion

## Scope and alignment

The full ABPTV Lemma 4.18 remains staged. This record concerns the odd-rank
B case under an explicit standard-coordinate realization of the original
split root pairing and its canonical positive form. The semisimple Lie
algebra hypotheses, compact fixed subgroup, and faithful smooth real matrix
representation of the base group remain explicit. No faithful representation
of the covering group or product decomposition of that cover is assumed.

`OddTypeBRootFamily.lean` constructs the sum and difference on each coordinate
pair and the remaining short coordinate root. The family is orthogonal and
spanning; every member except the selected short root has maximal squared
length. It represents both lengths, and the selected member is strictly
short because the set of coordinate pairs is nonempty.

`OddTypeBStronglyOrthogonal.lean` applies the construction to the original
split Lie Cartan. Orthogonality to a maximal-length root gives strong
orthogonality. The only possible nonmaximal member is the selected short
root, so this covers every pair of distinct members. Spanning the actual
dual Cartan gives zero common root kernel.

`OddTypeBSplitGenerator.lean` proves the forward comparison for every
original normalized split generator at any prescribed fundamental Cartan
of the original cover. The constructed family represents its root length.
Covered Weyl transport, simultaneous Cayley conjugation, and covered
fundamental Cartan conjugacy give the required element in the original
inverse-image compact identity component. Irreducibility is explicit in
this forward assertion.

`OddTypeBNoncompactCoroot.lean` proves the converse for every noncompact
imaginary strictly short coroot at that same prescribed Cartan. The
combined Cayley and compact adjoint transformation identifies the original
split root pairing with the root pairing there, preserving coroots,
integer pairings, root differences, and canonical squared lengths. The
selected short member is noncompact. For another strictly short root not
equal to it up to sign, their difference is a root with Cartan integers
two and one. The established compact difference-root reflection gives
the comparison in the original cover. This converse does not require
irreducibility separately from its coordinate hypotheses.

`OddTypeBCorootConverse.lean` gives the converse for every noncompact
imaginary coroot. A root either has maximal squared length or is strictly
shorter than some root. The maximal case applies the established converse
and inverts its conjugating element; the other case applies the new
short-root converse. The inverse adjoint identity is proved on the actual
complexified Lie algebra. The identity-component assertion is retained.

The three admitted entries state precisely these conditional assertions.
Their declarations have individual Blueprint references and the expected
mathematical homes. The standard-coordinate definitions are reused.
The original full theorem and its written proof are unchanged, as checked
against the saved 2026-11-06 checkpoint. Only its dependencies and formal
status discussion are extended. Its status remains staged.

## Verification

All five complete source modules passed individual checks and were compiled
afresh into the isolated library. Reports under `tmp/` are:

- `highest-weight-odd-b-root-family-source-20261107.log`;
- `highest-weight-odd-b-strongly-orthogonal-source-20261107.log`;
- `highest-weight-odd-b-forward-source-20261107.log`;
- `highest-weight-odd-b-noncompact-converse-source-20261107.log`;
- `highest-weight-odd-b-full-converse-source-20261107.log`.

The report `highest-weight-odd-b-comparison-axioms-20261107.log` checks all
five new declarations together with the established type-B difference-root
assertion, covered noncompact-coroot difference comparison, type-G2 forward
comparison, and maximal-length noncompact-coroot converse. All nine depend
only on `propext`, `Classical.choice`, and `Quot.sound`. No additional axiom
or proof placeholder is used. New isolated objects were written to separate
files before replacement, preserving existing hardlinked objects.

The knowledge check reports zero errors and 28 warnings. No warning concerns
the three new entries. The reverse-reference check reports 1700 matching
references, 76 Markdown-only references, eight Lean-only references, and
zero cross-mismatch. These are the reports
`highest-weight-odd-b-knowledge-final-20261107.log` and
`highest-weight-odd-b-reverse-20261107.log`.

The separate preview `highest-weight-odd-b-preview-r2-20261107` renders the
coordinate family, strongly orthogonal family, odd-rank B comparisons, and
full staged theorem with respectively 22, 12, 52, and 316 mathematical
expressions and no reported mathematical rendering errors. The three new
pages were inspected visually. Their rendered text has no unresolved node
references. The render report is `highest-weight-odd-b-render-20261107.json`.
The source and object manifest is
`highest-weight-odd-b-source-manifest-20261107.json`.

No whole-project build, commit, staging, push, or remote publication is
asserted. Existing unrelated changes and publication history are preserved.

## Remaining original-theorem assertions

Identify the original irreducible root systems with their standard
coordinate realizations, including the canonical form. Complete the
componentwise reductive reduction without imposing a product decomposition
on the original cover. Apply the spectral criterion to the actual
highest-weight constituent, proving the required weight decomposition,
compact Weyl invariance, dominance, actual differential comparisons,
half-integrality, and constituent transfer. The full characterization
remains staged.
