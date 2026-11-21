# Lemma 13.13: mathematical and formal verification

Lemma 13.13 is verified in its full scalar assertion on the original
principal-series multiplicity spaces. The mathematical draft is
`lean/tmp/lemma1313/proof.md`. The first mathematical and Lean drafts were
preserved in `lean/tmp/lemma1313/draft/` before their first Lean checks.

## Mathematical scope

The original normalized rank-one integral is constructed for every positive
real coroot parameter. It intertwines both the compact group and the full
complex Lie algebra at the reflected inducing parameter, and is normalized
to the identity on the original pseudospherical compact extension. The other
inducing coordinates are arbitrary complex numbers. The proof uses the
original Borel differential, root decomposition, inducing logarithm, and
literal normalized principal-series functions.

Every map on an actual absolute-weight Cartan subrepresentation extends
equivariantly to the whole compact representation. Every resulting Cartan
map has a smooth original principal-series Frobenius representative, with
the literal orbit formula and evaluation at the identity. The constructed
original joint intertwiner gives exactly the normalized multiplicity
integral under this correspondence. The character-weight spaces are proved
equal to the eigenspaces of the existing imaginary differential.

The standard family fixed before ABPTV (13.8) is understood through its
analytic definition: meromorphy after compact Frobenius evaluation and
continuation of the normalized original rank-one integral. This definition
is formalized on the full actual Cartan multiplicity space. Preservation
of absolute-weight summands and their scalar actions are conclusions, not
hypotheses. The positive-real original joint operator and all restricted
meromorphic continuations are constructed. The meromorphic identity
principle identifies those restrictions with the given standard family.

All three weight families and both signs are included. The quarter-rotation
phase is retained, so the normalized scalar is the ratio of uncentered
Fourier moments. Reversing the finite product gives the exact floor-indexed
expression (13.14). Empty products give the two minimal scalars. Endpoint
character incompatibility proves that the excluded actual multiplicity
spaces are zero. The denominator polynomial is nonzero. Ordinary values
are asserted at continuous parameters with nonzero displayed denominators;
meromorphic equality is equality on punctured neighborhoods after each
evaluation. Values assigned at a pole are not ordinary operators.

## Formal verification

All 27 supporting source files passed focused checks with Lean 4.33.0 in
the project's Lake environment, using a separate output directory. Their
current SHA-256 hashes match their successful check records. The source and
verification records are listed in
`lean/tmp/lemma1313/complete-source-manifest.json`. No new source contains
`sorry`, `admit`, a custom axiom, or an unsafe declaration. Every new Lean
line has at most 100 characters.

The combined assertion file `lean/tmp/lemma1313/AxiomsComplete.lean` checked
all 54 principal definitions and theorems together. Every transitive axiom
report contains only `propext`, `Classical.choice`, and `Quot.sound`.
The complete output is `lean/tmp/lemma1313/AxiomsComplete.log`, with its
successful source hash and exit code in the adjacent result record.
Earlier compact and Lie comparison reports also passed.

The necessary existing analytic, smooth induction, finite-representation,
Cartan/root, and Frobenius prerequisites were checked in the separate
directory as required. Unrelated pre-existing admitted declarations in an
imported algebraic-torus file do not occur in any of the 54 transitive
axiom dependencies.

The final original assembly is
`exists_original_rankOne_intertwiner_and_scalar_continuation` in
`OriginalRankOneScalarFamily.lean`. The full-family restriction and exact
floor formula are in `StandardRankOneAbsoluteScalars.lean`; original
Frobenius existence is in `OriginalRankOneFrobenius.lean`. The supporting
entry lists all 54 checked declarations, and the default project umbrella
imports all 27 sources through their mathematical dependencies.

A complete project build has not been run for this change. No commit or
remote publication is asserted. The existing complete-build records in
the project progress report concern earlier sources.

## Catalogue and local blueprint

The design review found 50 pre-existing findings in other files and none
in the 27 new sources. The final live catalogue check passed with zero
errors and 37 warnings concerning other entries; no warning concerns the
new entry. Its output is `knowledge-complete-live.log`. An ambiguous
source-local citation in a corollary heading was removed before that
final live check.

The final fixed-source blueprint refresh passed. Its declaration comparison
reported 5,079 matched references and zero cross-mismatches; the 115
Markdown-only and 406 Lean-only notices concern the existing catalogue.
The verified graph has 697 nodes and 2,310 edges. The full refresh output
is `blueprint-complete.log`. The local preview is
`../tmp/lemma1313-blueprint`.

The installed publication manifest confirms that all 27 published Lean
source hashes agree exactly with their successful check records. The
generated supporting page contains all 54 principal declarations, and
the paper page records Lemma 13.13 as proved. All 141 mathematical
expressions extracted from those two pages passed rendering with their
specified KaTeX 0.16.46 library, whose integrity was checked against the
page's declaration. There were no mathematical rendering errors.
These results are recorded in `published-proof-review.json` and
`math-render-review.json`. The default project root's inclusion of all
27 modules was checked separately.

The mathematical source is [ABPTV, Lemma 13.13 and (13.14)-(13.15)](https://math.mit.edu/~dav/shimurav3.pdf), author-preprint page 40,
journal page 740. The standard-family convention is stated immediately
before (13.8), on author-preprint page 38.
