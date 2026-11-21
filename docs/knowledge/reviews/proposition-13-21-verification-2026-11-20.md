# Proposition 13.21: mathematical and Lean verification

Proposition 13.21 is proved under the explicitly accepted Theorem 13.10
and the standard-intertwiner factorization (13.12). The owner authorized
Theorem 13.10 on 20 November 2026, including the normalized-form
identification at reducibility parameters. Equation (13.12) retains the
accepted status used in Corollary 13.19. They occur as ordinary theorem
hypotheses, not custom axioms.

## Mathematical scope

The final declaration is `original_petite_positivity_transfer` in
`OriginalPetitePositivityTransfer.lean`. It retains the existing
`CompactMultiplicity`, `compactMultiplicityRepresentation`,
`petiteCompactTypes`, `petiteWeylConstituents`,
`weylTypeEquivOfMulEquiv`, and `IsNonnegativeOnCompactFamily`.
No new definition is introduced. The original constituent sets occur
literally; their equality is not replaced by equality of multiplicities.
The existing contravariant multiplicities are used on both sides.

Both applications of the formalized Corollary 13.19 are explicit:
`compact_petite_intertwiner_product` for the covering side and
`linear_petite_intertwiner_product` for the linear side. Membership in
the existing petite families supplies the required level bounds.
No simple-intertwiner identity is assumed. Lemma 13.7 supplies the
parameter comparison through `weylWordOperator_comp`.

Maschke's theorem supplies equivariant projections onto irreducible
subrepresentations. Naturality gives invariant restrictions and the
intertwining identities with any matching constituent on the other
side. Exclusion of negative eigenvalues proves positivity by the
finite-dimensional spectral theorem. The proof requires neither an
isometric intertwining map nor equality of constituent multiplicities.
Zero eigenvalues are allowed.

The regular identities extend to all common ordinary values. The proof
uses punctured parameter lines and continuity after arbitrary linear
evaluations. Thus no value at a pole is assigned by field inversion at
zero; common removable values and reducibility parameters are included.
The explicit `h13_10` and `h13_10'` are the precise symmetry and
compact-family form identifications furnished by the accepted theorem.
They are not proved by the finite-dimensional argument.

## Formal verification

The complete first draft was preserved before verification in
`lean/tmp/prop1321/draft/`. The final complete proof is
`lean/tmp/prop1321/Complete.lean`; the mathematical proof is
`lean/tmp/prop1321/proof.md`.

All four new sources passed focused checks with Lean 4.33.0:

- `WeylOperatorPositivity.lean`;
- `PetitePositivityTransfer.lean`;
- `PetiteConstituentComparison.lean`;
- `OriginalPetitePositivityTransfer.lean`.

The complete proof passed a separate joint check. All ten
transitive-axiom reports contain only `propext`, `Classical.choice`,
and `Quot.sound`. There are no admitted proofs or additional axioms.
The source hashes, successful exit records, and unchanged verified
13.19 and Weyl-operator sources are recorded in
`lean/tmp/prop1321/verification.json`. The successful sources have no
line exceeding 100 characters. Earlier unsuccessful diagnostics,
where retained, are separate from the final successful records.

The three necessary existing auxiliary sources were also freshly
checked in the separate verification directory. Other work and its
verification processes were preserved. The default project root imports
the final module through `RealCoveringGroups.lean`. A complete project
`lake build`, a commit, and remote publication are not asserted.

The design review found 50 pre-existing findings and none in the four
new sources. No new definition or replacement of a mathematical object
was introduced. The theorem statements and proofs were reviewed against
the original compact and Weyl categories, including the normalization,
ordinary-value conditions, and accepted analytic hypotheses.

The source is [ABPTV, Proposition 13.21](https://math.mit.edu/~dav/shimurav3.pdf#page=41),
journal page 741. The label in the paper is Proposition, not Corollary.

## References and mathematical rendering

The structural knowledge check passed with zero errors and 46 warnings.
The reverse-reference check reported 5115 agreements, 115 Markdown-only
references, 406 Lean-only references, and zero cross-mismatches.
Both checks used the installed explicit-universe compatibility correction.

Concurrent unrelated changes prevented an atomic copy of the entire
working tree. The retained private source copy was therefore separately
checked and rendered. All four verified Lean sources, the supporting
statement, and the paper's Proposition 13.21 agree with the current
sources. The preview does not certify the entire current working tree.
Its provenance is recorded in
`../tmp/prop1321-blueprint/publication.json` relative to the project root.

Both rendered mathematical entries retain the accepted Theorem 13.10 and
(13.12), the explicit applications of 13.19, and all principal Lean
declarations. All 55 mathematical expressions passed strict KaTeX
0.16.46 rendering without errors. The exact comparisons are retained in
`lean/tmp/prop1321/blueprint-review.json` and
`lean/tmp/prop1321/math-render-review.json`. The offline progress page was
also regenerated from the mathematical entries.
