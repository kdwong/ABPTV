# Original covering Cartan comparisons and highest-weight subtraction

## Mathematical scope and alignment

The original ABPTV Lemma 4.18 remains staged. Its full mathematical
statement and written proof are unchanged against the saved 2026-11-06
source. This review concerns four admitted prerequisites.

`CompactCartanPullback.lean` proves injectivity after complexification,
the inverse-image identity for a real Lie subalgebra, and nilpotence
of the complexified inverse image. For a smooth homomorphism with
finite kernel, it transfers both ambient adjoint comparisons to the
canonical inverse-image algebra in the represented group. The converse
comparison supplies every tested lift. No separate lift or range
hypothesis is imposed. Differential naturality gives the adjoint
identities on the original groups.

`CoveredCartanWeightComparison.lean` applies these assertions to the
original covering preimage and its actual projection. The prescribed
normalized rotations supply the generator differential identity. The
prescribed integrated root homomorphisms supply the four-pi periods.
Consequently both ambient comparisons imply the level criterion for
the actual ordinary weights, and every tested ordinary-weight value
is half-integral. The representation need not be irreducible for this
assertion. Differential injectivity and the periods are derived from
the covering and normalization results rather than assumed.

`CoveredFixedCartan.lean` identifies the actual inverse-image algebra
with the intersection of the ambient Cartan and the actual fixed Lie
algebra. The Lie isomorphism's underlying map is the actual projection
differential. Injectivity follows from the finite original kernel;
surjectivity follows from the existing original fixed-subgroup tangent
range theorem. The assertion holds for any ambient real Lie subalgebra.
No manifold structure on the whole covering group is needed.

`HighestWeightLowering.lean` proves negative generation in an
irreducible complex Lie module from a nonzero eigenvector for a
complementary subalgebra. Induction on the existing Lie span, using the
Lie module identity, proves invariance under that complementary
subalgebra. If the negative algebra is contained in the sum of the
prescribed negative ordinary weight spaces, the sum of weight spaces
below the given weight is negative-invariant and hence the whole module.
Independence of the generalized weight spaces of the nilpotent Cartan
then gives the additive-monoid subtraction property. The final corollary
derives the eigenvector-line hypothesis from the usual Cartan-weight
and positive-annihilation conditions and the triangular sum. Neither
generation nor the desired weight inequalities define highest weight.

All nine public declarations have individual Blueprint references and
their own admitted home entries. The design ledger records the actual
differential, inverse-image identification, and highest-vector argument.
No unrelated source or standing convention was changed.

## Verification

All four complete sources passed focused Lean checks and were compiled
afresh into the isolated library. The final sources have no diagnostic
errors or warnings. The source reports under `tmp/` are:

- `highest-weight-compact-cartan-pullback-source-20261107.log`;
- `highest-weight-covered-cartan-weights-source-20261107.log`;
- `highest-weight-covered-fixed-cartan-source-20261107.log`;
- `highest-weight-lowering-source-20261107.log`.

The combined report
`highest-weight-covered-cartan-weights-axioms-final-20261107.log`
covers all nine new declarations and five earlier assertions: actual
ordinary-weight spectra, adjoint level comparison, weight half-integrality,
original normalized-constituent transfer, and the odd-rank B converse.
All fourteen depend only on `propext`, `Classical.choice`, and `Quot.sound`.
New objects were written separately before replacement, preserving
existing hardlinked objects.

The knowledge check reports zero errors and 28 existing warnings. No
warning concerns the four new entries. The reverse-reference check
reports 1741 matching references, 76 Markdown-only references, eight
Lean-only references, and zero cross-mismatch. The reports are
`highest-weight-covered-cartan-knowledge-20261107.log` and
`highest-weight-covered-cartan-reverse-20261107.log`.

The separate preview is `tmp/highest-weight-covered-cartan-preview-20261107`.
The pullback, original-cover weights, fixed Cartan, highest-weight
lowering, and full staged theorem render respectively 57, 44, 22, 93,
and 316 mathematical expressions with zero mathematical rendering
errors or reported issues. The four new pages were inspected visually,
including the subtraction proof and corollary. No rendered page has
an unresolved node reference. The rendering report is
`highest-weight-covered-cartan-render-20261107.json`.

The source and object manifest is
`tmp/highest-weight-covered-cartan-source-manifest-20261107.json`.
The progress history and offline progress page record the admitted
assertions and retain the staged status of the original theorem.
No whole-project build, commit, staging, push, or remote publication
is asserted.

## Next original-constituent assertions

Prove that the differentiated action of the original connected
constituent is irreducible. A subspace preserved by its differential
is preserved by exponentials, and the connected group is generated
by exponentials. Existing results include
`LieGroups.lieExp_map`, `LieGroups.subgroup_eq_top_of_lieExp_mem`, and
`units_val_lieGroupExp`. The existing smooth-units realization in
`FiniteRepresentationLieDifferential.lean` retains the actual orbit
differential; reuse it rather than supply an independent Lie action.

Then construct the Cartan-weight and positive-annihilation conditions
for the actual highest-weight vector, identify the compact triangular
decomposition, and apply the proved subtraction theorem. Establish
compact Weyl invariance of the weights and tested coroots and the
dominant-chamber assertion. Identification of the original irreducible
root systems with the standard coordinate realizations and the
componentwise reductive reduction remain necessary for the full theorem.
