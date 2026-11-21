# Actual differentiated representations and their Cartan weights

## Mathematical scope and alignment

The definition entry is
`unitary_shimura.differentiated_finite_representation`; the proposition
entry is `unitary_shimura.finite_representation_cartan_weights`.

`DifferentiatedFiniteRepresentation.lean` regards the original real
orbit differential and its existing complex-linear extension as Lie
algebra homomorphisms, using the already proved bracket identities.
The values are the original differential values. The real scalar
action on the complex endomorphisms is identified with its restriction
from complex scalars by `algebraMap_smul`. The original representation
space and group tangent are retained. The design and this scalar
identification are recorded in the design ledger.

`FiniteRepresentationCartanWeights.lean` restricts the actual
complexified differentiated action along the original inclusion of a
prescribed nilpotent complex Lie subalgebra. The Lie module is the
pullback of Mathlib's existing endomorphism evaluation action. Its
ordinary weight spaces are Mathlib's existing `LieModule.weightSpace`.
Neither an independently supplied infinitesimal action nor an
independently supplied spectral identity is used.

The generalized-weight decomposition of the actual Lie module
intersects a nonzero generalized eigenspace of an individual element
with a simultaneous generalized weight space. Disjointness for
different eigenvalues identifies the weight evaluation with the given
eigenvalue. Engel's theorem for the shifted action supplies an ordinary
weight vector. Conversely every ordinary weight vector is an
eigenvector for each element. The ordinary weight set is finite because
it embeds in the finite set of generalized weights.

Thus the eigenvalues of every element of the prescribed nilpotent
subalgebra are exactly its ordinary weight evaluations. Combining this
with both actual adjoint comparisons gives the spectral-level criterion
in terms of these weights. The converse comparison together with the
actual four-pi periods gives half-integrality of every tested ordinary
weight evaluation, including both possible signs in the comparison.
No compactness, faithfulness, or irreducibility assumption on the
representation is needed for these implications.

The definition entry has the definition-specific formalized status;
the weight assertions have proved status. Each public declaration has
the correct individual Blueprint reference and mathematical home.
ABPTV Lemma 4.18 remains staged. Its complete mathematical statement
and written proof are unchanged against the saved 2026-11-06 checkpoint.
Only its dependencies and formal-status discussion are extended.

## Verification

The complete sources passed Lean diagnostics without errors or warnings
and were compiled afresh into the isolated library. The definition
module has 89 lines and the weight module has 244 lines, all at most
100 characters. The reports are
`tmp/highest-weight-differentiated-representation-source-20261107.log`
and `tmp/highest-weight-actual-cartan-weights-source-20261107.log`.
Each object was written to a separate file before replacement,
preserving existing hardlinked objects.

`tmp/highest-weight-actual-cartan-weights-axioms-20261107.log` checks
all eight new declarations and five earlier assertions: the real and
complex bracket identities, actual adjoint spectral-level comparison,
preceding highest-weight spectral criterion, and odd-rank B converse.
All thirteen depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

The knowledge check reports zero errors and 28 warnings; none concerns
either new entry. The reverse-reference check reports 1721 matching
references, 76 Markdown-only references, sixteen Lean-only references,
and zero cross-mismatch. Reports are
`tmp/highest-weight-actual-cartan-weights-knowledge-20261107.log`
and `tmp/highest-weight-actual-cartan-weights-reverse-20261107.log`.

The separate preview is
`tmp/highest-weight-actual-cartan-weights-preview-20261107`.
The differentiated representation, Cartan weights, and full staged
theorem render respectively eight, 54, and 316 mathematical
expressions with no mathematical rendering errors or reported issues.
Both new pages, including the weight proof and its two corollaries,
were inspected visually. The rendered text has no unresolved node
reference. The report is
`tmp/highest-weight-actual-cartan-weights-render-20261107.json`.
The source and object manifest is
`tmp/highest-weight-actual-cartan-weights-source-manifest-20261107.json`.

No whole-project build, commit, staging, push, or remote publication is
asserted. Unrelated concurrent changes and publication history are
preserved.

## Next original-group assertion

Transfer the ambient coroot comparisons through the actual compact
subgroup differential. For a smooth homomorphism with injective
differential, complexification is injective and intertwines adjoint
actions. The existing scalar-part identity
`complexificationPart_baseChange` identifies the inverse image of the
complexified ambient Cartan with the complexification of its actual
real comap. The converse geometric comparison already expresses every
tested coroot as the image of a conjugated original compact generator,
so it also supplies its lift through this differential. This avoids
assuming the existence of those lifts independently.

The existing fixed-subgroup result
`range_mfderiv_preimage_cartanFixedSubgroup` is available when the
actual fixed-part identification is needed. The original normalized
rotation comparison gives the generator differential identity. Retain
the original cover and the original compact subgroup throughout.

The highest-weight and compact Weyl-dominance properties still have to
be established for the original constituent. The ordinary weight
spectrum proved here does not establish those properties. The
original root-system identifications and componentwise reductive
reduction also remain.
