# Original algebraic-group integration and its central double cover

The smooth integration step following ABPTV (4.3), p. 710, is now checked
on the original real-point group. The theorem
`existsUnique_rankOneHom_of_algebraicGroup` constructs the unique smooth
homomorphism from Ma's original real SL2 with the full prescribed
differential. Its assumptions are the original affine finite-type group
scheme, its regular-function topology, a given compatible finite-dimensional
boundaryless real Lie-group structure, and the prescribed real sl2 Lie
homomorphism. It does not assume a faithful representation, smoothness
of such a representation, an integrating group map, or a period.

The algebraic embedding theorem is applied to the original scheme and
original group law. Its target is the original determinant-localization
general linear group. The checked Hopf construction agrees definitionally
on both the original over-scheme and the whole group object. These
affine-base comparisons have their own exact-scope proposition; they
do not promote the older arbitrary-base general-linear definition.

The actual induced map on the original real points is injective because
the scheme morphism is a closed immersion. Matrix coordinates are
continuous by the existing regular-function topology. Inverse coordinates
are continuous by the original real-point inversion. Extending matrix
entries to complex numbers and applying the existing matrix-to-endomorphism
algebra equivalence gives a faithful continuous complex representation.
The checked automatic smoothness theorem makes that representation smooth.
The previously checked linear rank-one integration theorem applies.

The theorem
`exists_rankOneHom_and_smooth_cover_rotation_of_algebraicGroup` then
constructs the smooth lift through the original Ma central double cover,
its actual one-parameter rotation, its four-pi period, its two-pi kernel
image, its endpoint square and the metaplectic alternatives. Neither the
linear-group map nor its covering lift is supplied in this theorem.

The reused sources are pinned at:

- [TauCeti embedding](https://github.com/TauCetiProject/TauCeti/blob/634a8ec47d4dcde270b20916368f5ab2497ab353/TauCeti/Algebra/AlgebraicGroup/Representation/Embedding.lean).
- [TauCeti automatic smoothness](https://github.com/TauCetiProject/TauCeti/blob/634a8ec47d4dcde270b20916368f5ab2497ab353/TauCeti/Geometry/Lie/AutomaticSmoothness.lean).
- [LieGroups Lie II](https://github.com/ramlaf/lean-LieGroups/blob/a8a082a47a0be44919942743a941c6b46bd07649/LieGroups/LieII.lean).

Focused Lean checks of all five added principal modules succeeded. The
five original general-linear and embedding declarations, four real-point
representation declarations, seven complex-representation and integration
declarations, and the combined covering declaration have only propext,
Classical.choice and Quot.sound. The complete types of both integration
theorems and the covering corollary were inspected. The root manifest's
ten original dependency entries and their actual revisions are unchanged;
all 231 recorded external source hashes agree.

The full root-rotation theorem remains staged without a Lean witness.
The current normalization theorems retain explicit central-radical
and derived-Cartan assumptions; the separate ideal-complement hypothesis
was removed in the checked reductive strengthening. Deducing the necessary
algebraic and Lie-theoretic comparisons from the original group, comparing
the diagonal with the original algebraic coroot for every nonzero real
parameter, and proving endpoint membership in the original M remain.
The new covering corollary constructs its curve in the original total
covering group; it does not assert the missing compact-subgroup or M
membership comparisons.

This is a local change. No commit, push, or full Langlands build is claimed.
The RealCoveringGroups umbrella and the new LinearAlgebraicGroups umbrella
also passed their focused Lean checks. The knowledge check has zero
errors and 21 inherited warnings; the reverse check reports 653 linked
declarations, 69 mathematical-only entries and zero mismatches. The
design linter retains its 15 earlier findings, with none in the newly
added modules. The fresh preview has 339 nodes, 704 HTML pages, 722 Lean
links and 136 module links, with zero static issues or broken links.
All 40 checked dependency paths lead through the full staged theorem
to the two main targets.
The reductive derived-algebra strengthening and constructed normalized-root
corollary are checked in the separate reductive-normalization review.
The further algebraic comparisons remain unproved.
