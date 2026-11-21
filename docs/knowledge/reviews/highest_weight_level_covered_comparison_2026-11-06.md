# Highest-weight level: comparisons in the original double cover

The original highest-weight characterization, ABPTV Lemma 4.18, remains staged and incomplete. This record establishes the covering-group assertions below under their stated semisimple hypotheses.

## Verified scope

Let p be the original smooth central double-cover projection, and let the fixed subgroup downstairs be defined by the supplied smooth automorphism. Its differential is a Cartan involution. The involution on the total Lie algebra is intertwined with that differential by the actual covering differential. The compact subgroup upstairs is the original inverse image of the fixed subgroup. A faithful smooth real matrix representation is required only downstairs.

The new module `CoveredImaginaryCorootConjugacy.lean` proves six assertions:

- `exists_preimageIdentity_adjoint_eq_half_bracket_of_square`: the compact quarter-angle rotation belongs to the identity component of the original inverse-image subgroup. This assertion does not require semisimplicity or compactness of the entire fixed subgroup.
- `exists_preimageIdentity_conjugates_compact_short_coroot_of_cayley`: every compact imaginary strictly short coroot at the Cayley Cartan of the supplied maximal-length strongly orthogonal family is conjugate, up to sign, to a same-length normalized split generator. The root system is irreducible and not of type G2.
- `exists_preimageIdentity_maps_fundamentalCartan`: two real Cartans with self-centralizing fixed parts are conjugate under that same compact identity component.
- `exists_preimageIdentity_conjugates_maximal_split_generator`: a prescribed split generator of maximal canonical squared length is conjugate to a noncompact imaginary coroot of maximal canonical squared length at an arbitrary prescribed fundamental Cartan.
- `exists_preimageIdentity_lieAdjoint_mem_of_splitCartan`: an anti-fixed vector is conjugate into the prescribed subalgebra when that subalgebra is negated and is the centralizer of the supplied element it contains. The proof uses the Killing form and does not require an inverse-transpose condition on the faithful representation.
- `exists_preimageIdentity_conjugates_maximal_noncompact_coroot`: a maximal-length noncompact coroot is conjugate, up to sign, to an original normalized split generator. The positive invariant form is supplied explicitly, so the canonical form is included.

The last four assertions assume compactness of the fixed subgroup downstairs. The Cartan and root comparisons retain the stated semisimple hypotheses. Maximal canonical length across an entire semisimple root system has not been substituted for maximal length within every irreducible component.

The two finite-kernel exponential adjoint identities in `LieGroupAdjointCubic.lean` and the representation-free half-bracket conclusion in `CompactShortCoroot.lean` were already accepted before this continuation. The revised proof of `exists_compactIdentity_conjugates_compact_short_coroot_of_cayley` in `ImaginaryCorootConjugacy.lean` is now accepted as well. Its statement and docstring agree verbatim with the preceding accepted version.

## Verification

The isolated source checks succeeded. Their current reports are:

- `tmp/highest-weight-short-converse-refactor-resumed-20261106.log`;
- `tmp/highest-weight-covered-six-comparisons-source-20261106.log`.

The combined report `tmp/HighestWeightCoveredComparisonAxioms.lean` prints all six new declarations, the three supporting finite-kernel and half-bracket declarations, and the earlier refactored converse. Every one of these ten declarations depends only on `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or additional custom axiom occurs. The output is `tmp/highest-weight-covered-comparison-final-axioms-20261106.log`.

The knowledge check reports zero errors and 28 warnings. The reverse-reference check reports 1637 matching references, 76 Markdown-only references, seven Lean-only references, and no cross-mismatch. The two additional Lean-only references concern the concurrently developed principal-series comparison, not the covered-coroot assertions. The compact-coroot entry has aligned formal references. The supporting spectral-comparison entry retains its preceding pending alignment status; this record does not assert a complete alignment review of all its earlier results.

The original full theorem and written proof, before the formal-status discussion, agree verbatim with the saved version. Only the formal-status discussion has been revised to reflect the covered comparisons. The compact-types catalogue and offline progress record were updated. No full project build, commit, or remote publication is asserted.

The separate preview is `tmp/highest-weight-covered-comparison-preview-20261106`. The compact-coroot entry, spectral-comparison entry, staged full theorem, and finite-kernel adjoint entry render with 232, 1132, 313, and 78 mathematical expressions, respectively. All four have zero mathematical rendering errors and no reported rendering issues. The new covered coroot and Cartan statements and the finite-kernel formula were inspected visually. The report is `tmp/highest-weight-covered-comparison-render-20261106.json`.

All temporary paths are relative to `C:/Users/kayue/Desktop/ABPTV`. The isolated Lean library is `tmp/highest-weight-lean-lib`. The associated source and compiled-object hashes are recorded in `tmp/highest-weight-covered-comparison-source-manifest-20261106.json`.

## Remaining assertions

The supplied strongly orthogonal families must still be constructed in every required nonexceptional component. The compact short-coroot converse must be transported from the constructed Cayley Cartan to an arbitrary prescribed fundamental Cartan. The forward comparison for arbitrary prescribed split short roots and the exceptional noncompact short-root cases in odd-rank type B and in type G2 remain.

The componentwise reductive reduction and the actual compact highest-weight application to the original covering group also remain. The full characterization must retain its original root set, all constituents, and original spectral definition of level. None of the conditional family assertions in this record completes that characterization.
