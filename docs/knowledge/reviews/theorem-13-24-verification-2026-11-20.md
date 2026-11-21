# Theorem 13.24: mathematical and Lean verification

The complete deduction of Theorem 13.24 is verified at real infinitesimal
character, with Theorem 13.23 explicitly admitted, as requested.

## Statement and assumptions

The paragraph preceding Proposition 13.21 on ABPTV p. 741 restricts
consideration to real infinitesimal characters. Theorem 13.24 retains
this convention. Its formal conclusion is the image inclusion between
the existing `distinguishedComplementarySeries` sets intersected with
the respective real parameter domains. The source and target are the
original normalized principal-series families and their distinguished
ordinary constituents. Reducibility parameters are included.

The admitted theorem is expressed by the named hypothesis `h13_23`,
using the existing `DetectsSphericalUnitarity` predicate. No proof of
Theorem 13.23 is claimed. The hypotheses `hreal13_10` and `hreal13_21`
are precisely the prerequisite statements retained in the previously
verified Corollary 13.22. Verification of the present deduction does
not remove these hypotheses or verify their proofs. The constituent
equality supplied in the classical setting by Lemma 10.9 and Proposition
12.11 is used when supplying Proposition 13.21. No detection hypothesis
for the covering group is required.

## Proof

`theorem1324` directly applies the forward implication of
`corollary1322_real` to `h13_23`. The declaration
`theorem1324_unitarizable` gives the pointwise implication for each
real parameter and the original distinguished constituents.
`theorem1324_injOn` restricts the injective transpose of the Cartan
isomorphism to the real complementary series. No new mathematical
definition, replacement representation, or complementary-series set
is introduced.

The proof of the unrestricted complex-parameter inclusion of Theorem
1.4 requires the additional Levi reduction of Proposition 8.1. It is
separate from the present result and remains recorded separately.

## Verification

The complete first draft was preserved in
`lean/tmp/theorem1324/draft/` before verification began. One surplus
closing parenthesis in the first displayed conclusion was corrected,
and the revised complete draft was preserved before its successful
verification. No mathematical statement was changed by that correction.

The exact source
`ClassicalComplementaryInclusion.lean` and the complete proof
`lean/tmp/theorem1324/Complete.lean` both passed Lean 4.33.0. All three
transitive-axiom reports contain only `propext`, `Classical.choice`,
and `Quot.sound`. There is no `sorryAx` or custom axiom in these
reports: the admitted detection assertion remains an explicit theorem
hypothesis. The exact checks, source hashes, and unchanged inherited
sources are recorded in `lean/tmp/theorem1324/verification.json`.

All new Lean source lines have at most 100 characters. The design
review found 50 pre-existing findings and none in the new source.
The default project root includes the new source through
`RealCoveringGroups.lean`. No complete project build, commit, or
remote publication is asserted.
