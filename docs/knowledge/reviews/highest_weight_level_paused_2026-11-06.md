# Highest-weight level: paused progress, 6 November 2026

The work is paused at the user's explicit request. The original
highest-weight characterization remains incomplete and staged.

## Verified progress since the preceding complete verification record

The exponential adjoint identities now hold for a smooth homomorphism
with finite kernel. The declarations
`lieAdjoint_lieGroupExp_smul_eq_iff_of_finite_ker` and
`lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker` are incorporated
in `LieGroupAdjointCubic.lean` and have passed the source check.
Their individual axiom reports contain only `propext`, `Classical.choice`,
and `Quot.sound`.

The representation-free Lie algebra assertion
`exists_compact_short_coroot_eq_signed_half_bracket_of_cayley` is
incorporated in `CompactShortCoroot.lean` and has passed the source check.
For the supplied family of maximal-length strongly orthogonal roots, every
compact imaginary strictly short coroot at the Cayley Cartan is, up to
sign, a normalized half bracket with the required double-bracket identity.
Its axiom report contains only the same three logical axioms.

The temporary proof `HighestWeightCoveredQuarterRotation.lean` is accepted.
Its public assertion
`exists_preimageIdentity_adjoint_eq_half_bracket_of_square` constructs
\(k\in p^{-1}(G^\Theta)^0\) satisfying
\[
\operatorname{Ad}(k)X=\tfrac12[Z,X]
\]
when \([Z,[Z,X]]=-4X\) and \(dp(Z)\) is fixed by \(d\Theta\).
The cover is the original smooth central double cover. Only the base
group is required to have a faithful smooth matrix representation.
The proof uses the finite-kernel homomorphism obtained by composing
that representation with the original covering projection. Both the
rotation assertion and the private Cartan-involution transport lemma
have only the three logical axioms above. These two temporary assertions
have not been incorporated in a principal source module.

## Unchecked changes preserved

`ImaginaryCorootConjugacy.lean` has a proof refactoring of
`exists_compactIdentity_conjugates_compact_short_coroot_of_cayley`
through the newly verified Lie algebra assertion. Its statement and
docstring are unchanged. This revised proof body has not been checked.
The preceding accepted source is preserved in
`tmp/HighestWeightImaginaryCorootBeforeCoveredReduction.lean`.
The isolated compiled object for this module still represents the
preceding accepted proof, rather than this unchecked refactoring.

`tmp/HighestWeightCoveredCompactShortConverse.lean` contains the proposed
converse in the original smooth central double cover. It includes the
accepted covered rotation proof and the proposed final application of
the Lie algebra half-bracket assertion. The final application has not
been checked. It assumes the supplied maximal-length family and the
compatibility of the cover Lie algebra involution with the actual
covering differential. It assumes no group involution on the total cover.

The written compact-coroot entry includes these covered statements, but
their formal registration and final alignment remain pending. Its alignment
status is therefore recorded as pending. No principal covered-conjugacy
module has been created.

## Verification evidence

The latest accepted reports are
`tmp/highest-weight-finite-kernel-cubic-final-check-20261106.log`,
`tmp/highest-weight-pure-short-converse-check-20261106.log`,
`tmp/highest-weight-covered-quarter-rotation-final-check-20261106.log`, and
`tmp/highest-weight-covered-short-prerequisites-final-20261106.log`.
The last report confirms both source-module checks. It retains the
unused finite-dimensional section-instance warning on the original
`lieAdjoint_lieGroupExp_smul_eq_iff` declaration; the original declaration
was preserved.

The earlier complete nine-declaration report is
`tmp/highest-weight-all-short-converse-final-axioms-20261106.log`.
Its review record is
`highest_weight_level_all_compact_short_converse_2026-11-06.md`.
The knowledge and reverse-reference totals in that record describe the
preceding completed checks. They have not been repeated for the current
unfinished covered statements and proof refactoring. No full project
build is asserted.

All temporary paths are relative to
`C:/Users/kayue/Desktop/ABPTV`. No proof check was running when the pause
request was inspected. No new proof check or build was started to save
this record.

## Resumption and remaining assertions

Resume only upon the user's request. Check the revised
`ImaginaryCorootConjugacy.lean` and the full covered-converse temporary
proof before recording either as accepted. Incorporate the covered
rotation and covered converse only after their final statements and
axioms are checked, then finish the corresponding mathematical references
and rendered-page inspection.

The original characterization still requires the appropriate families in
every nonexceptional component, comparison with arbitrary prescribed
fundamental Cartans, forward Weyl transport for arbitrary prescribed
split short roots, the exceptional noncompact short-root cases in
odd-rank type \(B\) and type \(G_2\), the componentwise reductive
reduction, and the actual covering-group highest-weight application.
