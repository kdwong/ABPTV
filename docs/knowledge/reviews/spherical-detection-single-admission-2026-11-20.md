# Spherical detection: one admitted theorem

The detection assertions of Lemmas 12.1, 12.4, 12.7, and 12.9 now use
Theorem 13.23 as their sole admitted detection result. The implication
from positivity on a displayed family to positivity on the full petite
family is not admitted. The previous independent family assertions are
retained only as statements to be proved, not accepted hypotheses.

The new declaration
`Langlands.RealCoveringGroups.spherical_unitarizable_iff_of_theorem1323`
proves the common deduction. Theorem 13.23 is a named hypothesis on the
full family. The remaining hypotheses identify the original forms with
symmetric ordinary operators, express naturality of those operators,
and identify their irreducible Weyl supports. The proof applies the
existing ordinary-operator theorem from Proposition 13.21.

The type A draft has a checked conditional deduction from `h13_23` and
the original-family comparison. The revised symplectic statement likewise
specifies the full petite family and separates `h13_23` from
`hcomparison`. Neither comparison is asserted as a new external theorem.
The compact tables and earlier verification records are preserved.

The four applications still require the form and Weyl-support
identifications for the original principal series and the exact parameter
domain. Consequently the numbered-result records are partial. This
revision does not claim four completed original detection proofs.

The numbered dependency catalogue now records the direction from
Theorem 13.23 to these four assertions. A dependency on a later section
requires an explicit justification on that particular dependency;
circular dependencies remain forbidden. The 24 catalogue checks pass.
The offline progress report has been regenerated.

The common deduction and the type A and type C conditional deductions
have passed their source and transitive-axiom checks. The existing
differential-naturality prerequisite was also checked afresh. Their axiom reports contain
only `propext`, `Classical.choice`, and `Quot.sound`; Theorem 13.23 remains
an explicit hypothesis. The knowledge check has zero errors. The
whole-catalogue reverse-reference check reports six mismatches in the
Section 14 theta entries, outside the sources changed here. Design lint
reports 50 findings, none in the modified Lean sources. No whole-project
build or successful full blueprint refresh is asserted.

The exact source hashes and the remaining source checks are recorded in
`lean/tmp/spherical-detection-1323/verification.json`.
