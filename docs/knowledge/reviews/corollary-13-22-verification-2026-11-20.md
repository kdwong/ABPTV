# Corollary 13.22: mathematical and Lean verification

Both inclusions of Corollary 13.22 are proved for the original normalized
principal series and its original distinguished ordinary quotient.
The owner requested the complete first draft before verification and
authorized using formalized prerequisite statements without first
verifying their proofs.

## Mathematical scope

The normalized-Hermitian-form existence comparison from Theorem 13.10
and the prescribed parameter comparison is `h13_10`. Proposition 13.21
on the specified petite compact families is `h13_21`. These are explicit
theorem hypotheses. Equality of the petite Weyl constituent sets is
required when supplying Proposition 13.21. Neither prerequisite proof
is verified by the present deduction, and neither is a custom Lean axiom.

Linear spherical detection gives the covering-to-linear inclusion.
Covering detection gives the reverse inclusion independently of linear
detection. When both detection hypotheses hold, the compared sets are
equal. The parameter comparison is injective on the entire complex-valued
real-linear dual. Its image of the real domain is exactly the real domain
on the linear side. The corollary retains the real-parameter context
stated immediately before Proposition 13.21 in the paper.

The detection hypotheses are the existing `DetectsUnitarity` and
`DetectsSphericalUnitarity` predicates. The complementary series is the
existing `distinguishedComplementarySeries`. The target inducing
character and distinguished compact type are trivial. No replacement
representation or complementary-series definition is introduced.
The existing chosen ordinary quotient represents the existing
distinguished constituent by its uniqueness theorem and multiplicity one.

Unitarizability supplies a positive invariant form directly. Such a form
is nondegenerate and normalized, and is nonnegative on every compact
isotypic subspace. The Hermitian existence comparison supplies the
corresponding normalized form. Proposition 13.21 transfers nonnegativity,
and detection gives unitarizability. Zero values are permitted throughout;
reducibility parameters are included. The reverse inclusion uses the
same argument in the opposite direction. The proof does not infer
existence of forms from a vacuous equivalence between their positivity
conditions.

## Verification

The complete first draft was preserved in `lean/tmp/cor1322/draft/`
before verification began. The final complete proof is
`lean/tmp/cor1322/Complete.lean`; its mathematical proof is
`lean/tmp/cor1322/proof.md`.

All three exact source files passed Lean 4.33.0:

- `PetiteUnitarityTransfer.lean`;
- `ChosenConstituentUnitarity.lean`;
- `PrincipalSeriesPetiteInclusions.lean`.

The complete assembled proof also passed. All nine transitive-axiom
reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
No report contains `sorryAx` or a custom axiom. The exact successful
checks and source hashes are in `lean/tmp/cor1322/verification.json`.
The two imported detection sources match their earlier verification
records. The new checks use a separate directory and preserve other work.

All new source lines have at most 100 characters. The design review found
50 pre-existing findings and none in the three new sources. The default
project root includes all three sources through `RealCoveringGroups.lean`.
No complete project build, commit, or remote publication is asserted.

The conditional deduction is complete under the requested prerequisite
statements. An unrestricted complex-parameter conclusion requires
additional comparison results on that domain; no such extension is
asserted by this verification.
