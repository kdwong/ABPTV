# Highest-weight level: draft-first proof pass

## Current status

Resumed on 2026-11-08 after the user reactivated the goal. The saved local checkpoint
is `../tmp/highest-weight-level-checkpoint-20261108-074850/` relative to the
repository. That checkpoint retains the preceding paused state. The two
recorded failures have been repaired and both affected modules have passed
their checks in the existing separate verification directories. Both axiom
reports contain only the three standard axioms. Both exceptional coroot converses
have also passed their module and axiom checks. Verification has advanced to the
complete simple-ideal comparison and final reductive assembly. Both directions of the original long-coroot
comparison have passed their module and axiom checks. The original Cartan root transport,
ideal fundamental-Cartan conjugacy and split-Cartan conjugacy have passed
their module and axiom checks. The connected
adjoint action, fundamental-Cartan,
ambient compact and reductive compact-normalizer assertions have passed their
module and axiom checks. The original covered identity-component projection
and restricted rotations have also passed their module and axiom checks in
`original-cover/` within the same verification directory.
The original theorem remains staged and unproved.

Reporting convention requested by the user on 2026-11-08: each progress report
must state the verified count, unverified count and number newly verified since
the preceding report. Retain the same fixed set of 193 declarations below.
For these counts, verified means that Lean acceptance matches the current source
and its recursive dependency digests. Report axiom checks separately. Use
`../tmp/highest-weight-final-verification-20261107/report_proof_counts.py --record-report`
relative to the repository when issuing a new count; its previous-report record
is `proof-count-last-report.json`. At 16:51:02 UTC on 2026-11-08 the count was 185 verified,
8 unverified and 0 newly verified since the preceding count of 185. The complete
original inclusion comparison and its complexified adjoint helper have passed
their current module check. The report `axioms_original_component_inclusion.log`
contains only the three standard axioms. The simple-ideal comparison has also
passed revalidation with the original independent universe parameters, and its
refreshed axiom report contains the same three standard axioms. No acceptance
required rechecking at this latest observation.
These counts concern the original remaining set, not the entire established
library and not a completion percentage for the original theorem.

The verification count taken on 2026-11-08 is retained in
`../tmp/highest-weight-final-verification-20261107/pending-verification-count-20261108.json`
relative to the repository. At that observation, 55 required source files,
containing 160 theorem or lemma declarations, lacked a successful record
matching their current contents. Eleven further previously checked files,
containing 33 such declarations, had required source dependencies awaiting
verification. Thus 66 files containing 193 theorem or lemma declarations
required verification or dependency revalidation. Two files had known errors:
`ConnectedAdjointIdeals.lean` and `ReductiveCompactNormalizer.lean`.
These are declaration and file counts, not a mathematical completion percentage;
the final axiom and statement-scope reviews remain separate obligations.

The complete first draft now includes `OriginalCompactTypeHighestWeight.lean`.
It constructs the original normalized family for the original algebraic group
and central double cover, derives the original compact component hypotheses,
retains the actual periods and projected generators, and uses the prescribed
maximal torus and positive compact base for every irreducible identity-component
constituent. Both the highest-weight criterion and half-integrality are stated;
the universal constituent quantifier gives constituent independence.

Established: the earlier auxiliary results, the finite irreducible classification,
the required coordinate geometries, complexification of the original reductive
Lie algebra, the root system on its actual root span, and the dependency results
listed below.
The original identity-component projection, differentiated finite representations,
prescribed highest-weight comparison, split-complex Cartan-type comparison and
short-root rank-two geometry have now passed their selected checks. The axiom
report `reductive-roots/axioms_short_roots_and_test_set.log` contains 27 assertions,
each using only `propext`, `Classical.choice` and `Quot.sound`.
The report `axioms_original_long_coroot_and_transport.log` likewise checks both
original long-coroot comparisons and the two coroot-set transport assertions
with exactly these standard axioms. The classified self-centralizing long-root
family has also passed its module and axiom checks.
The literal reductive componentwise coroot union and the original compact
constituent-level comparison have passed their module checks. The report
`axioms_component_union_and_remaining_root_geometry.log` checks twelve public
assertions, including both of these results, using only the three standard
axioms. The report `reductive-roots/axioms_compact_short_and_cover_conjugacy.log`
checks twenty public assertions concerning compact short-root planes, their
coroots and the covering/Weyl conjugacies, again using only those axioms.
The original ideal compact rotations, compact imaginary-root reflections and
noncompact root-sum assertion have also passed their module checks. Verification
accepted the complete original simple-ideal argument with its original
independent universes and refreshed standard-axiom report. The derived-ideal
inclusion comparison has passed its module and axiom checks. Verification is
now checking the comparison over all original atomic derived ideals. The G2
case derives irreducibility of the complex root system directly from the
prescribed G2 Cartan matrix: a nonzero reflection-invariant subspace contains
one simple root, the nonzero Cartan pairings force both simple roots into the
subspace, and those roots span the root space. This adds no irreducibility
hypothesis to the theorem. The intended section hypotheses are retained
explicitly where Lean had omitted proof-only variables. No new hypothesis has
been added to the original highest-weight theorem.
The final draft explicitly retains its original declared maximal-torus,
splitting, algebraic involution, compact real-form and Lie-covering assumptions;
these are proof-only section variables that must occur in the resulting Lean
declaration. They are the original assumptions, rather than new intermediate
comparison hypotheses.
The original Cartan-type transport has passed its module check; its report
`reductive-core/axioms_original_ideal_cartan_type.log` contains only the three
standard axioms. Both preservation of canonical root lengths and preservation
of Cartan type are conclusions at the prescribed original ideal Cartan.
All three original ideal Weyl-transport assertions and all three original ideal
compact-reflection assertions have passed their module checks. The reports
`reductive-roots/axioms_original_weyl_and_compact_rotations.log` (eleven public
assertions) and `reductive-roots/axioms_original_compact_reflection.log` (two
public assertions) contain only the three standard axioms. The compact-reflection
check reported redundant section assumptions; those assumptions were retained
to preserve the declaration. The exceptional-generator check similarly reported
overlapping irreducibility assumptions in its G2 case; the original statement
is retained.
The original short-generator and compact short-coroot comparisons, original
exceptional generators, and original odd-B short-coroot comparison have passed
their module and standard-axiom checks. The odd-B coroot report is
`reductive-roots/axioms_original_odd_short_coroot.log`. The full final dependency
check has resumed at `OriginalIdealExceptionalCoroot.lean`. The odd-B
converse uses the strongly orthogonal family directly; the forward exceptional
generator module is now imported at the level-comparison result that uses it.
This keeps the required assertions independent during verification and does not
change their mathematical statements. The required final dependency graph
still has 676 source files and no missing imports.
The original forward strictly-short generator comparison has passed its module
check. Its report `reductive-roots/axioms_original_short_generator.log` contains
only the three standard axioms. The converse compact strictly-short coroot
comparison has now passed its module check and
`reductive-core/axioms_original_short_coroot.log`. All three original exceptional
generator assertions have also passed their module check and
`original-cover/axioms_original_exceptional_generators.log`. Each axiom report
contains only `propext`, `Classical.choice`, and `Quot.sound`.
Drafted but not yet fully accepted: the original two-sided
reductive comparison, its application to the literal test-set geometry, connected
highest-weight consequence and final original-cover constituent assembly.
Still absent: acceptance of all required dependencies, remaining repairs, the
final declaration and axiom check, the literal-scope review, and admission.
The original theorem remains staged and unproved. No percentage is assigned.

The final draft now quantifies over every normalized family for the original
split Cartan. Its added proof transfers the level by ambient reductive generator
sign uniqueness and injectivity of the unchanged covering differential, followed
by the existing spectral sign-invariance theorem. This change remains unverified
with the final declaration and must be included in its final scope review.

The draft-first phase has ended. Verification may now begin for the dependencies
actually required by the final declaration, in dependency order, giving early
attention to the classification and coordinate identifications. Repair the
present argument without weakening statements or adding unrelated results.

Shared-file coordination: the earlier separation is complete.
`exp_conj_mem_of_lie_invariant_submodule` is retained in
`ConnectedAdjointIdeals.lean`, and the established cubic result remains in
`ExponentialAdjointCubic.lean`. The linear proof is paused and has no active
check of these files. The outstanding invariant-subspace and connected-adjoint
assertions are now being repaired within the highest-weight proof, as assigned
after separation. Preserve the established cubic source and the other task's
output directory. Other historical drafting notes below are superseded by this
current status when they describe a now-written assertion as absent.

## Dependency verification on 2026-11-07 and 2026-11-08

The final declaration has no missing imports in its selected dependency graph.
The isolated check is in
`../tmp/highest-weight-final-verification-20261107/` relative to the repository.
The accepted declarations so far include the generic exceptional Cartan
matrices, transport of a root-system base and its Cartan matrix, the Dynkin-type
definitions, and uniqueness of a valid Dynkin type. The regular-forest degree
bound, determinant identities, elementary bilinear-form identities, orthogonal
complements, symplectic bases, scalar-extension ideals, diagonal quadratic forms,
subgroup transport, tensor-product scalar extension, bilinear scalar extension,
and bilinear-isometry assertions have also passed their module checks.

The finite-type condition for the Cartan matrix of every finite crystallographic
root system has passed verification. The diagram is a forest of degree at most
three. The classical and exceptional Cartan matrices, the double-edge
classification, and the simply-laced diagram cases have passed their module
checks. Preservation of Cartan pairings and root strings under the required
root-pairing homomorphisms has also passed. The full classification assertion
and its invariance under change of base and root-pairing equivalence have now
passed verification. Their axiom report, `axioms_classification.log`, contains
only `propext`, `Classical.choice`, and `Quot.sound` for each of the four checked
assertions. The coordinate-form identities are also accepted. Entrywise scalar
extension, the recognition of a field root system from the cardinality of the
transported base, and the integral root data of types B, C and F4 have passed
their module checks. The real coordinate root-set identifications for B and C
have also passed. The F4 coordinate identification and the final classification
of all required coordinate geometries have now passed verification. The report
`axioms_coordinates.log` checks the equivalence with coordinate scalar extension,
the B, C and F4 coordinate identifications, and
`Langlands.RootData.classified_component_root_geometry`. Each of these five
assertions depends only on `propext`, `Classical.choice` and `Quot.sound`.

The selected dependencies of `ComplexifiedReductiveLieAlgebra.lean` have also
passed their focused check. This includes the generalization of
`complexificationLieEquiv` between distinct real Lie algebras. The actual
scalar extension of the derived-ideal inclusion is constructed as a complex
Lie algebra homomorphism, rather than retaining only real linearity.
`reductive-core/axioms_reductive_complexification.log` records only `propext`,
`Classical.choice` and `Quot.sound` for both
`hasCentralRadical_complexification` and its fixed-image consequence.

`ReductiveCartanRootSystem.lean` has now passed verification over its original
characteristic-zero field. This proves the restriction bijection on actual
roots, the identification of their span with the dual of the derived Cartan,
and the reduced crystallographic root pairing on that span with its actual
coroots. The three assertions in `reductive-roots/axioms_reductive_roots.log`
depend only on `propext`, `Classical.choice` and `Quot.sound`. The compact
inverse-image application and construction for every prescribed positive base
have also passed verification in `CompactRootSystemAndBase.lean`.
`reductive-roots/axioms_compact_root_system.log` records the same three standard
axioms for that assertion and the embedded Cartan-element construction. The
original root functionals, their actual span and the original compact Cartan
are retained in these assertions.

`PrescribedCompactPositiveBase.lean` has passed verification. Exact integer-height
evaluations identify the original positive root set and its positive root
subalgebra. Under the stated ordinary-root-space and negation hypotheses, the
subtraction assertion is proved for the given usual highest-weight vector.
All three assertions in `reductive-roots/axioms_prescribed_positive_base.log`
depend only on `propext`, `Classical.choice` and `Quot.sound`.
`ActualCompactCartanNormalizer.lean` and the prescribed highest-weight bounds
have also passed verification. `reductive-roots/axioms_prescribed_bounds.log`
records only the same three standard axioms for reality of root values on
imaginary Cartan vectors and for
`weight_norm_le_iff_prescribed_highestWeight_le`.

`PrescribedHighestWeightLevelComparison.lean`,
`CompactDifferentialDerivedIdeal.lean`, `ReductiveCompactRootGeometry.lean`
and `ReductivePrescribedHighestWeightLevel.lean` have now passed their module
checks. In the reductive application the differential is its canonical
restriction in codomain to the actual derived ideal. Consequently the original
Cartan inverse image is retained definitionally. The prescribed highest-weight
criterion and half-integrality still have the explicit two-sided adjoint
comparison hypotheses. `reductive-roots/axioms_prescribed_level.log` checks
the original compact Cartan assertion, its root system and actual group
reflection representatives, and both prescribed highest-weight level
comparisons. Each of these five assertions depends only on `propext`,
`Classical.choice` and `Quot.sound`. These conditional results do not establish
the two-sided adjoint comparisons or the original-cover theorem.

`MaximalTorusLieCentralizer.lean` and `PrescribedTorusCompactRoots.lean`
have passed verification. The original prescribed maximal torus gives the
fundamental-Cartan centralizer condition, the original compact inverse-image
Cartan and its actual root system with an element for each prescribed positive
base. All four assertions in `reductive-roots/axioms_prescribed_torus.log`
depend only on `propext`, `Classical.choice` and `Quot.sound`.

`CartanInvolutionIdeals.lean`, `CartanIdealDecomposition.lean`,
`IdealCartanRoots.lean` and `RootSimpleIdeal.lean` have passed verification.
They retain the actual original ideals, restrict the original Cartan
involution to those ideals, decompose the prescribed Cartan and its fixed
part in complementary ideals, preserve root spaces and canonical coroots
under inclusion, and identify the unique original simple ideal supporting
each root. All ten assertions in
`reductive-roots/axioms_original_ideal_roots.log` depend only on `propext`,
`Classical.choice` and `Quot.sound`. These results do not establish the
original componentwise generator comparison.

At the preceding pause, the main selected dependency check stopped with an
error in `OriginalDerivedIdealInclusions.lean`, at position 455 in the
676-source plan. The source lacks imports for `complexificationLieEquiv`
and `center_sup_derived_toSubmodule`, uses the unavailable `mem_center_iff`,
and needs an explicit ambient-value equality in its injectivity proof.
The first repairs should preserve the original derived inclusion and its
actual ambient image.

The focused check stopped with an error in
`OriginalComponentRootFamily.lean`. Its statement needs qualification of
`Langlands.RootData.isTriangularizable_comap_ideal` and explicit inclusion
of the ideal-valued normalized generator. Its intended section hypotheses
`he` and `hτ` must be retained. The proof has not yet passed verification;
further errors may appear after these initial corrections. No proof repair
was made during the requested pause. The subsequent compact-normalizer
check has not yet been reached in that focused check.

On resumption, `OriginalDerivedIdealInclusions.lean` passed its module check.
The proof uses the existing ambient reductive decomposition and complexification,
the maximal trivial submodule characterization of the center, and explicit
equalities in the original ambient algebra. The actual image ideal, its original
inclusion equivalence and the complexified inclusion formula are retained.
Its report, `axioms_original_derived_inclusion.log`, records only `propext`,
`Classical.choice` and `Quot.sound` for
`exists_ambient_ideal_of_derived_ideal`.

`OriginalComponentRootFamily.lean` has also passed its module check. The theorem
retains the intended normalization hypotheses, restricts only the codomain of
the original homomorphisms, preserves the original generators under inclusion,
and identifies exactly the ambient roots supported in the ideal. Its report,
`reductive-roots/axioms_original_component_family.log`, records only `propext`,
`Classical.choice` and `Quot.sound` for
`exists_original_component_root_family`.
The main dependency check reached `ConnectedAdjointIdeals.lean` and reported
missing operator-topology instances, an exponential identification, and
coercions in the action on subspaces. The explicit exponential import,
pointwise subspace action, ambient adjoint multiplication identity and inverse
action have removed the corresponding errors. The operator exponential proof
now applies the existing topological-ring instance at its explicit operator
type and proves preservation by each power of the scaled commutator directly.
`ConnectedAdjointIdeals.lean` has now passed its module check. All four
assertions in `axioms_connected_adjoint_ideals.log` depend only on `propext`,
`Classical.choice` and `Quot.sound`: preservation of the subspace by exponential
conjugation, preservation of an original ideal by an original exponential,
preservation by the original connected adjoint action, and its actual ideal
automorphism.

`CompactIdealCartanConjugacy.lean` and `OriginalIdealSplitConjugacy.lean` have
also passed their module checks. The original compact group conjugates the
prescribed fundamental Cartans inside the original ideal and sends an anti-fixed
vector into the prescribed split Cartan. Their axiom report,
`axioms_original_ideal_cartan_conjugacy.log`, is being checked. The main selected
run reached `LieEquivCartanRoots.lean` and is awaiting its focused correction
before continuing, to avoid duplicating that check in both output directories.

`FundamentalCartanNormalizer.lean`, `CompactNormalizerAmbient.lean` and
`ReductiveCompactNormalizer.lean` have passed their module checks. The existing
real-subalgebra invariance assertion has been made available to both applications
under its original name; its statement and proof are unchanged. The report
`reductive-roots/axioms_original_normalizers.log` records only `propext`,
`Classical.choice` and `Quot.sound` for all eight checked assertions: fundamental
Cartan recovery, root equivalences preserving involution signs, invariance of
the tested coroot sets, real invariance from complexified invariance, the original
ambient normalizer, and the two reductive normalizer assertions.

`CartanRootPairingTransport.lean` has passed its module check. The Cartan-valued
and ambient brackets and the actual coroot map have been identified explicitly.
The general source-target Lie-isomorphism transport in `LieEquivCartanRoots.lean`
is now undergoing its focused check. Its remaining reported error concerned
pointwise negation of the transported root functional; the explicit function
equality is being checked. No assertion in that file is yet recorded as an
accepted complete module.

The independent selected check of `OriginalCoverIdentityRootData.lean` has
passed in `original-cover/`, including the actual open-subgroup differential
equivalence. The original projection is smooth with finite kernel and full
fixed differential range, and the same restricted rotation retains its original
normalization and every period. The report
`original-cover/axioms_original_cover_identity.log` records only `propext`,
`Classical.choice` and `Quot.sound` for both assertions.
The earlier required Harish-Chandra subquotient, compact-realization and
open-subgroup induction dependencies also passed their module checks in that
selected graph. The main dependency runner now reuses this separate library.

A selected check of `FiniteRepresentationLieDifferential.lean`,
`DifferentiatedFiniteRepresentation.lean` and their prescribed highest-weight
dependents is running in `original-cover/`. This addresses the current-source
differential verification and the previously recorded dependent rechecks.
Both differential modules have now passed. The rechecks of finite representation
irreducibility, compact highest weights, prescribed positivity, Cartan weight
conjugacy and compact-normalizer bounds have also passed. The remaining
prescribed highest-weight dependencies are still being checked.

The comparison against the earlier 193-declaration set is retained in
`../tmp/highest-weight-final-verification-20261107/verification-of-prior-cohort-20261108.json`
relative to the repository. At 12:55:22 UTC on 2026-11-08, 21 declarations in nine
files had current successful records matching their recursive dependency
digests; 172 remained in that set. These were additional acceptances from the
earlier pending set, rather than a replacement count of all established work.
Individual axiom checks remained separate; eight of those 21 had completed
axiom reports at that observation.

For the final statement review, the existing
`isSmoothFiniteRepresentation_of_injective_intertwiner` in
`SmoothLocallyFiniteSubrepresentations.lean`, together with smooth restriction,
provides smoothness of each given finite-dimensional constituent from its
injective intertwining map into the original representation restricted to
the identity component. The explicit smoothness premise in the final draft
is therefore supplied by these existing assertions.

The original highest-weight declaration itself has not passed verification.
Its remaining dependencies, final axiom report, literal-scope review and
admission remain outstanding. The existing verification libraries are retained
for resumption; the saved source and evidence archive does not assert a new
whole-project build or completion of the theorem.

The regular-forest bound is proved by an endpoint of a longest path, since the
later edge-count assertion used upstream is absent in the project's Mathlib.
The original highest-weight statement is retained. The full finite-type existence
classification and the required coordinate identifications have passed verification.
The original reductive comparisons and highest-weight application remain unverified.
The report `axioms_core.log` checks `CartanMatrix.E_eight_eq`,
`RootPairing.Base.map_equiv_cartanMatrix`,
`TauCeti.DynkinType.eq_of_valid_of_cartanMatrix_eq`, and
`TauCeti.HasCartanType.eq_of_valid`. Each depends only on `propext`,
`Classical.choice`, and `Quot.sound`. No acceptance of the final theorem,
full axiom report or admission is asserted.

The source-only admission scan records nine pre-existing admissions in the
imported `Tori.CharacterGroup` and `Tori.Torus` files. Importing a file does not
establish that the final assertion uses those admitted declarations. The final
axiom report must still establish that the original highest-weight theorem has
no such dependency; the source scan is not a substitute for that report.

The user requested that all remaining Lean statements and proofs be written
before verification resumed. That drafting phase is complete. Verification is
now proceeding in dependency order as described above. The following sources
remain drafts except where acceptance is explicitly recorded above; they are
not admitted results and the full theorem remains staged.

## Further original-group drafts

The following additional sources have full draft proof bodies. None has
been compiled or checked in this draft-first pass.

- `CompactIdealCartanConjugacy.lean`: the original connected compact group
  conjugates fundamental Cartans inside an original invariant ideal.
- `OriginalIdealCompactRotations.lean` and `OriginalIdealWeylTransport.lean`:
  the original group realizes the intrinsic ideal rotations, split reflections,
  Weyl elements and equal-length normalized-generator comparisons.
- `CartanRootPairingTransport.lean`, `CartanTypeIntegralPairingTransport.lean`,
  `SplitComplexCartanType.lean`, and `OriginalIdealCartanType.lean`: the actual
  original Cartan maps preserve root pairings, integral Cartan type and canonical
  lengths, including the real-to-complex comparison.
- `OriginalIdealSplitConjugacy.lean`: the original compact group sends an
  anti-fixed vector of an original ideal into its prescribed split Cartan.
- `OriginalIdealLongCorootComparison.lean`, `OriginalIdealShortGenerator.lean`,
  and `OriginalIdealShortCoroot.lean`: both long and both strictly short
  comparisons use original compact elements and actual ideal restrictions.
- `ClassifiedLongRootFamilies.lean`: the all-long family is constructed from
  the original even-B, C or F4 type, without coordinate or form assumptions.
- `ExceptionalIdealRootGeometry.lean`, `OriginalIdealExceptionalGenerator.lean`,
  `OriginalIdealCompactRootReflection.lean`, `OriginalIdealOddShortCoroot.lean`,
  and `OriginalIdealExceptionalCoroot.lean`: the odd-B and G2 arguments now
  have original-group ideal drafts in both directions.
- `OriginalIdealLevelCorootComparison.lean`: the full classification combines
  these arguments for the literal component test set. Coordinates, families,
  exceptional predicates and comparisons are conclusions in this declaration.
- `ReductiveLevelCorootSet.lean`: the literal union over original atomic ideals
  of the original derived algebra, with draft finiteness, base independence
  and closure under negation.
- `RootSimpleIdeal.lean`, `OriginalComponentRootFamily.lean`, and
  `OriginalDerivedIdealInclusions.lean`: the unique original simple ideal
  supporting a root, restriction of the unchanged normalized family, and the
  actual ideal image in the original ambient reductive algebra.
- `LieEquivCartanRoots.lean` and the additional theorem in
  `HighestWeightTestedRootTransport.lean`: original root-pairing and literal
  coroot-set transport across an actual inclusion equivalence between an
  original derived ideal and its original ambient image.

These additions do not establish the original theorem. Subsequent drafts
below now include the original reductive comparison and connected-normalizer
invariance. The original-cover constituent construction and final original
theorem declaration have since been drafted; see Current status above.
Earlier percentage estimates are withdrawn: no audited overall percentage
has been established. Status is determined by accepted proof obligations,
not source length or the existence of a draft proof body.

## Latest reductive assembly drafts

- `OriginalComponentInclusionComparison.lean` transports the complete ideal
  comparison through the original derived inclusion and its actual ambient
  image, retaining the original normalized homomorphisms.
- `OriginalDerivedComponentComparison.lean` restricts the unchanged original
  normalized family to each supporting atomic ideal, derives its Cartan
  conditions and uses the component inclusion comparison.
- `OriginalReductiveLevelComparison.lean` drafts both directions for the full
  literal reductive coroot union and every original normalized split generator.
  No coordinate, root-support, family or comparison hypothesis remains in it.
- `ReductiveLevelCorootSet.lean` additionally gives membership and extraction
  through original component inclusions, and membership in the original
  prescribed complex Cartan.
- `OriginalReductiveTestSetGeometry.lean` derives imaginary fixed real Cartan
  representatives from the original reductive comparison.
- `OriginalConnectedTestSetInvariance.lean` restricts each original connected
  compact adjoint action to each original simple ideal and proves preservation
  of the literal global union for an original fundamental-Cartan normalizer.
- `ReductiveCompactNormalizer.lean` derives normalization of the full original
  reductive Cartan from normalization of its actual compact inverse image,
  with the original split center retained in the centralizer argument.
- `ReductivePrescribedHighestWeightLevel.lean` restricts only the codomain of
  the compact differential to the derived ideal and returns the existing
  prescribed highest-weight criterion to the same original compact Cartan.
- `OriginalReductiveHighestWeight.lean` drafts the connected compact
  highest-weight application for the literal original reductive set. Its
  finiteness, negation symmetry, imaginary directions, normalizer invariance
  and two adjoint comparisons are derived internally. Its remaining
  one-parameter subgroup hypotheses are smoothness, the group law, the
  original four-pi periods and the original normalized projected differential.
- `OriginalCoverIdentityRootData.lean` drafts smoothness, finite kernel and
  the full fixed differential range for the actual projection from the original
  covered compact identity component. It also returns the original normalization,
  group law and every original period for the same restricted rotation curves.

The existing `complexificationLieEquiv`, its tensor formula and the existing
real-Cartan image comparison have been generalized to Lie isomorphisms with
possibly different source and target algebras. Their names and scalar-extension
definitions are unchanged. These generalized declarations have not been
checked in this pass, so earlier checks do not verify their new signatures.
`LieEquivCartanRoots.lean` also drafts preservation of Cartans and splitting.

Next: construct all hypotheses of the connected compact highest-weight
application from the original algebraic group and its original central double
cover, use the prescribed maximal torus to derive the fundamental-Cartan
centralizer condition, and apply the existing normalized constituent-level
theorem to every irreducible identity-component constituent. Draft the final
original theorem with the original normalized family, prescribed positive
compact roots, literal component test set, half-integrality and constituent
independence. No compiler, LSP, axiom, admission, lint or preview check had been
run at that drafting point. The final theorem is now drafted but unproved;
see Current status above for the verification phase.

The existing `exists_original_compactCartan_mem_connectedComponent` in
`OriginalCompactCartanComponents.lean` supplies the original compact Cartan
component representatives and the kernel of the compact component quotient.
`cartanFixedSubgroup_connectedComponent_of_compact_realForm` supplies the
original compact-versus-ambient identity-component equality. Thus those are
available original-group conclusions to apply, rather than new final
assumptions. The base compact group's normalized rotations can be constructed
from the same original homomorphisms using its full fixed differential range;
their normalized identities are unchanged. The original full family factory
is `exists_original_pseudospherical_root_data`.

- `ComplexifiedReductiveLieAlgebra.lean`: actual complex derived inclusion,
  Killing nondegeneracy, and central radical of the compact complexification.
- `ReductiveCartanRootSystem.lean`: characteristic-zero original-root restriction,
  original root-span identification, and the actual derived root system.
- `EmbeddedBaseCartanElement.lean`: prescribed root-base heights through the
  original root-span inclusion in the full Cartan dual.
- `CompactRootSystemAndBase.lean`: construction of the original compact root
  system and compatible element for every prescribed usual positive base.
- `ActualCompactCartanNormalizer.lean`: the literal normalizer subgroup of
  the original complex adjoint action.
- `PrescribedCompactPositiveBase.lean`: identification of prescribed positive
  root sets and sums, regularity, and subtraction for the given highest vector.
- `PrescribedCompactHighestWeightBounds.lean`: actual reflection construction
  and the norm criterion for the prescribed highest weight on a finite
  invariant imaginary set, with real weight evaluations.
- `CompactDifferentialDerivedIdeal.lean`: the original compact differential
  restricted to the actual derived ideal, retaining its Cartan inverse image,
  fixed image, centralizer condition, uniqueness, and complexified formula.
- `ReductiveCompactRootGeometry.lean`: return of the compact Cartan, original
  root system, compatible base element, and actual reflection representatives
  from the derived ideal to the unchanged original compact group.
- `PrescribedTorusCompactRoots.lean`: the original prescribed maximal torus
  supplies the self-centralizing condition and compact Cartan root system
  for a reductive ambient algebra with split center.
- `CartanInvolutionIdeals.lean`: positivity preserves every original simple
  ideal and hence every ideal; the actual restricted Cartan involution is
  retained with the intrinsic ideal Killing form.
- `CartanIdealDecomposition.lean`: complementary-ideal Lie projections,
  the given Cartan's decomposition over a characteristic-zero field, and
  the real fixed-part and self-centralizing component application.
- `CanonicalCoordinateRootForm.lean`: the original B, C, and F4 coordinate
  root sets force the required canonical-form orthogonality and common
  positive coordinate lengths, without separate form assumptions.
- `IrreducibleRootClassification.lean`: direct use of Tau Ceti's existing
  classification on the original root pairing, its base independence,
  and invariance under root-pairing equivalence.
- `HighestWeightTestedRoots.lean`: literal componentwise imaginary-root
  predicates and test sets, including the odd-B and G2 exceptions and strict
  shortness; drafts for finiteness, ambient-base independence, and actual
  Cartan-normalizer invariance of the original tested coroot set.
- `CoordinateRootDatumBaseChange.lean`: field realizations of the original
  integral root data, spanning from transported-base cardinality, reducedness
  from the bound on Cartan integers, and same-type root-pairing equivalence.
- `ClassicalRootDatumCoordinates.lean`: the actual B and C classical weights
  form real coordinate bases by their existing biorthogonal coweights;
  the original integral root enumerations give the literal standard root sets.
- `F4RootDatumCoordinates.lean`: an explicit four-dimensional linear
  equivalence and exact rational comparison of the original forty-eight roots
  with the signed-coordinate and half-sum description.
- `ClassifiedRootLengths.lean`: equality of all root lengths in the simply
  laced case, through connectedness of the original base diagram and the
  existing simple-root orbit theorem; the actual G2 and not-G2 predicates
  follow from the classified Cartan type.
- `StandardTypeCoordinates.lean`: transport of these bases to the original
  root system from equality of Cartan types, derivation of its own canonical
  form identities, even/odd B reindexing, and the complete disjunction of
  classified coordinate cases. Coordinate equivalences and forms are
  conclusions, not additional hypotheses.
- `IdealCartanRoots.lean`: actual Cartan projection for complementary ideals,
  injective extension of ideal roots to ambient roots, equality of original
  root spaces under inclusion, and identification of original canonical
  coroots using an actual sl2 triple.
- `HighestWeightTestedRootNegation.lean`: opposite root spaces have the same
  involution sign by their nonzero Killing pairing; the literal component
  test roots and original tested coroots are stable under negation.
- `PrescribedHighestWeightLevelComparison.lean`: the actual two-sided
  comparisons and four-pi periods imply the prescribed highest-weight
  criterion and half-integrality. The real-weight-value hypothesis is
  discharged by half-integrality. This is explicitly an auxiliary assertion
  with comparison hypotheses, not a replacement for the full original theorem.
- `CompactDifferentialDerivedIdeal.lean` now also drafts negativity of the
  original ambient Killing form on the original fixed algebra, and the
  whole reductive Cartan centralizer characterization with the center retained.
- `ReductiveFundamentalCartanConjugacy.lean`: the original compact identity
  component conjugates the prescribed full reductive fundamental Cartans,
  using the existing compact adjoint variational theorem on the original group.
- `ExponentialAdjointCubic.lean` has one new unverified theorem: a closed
  commutator-stable subspace is preserved by the original exponential
  conjugation. The existing verified declarations in that file are unchanged.
- `ConnectedAdjointIdeals.lean`: the actual adjoint action of an exponential
  preserves every original Lie ideal, and the image of a connected Lie group
  under any original smooth homomorphism preserves those same ideals.
  No group for an individual simple ideal is introduced.

## Reused classification sources

The missing finite irreducible root-system classification is available in
the existing Tau Ceti library. Its exact declarations and coordinate models
were read from the primary source, pinned at
`2b5dd6bd4220e96206255421178d4f5b51d963a0`. The 85 selected transitive
Tau Ceti sources for the classification, B/C/F4 root data, and entrywise
scalar extension were added to the existing external package without
overwriting an existing source. They remain unverified draft dependencies.
The upstream version is Lean 4.36.0-rc2; this project remains on 4.33.0.

The exact source selection is in
`lean/vendor/lie-integration/TauCeti-root-classification-SOURCES.json`.
The original source snapshot and repository tree are retained under
`tmp/tauceti-root-classification-2b5dd6bd/`.
The selected upstream proof is
`TauCeti/LinearAlgebra/RootSystem/FiniteType/Classification.lean`, principally
`TauCeti.existsUnique_dynkinType` and the base/type isomorphism results.
`TauCeti/LinearAlgebra/RootSystem/Isomorphism.lean` supplies
`TauCeti.nonempty_equiv_of_hasCartanType`.
The B and C models supply actual fundamental-weight coordinate vectors
`TypeB.weight`, `TypeC.weight`, their biorthogonal coweights, and explicit
root enumerations. The F4 source gives its forty-eight original roots in
fundamental-weight coordinates. `TauCeti.rootPairingBaseChange` and
`TauCeti.rootPairingBaseChangeBase` retain their indices, Cartan matrix,
and coordinate formulas over the real field.

The remaining coordinate comparison should use those existing root data
and their root-pairing equivalences, rather than reprove classification.
For the F4 change from fundamental weights to the usual four coordinate
vectors, the coordinate vectors in the weight basis are
`(0,0,0,1)`, `(1,0,0,-1)`, `(-1,1,0,-1)`, and `(0,-1,2,-1)`.
Their inverse coordinates for a weight vector `(a,b,c,d)` are
`(a+2*b+3*c/2+d, a+b+c/2, b+c/2, c/2)`.
These formulas are drafting notes, not checked assertions.

For the real scalar extension of the integral coordinate datum, its
transported base has independent simple roots and coroots. Its support has
the same cardinality as the coordinate dimension. The existing
`LinearIndependent.span_eq_top_of_card_eq_finrank'` therefore gives both
spanning assertions needed for `RootPairing.IsRootSystem`; integral roots
need not span the entire integral weight lattice. The source
`TauCeti/LinearAlgebra/RootSystem/SimplyConnectedRootDatum/NonSimplyLaced.lean`
also supplies a short reducedness proof from the bound of two on the
absolute Cartan integers. Its useful argument is independent of that
file's large assembly import: dependence forces the Cartan product to be
four; the bound forces the two entries to be `(2,2)` or `(-2,-2)`, giving
equal or opposite roots. The B, C, and F4 datum modules already expose
their required absolute-pairing bounds. Reusing that argument locally
avoids importing the unrelated A, D, and E coordinate data.

The earlier maximal-connected-abelian, torus-centralizer, base-element, and
negative-invariant-form sources had already passed their individual checks
before this instruction. Their admission is deferred with the new batch.

Still to draft: the full reductive generator--coroot comparison for the
original group, applying the now-drafted original ideal root-space and
coroot identifications, classified coordinate recognition, and original-group
conjugacy assertions; the literal finite union over original components,
its imaginary-direction properties and transport across components;
the final application of the existing
identity-component constituent comparison; and the final original
highest-weight level theorem, including half-integrality and constituent
independence. The drafts above are intermediate assertions. They do not
establish these remaining assertions, and the original theorem scope must
not be replaced by any conditional comparison theorem. No compiler, LSP,
axiom, admission, lint, or preview check has been run for any source created
in this draft-first pass.

The next geometric argument must retain the original group. The existing
`exists_compactIdentity_lieAdjoint_mem_of_splitCartan` does not assume
semisimplicity: its faithful transpose-compatible realization already
provides the compact variational argument for the original reductive group.
The existing `exists_lieAdjoint_maps_selfCentralizing_subalgebras` requires
positivity only on its invariant Lie subalgebra, so it can be applied to
the intersection of an original ideal with the fixed algebra. The new
connected-adjoint ideal preservation supplies that invariance. Root triples
and coroots may be formed intrinsically in the original ideal and included
in the unchanged ambient algebra using `IdealCartanRoots.lean`; the
conjugating elements must still come from the original compact group and
its original cover. Constructing independent Lie groups or covers for the
simple ideals would add an unnecessary comparison problem.
