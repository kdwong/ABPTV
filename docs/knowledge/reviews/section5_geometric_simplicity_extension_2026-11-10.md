# Section 5: geometric simplicity and compact extension, 10 November 2026

## Verified scope

`OriginalRealLieSimplicity.lean` proves simplicity of the actual real-point
Lie algebra from smoothness, geometric connectedness, geometric almost-simplicity,
and the original algebraic involution with compact twisted real form. Central
radical and Lie semisimplicity are derived, not assumed. No torus, Borel or cover
is required for this result.

The new `exists_pseudospherical_extension_of_geometricallyAlmostSimple` in
`NormalizedFamilyOnSplitCartan.lean` applies that result to the existing unique
extension theorem. It retains the original split geometrically maximal torus,
compact real form, connected topological double cover, and the Borel-intersection
equality. It gives unique smooth irreducible extensions of level at most one half,
and a restriction equivalence with its formula on representatives.

The original Proposition 5.2 remains staged: the real-Lie-simplicity prerequisite
is discharged, but the prescribed geometric Borel/Cartan comparison remains.
No claim is made about completing all of Section 5.

## Lean verification

The prescribed toolchain is Lean 4.33.0 with Mathlib v4.33.0. Both final modules
passed focused compiler checks, producing separate objects in
`../tmp/geometric-extension-20261110/lib/lean`. The verification used a copied
baseline project namespace and existing dependency artifacts. Copying an artifact
is not verification of its current source. This was not a whole-project build.

The final signature checks confirm that neither new declaration assumes real Lie
simplicity, Killing nondegeneracy or central radical. The extension declaration
still includes the exact original Borel-intersection equality.

The axiom reports for the new simplicity theorem, the existing split-Cartan
extension theorem and its new geometric-almost-simple corollary contain only
`propext`, `Classical.choice` and `Quot.sound`. They contain neither `sorryAx`
nor a custom axiom.

The exact source/object records are in
`../tmp/geometric-extension-20261110/final-state.json`; the final reports are
`OriginalRealLieSimplicity-final.log`, `NormalizedFamilyOnSplitCartan-final.log`
and `final-axioms.log` in the same directory.

## Source checksums

- LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalRealLieSimplicity.lean: b3584d6f40d0246066decb4f1b654561a471ad4f2d626f2c1eda785f706366e4
- LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedFamilyOnSplitCartan.lean: 26c45c4d1a015680dcabc17665aad4056cbeed1d2e597a57c03143258e6b9b05

## Review

Existing mathematical statements and definitions were preserved. The new
simplicity proof reuses the public positive derived Cartan-form theorem. The
extension corollary reuses the existing module-local extension predicate and the
existing restriction theorem. The new simplicity module's ten canonical local instances have
explicit distinct names to avoid combined-import collisions; no alternative
point carrier, topology, Lie bracket, representation or torus is introduced.

Both source files contain no placeholder or custom-axiom declaration. The
repository design-lint baseline has 16 existing findings outside these changes.
Knowledge and reverse-reference checks are recorded separately after linking.
No commit, push or whole-project pass is inferred from these focused checks.


## Subsequent draft-first expansion

After the accepted prerequisite checkpoint, the user requested full Section 5
formalizations before further verification. The current extension module was
therefore expanded with `exists_original_pseudospherical_compact_extension`,
which keeps the original split simply connected almost-simple group and given
geometric Borel without adding the desired Borel-intersection equality as a
hypothesis. `BorelStableSplitTorus.lean` records one explicit tagged unfinished
existence proof, and `GeometricBorelCartanIntersection.lean` drafts the subsequent
comparison from a stable torus. Neither new draft has been checked.

The exact previously accepted extension source is retained as
`../tmp/geometric-extension-20261110/NormalizedFamilyOnSplitCartan.verified-source-20261110.lean`.
The old checksum above describes that accepted source version, not the expanded
current file. The expanded file's verification is invalidated until the new
cohort is ready and checked. The simplicity module is unchanged and remains
verified. The provisional S5-10 cohort currently has 1 verified source file,
9 unverified source files and 0 newly verified files since the last progress
report. It remains open while the full exceptional and distinguished statements
and their exact dependencies are drafted. Axioms from the unfinished existence
obligation must never be accepted as a completed proof.

The live reverse-reference check reported 1816 aligned links and zero
cross-mismatch. Its existing md-only/lean-only warnings remain, including
unverified draft declarations that deliberately have no admitted Lean witness.
The live whole-knowledge check is blocked by two unrelated format errors:
undeclared `\hspace` in `linear_pseudospherical_criteria.md` and invalid
`kind: construction` in the staged `actual_compact_cartan_normalizer.md`.
No knowledge error was reported in these newly linked verified Section 5 nodes.

## First original-results draft cohort and deferred verification

The first bounded cohort is `S5-19-first-original-results-20261110`, recorded in
`../tmp/geometric-extension-20261110/section5-cohort.json` relative to the
repository. The count is **1 verified / 18 unverified / 0 newly verified** at
this checkpoint. This is a current-source file inventory, not a percentage of
Section 5 proved. A file with an explicit unfinished proof, or a proof depending
on one, cannot be counted verified merely because Lean accepts its statement.

Original targets now have source declarations for Proposition 5.2, both
exceptional branches of Lemma 5.1(2), the nonexceptional Lemma 5.1(1),
complex-normalizer transitivity and canonical-cover lifting from Lemma 5.4,
and the distinguished constituent with its actual normalized infinitesimal
character and fixed-character uniqueness. The opposite Harish-Chandra map is
specified by the actual positive-left/negative-right PBW congruence, and its
character is actual enveloping evaluation at nu plus rho composed with that
map. It is not an arbitrary supplied character.

Explicit unfinished proof obligations remain:

- Construct the stable split geometrically maximal torus inside the prescribed
  Borel; the original Borel-intersection equality is not a principal premise.
- Compare the original symplectic finite Cartan and endpoints with the standard
  matrices, exclude the covering involution from the relevant endpoint subgroup,
  and establish the class count/common restriction. Concrete covering-center
  transfer and global-center inclusion proof bodies are present.
- Prove the reverse even-Clifford-normalizer comparison and original Spin
  center/endpoint comparisons. Concrete finite-dimensional Clifford topology,
  signature nondegeneracy and norm comparison proof bodies are present.
- Establish original finite generation and Harish-Chandra finite length,
  opposite PBW existence/uniqueness, and the remaining distinguished-constituent
  assembly/actual-character/subquotient arguments.
- Establish original complex-normalizer lift existence/transitivity and the
  nonexceptional central-character classification. Concrete lift uniqueness,
  kernel fixing, genuineness restriction and center-to-torus proof bodies are
  present.

Proposition 5.6(3) literally refers to principal series, whereas the preceding
fixed-character characterization concerns the irreducible constituent J.
These are not silently identified. Fixing an actual parameter nu gives a
precise partial target, but does not identify all full induced modules whose
parameters lie in its Weyl orbit at reducibility. The full (1)-(3) bijection and
separate Langlands-subquotient comparison remain unclaimed.

Deferred focused verification has begun in one coordinated private compiler
slot. The first target encountered a missing prerequisite object before proof
checking, not a failed proof. The small unchanged elementary prerequisites are
being replayed from source against the accepted compact boundary, with exact
source/object/dependency and ordinary-axiom receipts. They are tracked separately
and are not added to the 19-file cohort count. No full Lake build, Section 5
commit, push, shared catalogue update or admission of an unfinished principal
statement is claimed.

### First new verified prerequisite: compact diagonal symplectic Cartan

The current `SymplecticCompactCartan.lean` source
`fe3d2054125f7f162308e4757f3d00b3630e793847ce1c7b0b8b90ef881b0d50`
passes focused compilation and the axiom checks for its two declarations.
Only `propext`, `Classical.choice` and `Quot.sound` occur. The theorem statement
is unchanged; repairs were limited to a Multiplicative tag rewrite, the current
matrix diagonal-transpose API, and sign arithmetic. The result is the actual
matrix equivalence between the coroot-sign image and diagonal orthogonal
symplectic matrices. It does not prove the original exceptional class count.

The exact immutable receipt is
`../tmp/section5-exceptional-20261110/SymplecticCompactCartan-20261110T120934-state.json`.
The first 19-file cohort is now **2 verified / 17 unverified / 1 newly verified**.
The unchanged prerequisite replays remain outside this count.

### Connected-cover and infinitesimal-character checkpoints

The first 19-file cohort now has **4 verified / 15 unverified / 1 newly
verified since the preceding progress report**, with three new file passes in
this verification phase. This count is for exact current source versions, not
a claim that the original Section 5 classification theorems are proved.

`ConnectedAbelianCover.lean`, source
`7a6dcbc8637400ef3d7633fcb54a4f881ea378ef13e956ec957b0636d7fb7538`,
passed source compilation and the axiom checks of both public results. A
central double cover of a preconnected abelian base is abelian, without a
connectedness assumption on the total group. The inverse-image result uses
the original covering preimage. Only the standard three axioms occur.
The immutable receipt is
`../tmp/section5-exceptional-20261110/ConnectedAbelianCover-20261110T122721-state.json`.

`InfinitesimalCharacters.lean`, source
`1dd316fd1d1a68cee19f176651a68ddac469c1102965d740a8291d4d38dccc62`,
passed source compilation and an exhaustive check of all five module
declarations, including generated proof declarations. Only the standard three
axioms occur, with no `sorryAx`. The actual enveloping-center scalar-action
predicate and its injective/surjective transfer results are verified. This does
not construct the original parameter character or prove its action on the
original induced representation. The immutable acceptance bundle is
`../tmp/section5-distinguished-20261110/infinitesimal-check-20261110T124054658584Z/acceptance.json`.

After reconnection, the exact source, object, receipt, log and direct-import
hashes were rechecked before recording this fourth pass in the cohort manifest.
The earlier aggregate-manifest write had not started, so accepted proofs were
not rerun. Coordinate rotations and all original classification targets remain
unverified at this checkpoint.

Scope clarification from the original source: Definition 4.1 explicitly
supplies the compatible split Cartan A = B intersect theta(B). The earlier
verified extension corollary retaining those data matches that standing setup.
The stronger bare-group/arbitrary-geometric-Borel declaration additionally
formalizes the introductory structural assertion and still depends on the
unfinished stable split torus construction. Neither statement was weakened.
### Coordinate rotations verified after reconnection

The literal `symplecticCoordinateRotations` construction now passes focused
ordinary-kernel compilation and the exhaustive axiom check of all 13 owned
module declarations (eight public declarations and five generated proofs).
Only `propext`, `Classical.choice` and `Quot.sound` occur, with no `sorryAx`.
The final source is
`b8de4ab62a0fc3600704d3fced0b28c3f110ed6f57d9ad26c0e0f1b724bbb10a`;
the final object is
`28d09221587740bfd4492bc23ab09086320eb50318d30294489cb6f4932848f6`.
Repairs changed only local proof rewrites and continuity/subtype elaboration,
not the block-rotation formula or public statements. The source, object and
direct-import contexts match after the axiom check.

The verified results include continuity, connectedness and commutativity of
the actual range, containment of the standard coroot-sign Cartan, commutativity
of its covering preimage, and the specified projected-center comparison.
They do not prove the original geometric Cartan alignment or exceptional class
count. The immutable receipt is
`../tmp/section5-exceptional-20261110/SymplecticCoordinateRotations-accepted-receipt.json`,
SHA256 `c66dc53dc4f55dfb5baa67efcb20e9edefca13edabad37540831dae6db18283e`.

Current S5-19 count: **5 verified / 14 unverified / 1 newly verified since
reconnection**. Four file passes are new in this focused verification phase.
The next complete-body check concerns the supplied-stable-torus geometric
Borel intersection, after one unchanged prerequisite replay. The stronger
bare-group stable-torus existence proof remains unfinished.
### Source-only refinement of original global-center containment

`OriginalPseudosphericalCentralCharacters.lean`, source
`998d9ad630170529b953f39c67980dac4a0355bf40d494c1e401c59cc87e26aa`,
now contains full proof drafts for `splitTorus_exp_eq_one_of_mem_center`,
`center_le_compactCartanIntersection_of_faithful_lie`, and
`center_le_original_compactCartanIntersection`. These replace the separate
local center-containment hole in the original bijection assembly.

The original principal statement was compared with the retained source and
is text-identical. No finite-center hypothesis is added. The argument uses
actual torus squares and their actual exponential logarithms, the existing
split-torus time-one/whole-line centralizer equality, and the zero original
Lie center supplied by original real-Lie simplicity. A regular torus
exponential first places the base center in the same actual split torus.

This is source progress only: **5 verified / 14 unverified / 0 newly verified**.
The file has one local explicit unfinished proof, for the nonexceptional
endpoint/central-character classification. The center-containment draft also
still depends on the unfinished stronger structural stable-torus construction.
No new theorem is admitted or counted verified from this source-only pass.
### Stable-torus Borel intersection verified

The current `GeometricBorelCartanIntersection.lean` source
`aa5708f6abbaf16c3dea2dd3f55b335cf75659b568f71f0753d3f87779ed00fa`
passed ordinary-kernel compilation and the exhaustive axiom gate for all 21
module-owned declarations. Only the standard three axioms occur; there is no
`sorryAx`. Its object is
`b5870727c7d47f1c76a7dd64aed01538c5f002e20381e372924f8f79e3f8d0ed`.
The only proof repair explicitly annotated the existing original real-point
carrier in one exponential matrix expression. The exact theorem-signature
bytes are unchanged, SHA256
`5fc4002711fb350915c00866d06a0f3b416961ac11ca6e7166101999208aef1f`.

This proves the actual geometric Borel intersection B intersect theta(B) equals
the real points of a supplied compatible stable split geometrically maximal
torus. It does not construct that torus from the stronger bare group/Borel
hypotheses. `BorelStableSplitTorus.lean` remains unchanged and unverified.
The original compact-extension target still depends on that structural gap.

The unchanged prerequisite `OppositeCocharacterFiltrations.lean` also passed
source replay and the exhaustive gate for all 28 owned declarations, with only
standard axioms and no `sorryAx`. It is tracked separately, outside the 19-file
cohort. Both source/object/dependency contexts stayed unchanged. The complete
accepted 494-object namespace was transported byte-identically for Lean's
package-root resolution; this transport is not itself a new proof verdict.

Receipts are in
`../tmp/section5-borel-intersection-20261110/prepared-20261110T134109674273Z/run-20261110T134125918441Z/`.
The target receipt SHA256 is
`bcb6f328eb746d2224cd62d8475df7ef95f1b9870b80dc91c9b64bbfa5345954`;
the prerequisite receipt SHA256 is
`9c751f829d4cc0f20cdfe72241eae8524160c208118e2b2c1c70fe2edb1207ef`.

Current S5-19 count: **6 verified / 13 unverified / 1 newly verified in this
sequence**, two new since reconnection and five new in the focused verification
phase. All owned compiler children were reaped and the slot released before
another task can launch. No full Lake build, Section 5 commit or push is claimed.

The center-containment source-only refinement now has SHA256
`39ff8f4fa66965919796b87fef039143699986b6daee704cd574246f597b2380`,
after explicit reuse of the established monoidal-morphism instance in its
smooth-inclusion step. An independent source review found its mathematical
chain sound. It remains unverified, with the same exact principal statement,
one local classification hole, and the existing structural torus dependency.
### Geometric Borel product factors accepted from exact retained proof evidence

`GeometricBorelKernelProductFactors.lean` is now verified for the current
source `fcc525e908f30055cec8315e8563a662e67163014d32327e618654f8731dceef`.
Its exact object `40377a11de14eb898941ef5af38e1c357dbb4b7e0aa7e7046af3e58b4287e366`
already had an authenticated successful ordinary-kernel source compilation,
with exact pre/post source and all six current direct imports bound. That
accepted compilation record was reused; no new source compile is claimed.
A fresh exhaustive axiom check of all 26 owned declarations passed, with only
standard axioms and no `sorryAx`. All source/import/namespace guards passed.

The result preserves the same original Borel section, projection, inducing
maps, factor/component identities and differential, and supplies its actual
smooth Borel/compact factors and kernel topology. Its compatible split torus
and other explicit geometric hypotheses remain part of its precise scope.
It is not the unfinished original fixed-infinitesimal-character classification.

The receipt is
`../tmp/section5-distinguished-20261110/GeometricBorelKernelProductFactors-check-20261110T152538454821Z/verified-receipt.json`,
SHA256 `73ca8f102b4fb1b9e4b198e0039c308f4d48f2e5c5b1fa4695419e99e6eee0be`.
It retains the exact historical success-record and context-authority pointers,
and explicitly labels the compilation as reused accepted proof evidence.

Both unchanged prerequisites `FiniteCoveringSubgroups` and
`SmoothCoverProductFactors` also passed source replay and exhaustive axiom
gates (three and five declarations respectively). They are outside S5-19.

Current S5-19 count: **7 verified / 12 unverified / 1 newly verified in this
step**, three new since reconnection. Six new file passes have been accepted
in the focused verification phase. The two newly drafted covering/geometric
distinguished-principal-series candidates are next; their full original
principal assembly and Harish-Chandra/PBW obligations remain unverified.
### Covering distinguished-principal-series theorem verified

`CoveringDistinguishedPrincipalSeries.lean`, current source
`a679851858ff03c48aa589673d586b1a91bdbc675e668230b64adb80ecadbead`,
passed ordinary-kernel compilation and the exhaustive axiom gate for all three
owned declarations. Only standard axioms occur, with no `sorryAx`. Its object
is `deaf0544cf99c49b6c816a104575892eac3fc39bdd193aa1104b285fde90aebe`.

The only source repair imported the existing automatic-smoothness theorem
and activated the existing canonical principal-series Lie-group instance.
Every declaration statement and proof body is byte-identical to the draft.
The source-repair receipt and full source/import/namespace guards are retained.

The two theorem results treat the actual normalized induction and covering
lifts from the original Cartan retraction, smooth factorization and simply
connected kernel data. They prove compact multiplicity one and a unique
distinguished simple subquotient for every irreducible finite Cartan type
admitting the specified smooth compact extension, including genuine types.
The compact extension remains an explicit hypothesis of this auxiliary result;
the full original assembly, parameter character, Harish-Chandra finiteness and
fixed-character classification remain unverified elsewhere.

The receipt is
`../tmp/section5-distinguished-20261110/CoveringDistinguishedPrincipalSeries-check-20261110T153710986049Z/verified-receipt.json`,
SHA256 `6170548fbbdb728b479274f541c5cc8d2145f7c01fb6d0a56e384599d43b78c6`.

Current S5-19 count: **8 verified / 11 unverified / 1 newly verified in this
step**, four new since reconnection. The final queued current-source candidate
is `OriginalGeometricDistinguishedConstituent.lean`. No full Section 5 proof,
full Lake build, commit, push or admission of an unfinished principal result
is claimed.
### Source-only torus-geometry progress after the verification queue

`BorelStableSplitTorus.lean` now has saved source
`fc0942b41cbdcefe23b65c248c6023c9b12e1d9b2d28401755b3607e45eed8da`.
Full proof bodies are drafted for the following existing-object statements:

- `isLieAbelian_inf_comap_of_negativeTranspose`: the actual solvable
  Cartan-stable Lie intersection is abelian, via derived Cartan positivity
  and its central radical.
- `commute_transpose_of_mem_solvable_cartan_intersection` and
  `eq_zero_of_nilpotent_mem_solvable_cartan_intersection`: its faithful
  matrices are normal, and a nilpotent such matrix vanishes by trace positivity.
- `exists_algebraic_cartanMatrix_closedImmersion`: conjugate the actual
  algebraic embedding by the actual real basis-change point, retaining a
  closed immersion with the negative-transpose Cartan formula.
- `isNilpotent_matrix_differential_of_unipotent`: apply the existing
  dual-number/unipotent-matrix theorem to the genuine algebraic differential.
- `exists_cartanDifferential_solvable_intersection_isLieAbelian`: derive the
  actual smooth differential and intersection statement from the original
  compact-real-form hypothesis, without a supplied representation premise.

Categorical pullback/intersection closedness of the actual prescribed
Borel intersection is also proved in source. No accepted dependency source
was edited, no new carrier/definition/axiom was introduced, and no Lean
compiler was launched for these drafts.

The principal theorem's exact signature bytes remain unchanged, SHA256
`369fc75355cee1c9bb86328fa79b3136caa228ef15b53b7ed67cdc5572b6128d`.
Exactly one local unfinished proof remains, the original actual intersection's
geometric-maximal-torus/split conjunction. The actual Borel tangent
solvability/identification, algebraization and connected/full-rank torality,
and separate real split descent still require proof. No group-level torality
is inferred merely from Lie abelianness or absence of nilpotent directions.
For the general reductive statement, any orthogonality argument must retain
central directions using the faithful invariant trace form, or justify a
semisimple reduction; the full Killing form is not assumed nondegenerate.

Verification count is unchanged: **8 verified / 11 unverified / 0 newly
verified** in this source-only pass. The snapshot and source metadata are
retained under the torus worker's revisions directory; no unfinished result
is admitted by this report.

## Reconciled counting units and Cartan projection proof, 11 November 2026

The current Section 5 catalogue has 69 entries: 56 with status `proved`,
one with status `formalized`, and 12 with status `staged`; none has status
`admitted`. These are mathematical entries. The separate S5-19 list counts
nineteen selected source files needed for the outstanding original results.
Its eight verified and eleven unverified files are neither a total for
Section 5 nor in one-to-one correspondence with the catalogue entries.
Future reports must label these two counting units separately.

In `HarishChandraProjection.lean`, the original principal statement now
uses proved preservation of the positive-left and negative-right subspace,
and a proved construction of the unique algebra homomorphism on the center
from a complementary Cartan image. The original statement and all existing
docstrings are preserved; the reserved lambda identifier is escaped without
changing the quantified mathematical assertion. An unused complexification
import was removed. The original projection still requires injectivity of
the Cartan enveloping inclusion and the triangular PBW complement. It remains
unverified and contributes no newly verified file.

The focused source check succeeds with exactly the remaining PBW warning.
The two auxiliary proofs and ordinary enveloping evaluation report only
`propext`, `Classical.choice`, and `Quot.sound`. Exact sources and checks are
recorded in `C:/Users/kayue/Desktop/ABPTV/tmp/section5-harish-chandra-20261111/partial-proof-verification.json`.
No full Section 5 theorem completion is asserted.


## Verified triangular complements and three corrected entries, 11 November 2026

Three direct-complement assertions are proved in
`RootTriangularDecomposition.lean`: positive and nonpositive real root sums
are complementary; for a regular evaluation, the positive root sum is
complementary to the Cartan plus negative root sum; the Cartan is disjoint
from every positive root sum. The complete revised module passes ordinary
Lean checking and all 21 owned declarations use only standard axioms. The
original Harish-Chandra projection derives this Lie decomposition from its
original root-regularity hypothesis. Its injective Cartan enveloping
inclusion and triangular PBW complement remain the single unfinished proof.

The connected-abelian-cover theorem, standard symplectic compact-Cartan
equality, and symplectic coordinate-rotation covering-center theorem had
accepted proof records but still appeared as proposed. Their exact current
sources, objects, direct dependencies and axiom reports were revalidated;
the mathematical entries were compared with the actual declarations. They
are now registered at their admitted locations with the same identifiers,
statements and scope. The original exceptional-family comparisons and
classifications remain unfinished. This registers three earlier proofs; it
does not assert three newly completed original theorems.

Section 5 now has 59 proved results, one formalized definition and nine
proposed entries, with no admitted overview. The separate nineteen-file
list still has eight verified and eleven unverified files. The original
geometric distinguished-constituent verification is currently running and
is excluded from both acceptance counts.

The mathematical-entry checks have zero errors and 36 warnings. Lean
reference checking has 1,844 agreements and zero conflicting references;
76 Markdown-only and 480 Lean-only references remain recorded. All four
affected mathematical pages render with zero issues. The offline progress
record has been regenerated and its Section 5 row reads 59, 1, 9, 0.
The local checked publication is `C:/Users/kayue/Desktop/ABPTV/tmp/s5hc`.
Exact verification and acceptance records are retained in
`C:/Users/kayue/Desktop/ABPTV/tmp/section5-harish-chandra-20261111/continuation-checkpoint.json`.


### Subsequent distinguished-constituent check

The check of source `6f5b5b2dc1dc19b9e5e88851617a97742374c9df4450bebf7580583f953bad5b`
ended with an instance-search error in the *statement* of `hlogM`, followed
by the unchanged global heartbeat bound. It did not reach acceptance.
The failed child was reaped, and the source, accepted dependencies and
private namespace remained unchanged. The repair activates only the
existing canonical `Subgroup.toGroup M` instance immediately before the
assertion. Every other byte, the original mathematical statement and all
limits are preserved. The revised check is queued separately and remains
unverified. The catalogue remains 59 proved, one definition and nine
proposed entries; the nineteen-file list remains eight verified and eleven
unverified.


## Triangular enveloping spanning, 11 November 2026

The spanning assertion for the original Cartan enveloping image and
positive-left/negative-right subspace is now proved. The auxiliary theorem
works over every commutative base ring, assuming only the stated spanning
of the three original Lie subalgebras and normalization of the positive one
by the middle subalgebra. A commutator-product induction proves the assertion
without an ordered-basis independence hypothesis. The original projection
applies this assertion to its already proved regular root decomposition.
Its one remaining unfinished proof now asserts only injectivity of the
Cartan enveloping map and disjointness from the nilpotent-term subspace.
All original principal statements and existing docstrings are preserved.

The focused source check succeeds with one explicit remaining PBW warning.
The five checked auxiliary declarations use only standard axioms. The
mathematical entry gives separate spanning and restriction-to-center lemmas
with proofs and retains the remaining independence assertion explicitly.
The complete parameter construction remains proposed.

The second geometric distinguished-constituent check again failed at the
composite-homomorphism assertion. A generic exponent-two logarithm lemma
was subsequently proved independently, including explicit subgroup domains
and the inverse-scalar argument. The next source uses the conclusion of
this checked lemma directly. The full geometric theorem remains unverified.
Section 5 remains 59 proved, one formalized definition and nine proposed
entries. No newly verified catalogue entry is claimed in this continuation.


## Cartan enveloping injectivity, 11 November 2026

The original canonical homomorphism from the Cartan enveloping algebra to
the complex semisimple enveloping algebra is now proved injective. The
proof derives a basis of the Cartan dual from the original adjoint weights,
extends the original adjoint action to the actual tensor algebra, and
uses nonzero products of root vectors to obtain every natural-number
weight on the dual Cartan basis. The ordinary enveloping algebra of an
abelian Lie algebra is identified with its polynomial algebra by the two
universal properties. Vanishing on all natural-number tuples forces the
Cartan polynomial to be zero. No PBW hypothesis or supplied faithful
enveloping action is assumed.

The integrated HarishChandraProjection.lean has source SHA256
`e43cae629c5649b64f30b0460a8534b7abd186c85023140622b9673f3748cbcb`. All three public mathematical statements and existing
docstrings are preserved. Thirteen auxiliary declarations, including the
new inclusion theorem and its seven prerequisites, pass ordinary Lean
checking and the standard-axiom gate. Exactly one explicit unfinished
proof remains: zero intersection of the Cartan enveloping image with the
positive-left/negative-right subspace. The original projection and the
original parameter-character theorem therefore remain unverified. The
precise record is `C:/Users/kayue/Desktop/ABPTV/tmp/section5-harish-chandra-20261111/partial-proof-verification-v6.json`.

The distinguished-constituent check with the preserved local lets option
again exhausted its six-million-heartbeat bound. A diagnostic check
confirmed repeated comparison of geometric subgroup instances, with
160 seconds spent in the final supplied family comparison. The next
revision introduces the five original statement-bound carriers as local
definitions and avoids expanding the whole conclusion. Its original
statement and bound are unchanged. It remains queued for the existing
18 GiB availability condition and is not counted as proved.

Section 5 remains at 59 proved entries, one formalized definition and
nine proposed entries. No newly verified catalogue entry is asserted.
The separate nineteen-file list remains eight verified and eleven
unverified files.


## Original geometric distinguished constituent verified, 11 November 2026

The complete declaration
`Langlands.RealCoveringGroups.exists_original_geometric_distinguishedPrincipalSeries`
is verified for the current source `27851dcc2b8119fdc4cfba965afb1db6675723bf897e84c140e6c1c55e02859a`. Its original quantified
statement is preserved. Ordinary Lean checking succeeds; the resumed
exhaustive axiom examination accepts all 25 owned declarations, including
the principal theorem, using only the standard axioms. The successful
source check is reused without repeating it. The exact record is
`C:/Users/kayue/Desktop/ABPTV/tmp/section5-distinguished-20261110/OriginalGeometricDistinguishedConstituent-check-20261110T184130176031Z/verified-receipt.json`.

The existing mathematical entry has been compared with the actual
declaration and admitted without changing its identifier, statement,
proof or scope. Its explicit geometric Borel–Cartan comparison and
supplied smooth compact extension remain hypotheses. No completion of
the full original Proposition 5.6 is asserted: finite generation and
length, the Langlands comparison, and fixed-infinitesimal-character
uniqueness remain outstanding.

Section 5 now has 60 proved entries, one formalized definition and eight
proposed entries. One catalogue theorem is newly verified since the
preceding report. The separate nineteen-file list has nine verified
and ten unverified files.


## Complete relative PBW theorem retained, 11 November 2026

The complete relative PBW multiplication theorem has been adapted from
Tau Ceti commit `83769e442d55cda9d85b3927a93b286831c595ff` to the fixed
Lean 4.33.0 environment. Fifteen new external source files and two unchanged
local prerequisites pass ordinary Lean checking; all 401 owned declarations
use only standard axioms. The original notices and exact source provenance
are retained in `lean/vendor/lie-integration/TauCeti-pbw-SOURCES.json`, with
the precise compatibility patch beside it. Existing dependency sources,
the toolchain and Mathlib are unchanged.

This proves full relative PBW independence, in addition to spanning.
The next original proof obligation is to apply it twice to the positive,
Cartan and negative factors, then apply the ordinary augmentations to
the two nilpotent factors. This must prove zero intersection for the
actual original subspace; it is not an extra hypothesis of the original
Harish-Chandra theorem. That original application remains unfinished.

Exact records and the next assertion are in
`C:/Users/kayue/Desktop/ABPTV/tmp/s5pbw/verified-pbw-receipt.json` and
`C:/Users/kayue/Desktop/ABPTV/tmp/s5pbw/next-triangular-projection.json`.


## Original opposite Harish-Chandra projection proved, 11 November 2026

The complete relative PBW theorem now proves the required zero intersection.
The new `EnvelopingTriangularProjection.lean` constructs the linear Cartan
projection over an arbitrary field. Its assumptions are precisely the direct
positive/Cartan/negative decomposition and normalization of the negative
subalgebra by the Cartan subalgebra. No finite-dimensionality, semisimplicity,
supplied projection, or assumed enveloping injectivity is required for this
auxiliary assertion. The proof applies relative PBW twice and uses the
ordinary augmentations of the outer enveloping factors.

`HarishChandraProjection.lean` derives these hypotheses from its original
regular root decomposition. Its unique opposite Harish-Chandra projection
and the ordinary parameter-character construction are proved. All three
public statements are byte-for-byte unchanged from the earlier checked
source. The congruence uses positive-left and negative-right terms, and
ordinary evaluation retains the original plus-rho normalization.

Both complete files pass ordinary Lean checking. Exhaustive transitive
axiom examination accepts all 28 declarations: nine in the triangular
projection file and nineteen in the original Harish-Chandra file. Only
`propext`, `Classical.choice`, and `Quot.sound` occur. Exact sources,
objects, dependencies, signatures, and ordinary verification logs are
recorded in `C:/Users/kayue/Desktop/ABPTV/tmp/s5pbw/projection-context/verified-receipt.json`.

The infinitesimal-character entry contains the self-contained zero-intersection
proof and the complete opposite-projection theorem. Its application to the
actual original induced functions and uniqueness at fixed infinitesimal
character remain unfinished. Thus this entry remains proposed.

Section 5: **60 verified; 8 unverified; 0 newly verified since the preceding
report.** The one formalized definition is separate. The selected nineteen-file
list now has ten verified and nine unverified files; one file is newly verified.
These two counting units are distinct. No full Section 5 completion, whole
project build, commit, or remote publication is asserted.


## One-sided central congruence and evaluation proved, 11 November 2026

`OneSidedHarishChandraProjection.lean` proves the unique opposite
Harish-Chandra projection with its stronger positive-left congruence.
The finite-dimensional complex Lie algebra, nondegenerate Killing form,
Cartan subalgebra and regular element are the original hypotheses.
No one-sided decomposition or supplied projection is an assumption.

The proof chooses bases from the actual positive and nonpositive root
spaces and uses the verified relative PBW basis. Every PBW monomial is
an eigenvector for commutation with the original Cartan element. Centrality
annihilates every coordinate of nonzero eigenvalue. In the nonpositive
factor, the zero real eigenvalue condition forces each occurring generator
into the original Cartan. The previously verified zero-intersection result
identifies the resulting representative with the original opposite projection.

The same file proves `enveloping_evaluation_of_positive_congruence` for
arbitrary complex vector spaces, a specified actual Lie action, and a
linear evaluation into any complex vector space. Its assumptions are
precisely positive-generator vanishing and the Cartan weight identity.
Induction on the ordinary Cartan enveloping generators extends the latter
identity, and linearity annihilates the positive-left span. Neither a
central scalar-action identity nor an infinitesimal character is assumed.

Ordinary Lean checking and exhaustive transitive axiom examination accept
all seventeen declarations, including both public assertions. Only
`propext`, `Classical.choice`, and `Quot.sound` occur. The exact current
sources, objects and logs are recorded in
`C:/Users/kayue/Desktop/ABPTV/tmp/s5pbw/projection-context/one-sided-verified-receipt.json`.
The earlier original projection and its three public statements are unchanged.

The mathematical entry now contains the one-sided congruence and evaluation
proofs. It remains proposed: the two evaluation identities must be derived
for the actual original genuine inducing type, and the scalar identity
must be proved at every original group point. The existing scalar trivial-type
differential results from the separate linear-group work are insufficient
for this general application. Arbitrary right translations must not be
assumed to preserve the compact-finite principal space. Fixed-character
uniqueness remains separate.

Section 5: **60 verified; 8 unverified; 0 newly verified since the preceding
report.** The one formalized definition is separate. The selected nineteen-file
list remains ten verified and nine unverified files. No new complete catalogue
entry, full Section 5 completion, whole project build, commit or remote
publication is asserted.


## Original inducing differentials for arbitrary Cartan type proved, 11 November 2026

`GenuineNormalizedInducingDifferential.lean` proves five assertions for
the original normalized inducing representation and actual principal
functions. The Cartan representation is arbitrary. The continuous Cartan
projection has discrete target, so it equals the identity locally at the
identity. The actual inducing action therefore has the original parameter
plus positive-root half-sum as its differential. Differentiating the actual
left covariance and actual subgroup inclusion gives the same formula at
every group point and the actual complexified Lie-action evaluation at
the identity.

The full positive real root sum annihilates both the left inducing
differential and the identity evaluation of the actual Lie action. Its
proof uses the stated original Borel differential-image comparison,
regular Cartan direction, and a linear realization with injective
differential. It does not require the nonlinear covering group to have a
faithful linear representation. A finite covering kernel is compatible
with the hypothesis. The subgroup inclusion has trivial kernel and hence
injective differential. The original vector-character differential
annihilates brackets, and generalized root powers give its vanishing on
the positive root sum. The real root argument requires no additional
triangularizability assumption.

All seventeen declarations in the permanent file pass ordinary Lean
checking and exhaustive transitive axiom examination. Only `propext`,
`Classical.choice`, and `Quot.sound` occur. Current sources, objects,
direct dependencies and logs are recorded in
`C:/Users/kayue/Desktop/ABPTV/tmp/s5pbw/projection-context/genuine-differential-verified-receipt.json`.
Existing public statements and docstrings in other files are unchanged.

The mathematical entry states the actual normalized differential and
positive-root assertions with their exact intermediate hypotheses. The
original principal theorem must still derive the geometric differential
comparison, identify its actual logarithm differential with the prescribed
Cartan coordinates, and pass to the original complexified positive
subalgebra. The central scalar identity at all group points and uniqueness
at fixed infinitesimal character remain unproved. No conditional result is
registered as the complete original parameter construction.

Section 5: **60 verified; 8 unverified; 0 newly verified since the preceding
report.** The one formalized definition is separate. The selected nineteen-file
list remains ten verified and nine unverified files. No complete additional
catalogue entry, whole project build, commit or remote publication is asserted.


## Original complexified Cartan parameter constructed, 11 November 2026

`ComplexifiedCartanCharacters.lean` proves the unique extension of an
arbitrary real-linear Cartan weight to a complex Lie character on the
actual complexified image subalgebra when that subalgebra is abelian.
Every real tensor generator has its prescribed original value. The proof
uses the existing scalar extension of the actual inclusion, its real and
imaginary parts, `LinearEquiv.ofInjective`, and
`LinearMap.liftBaseChange`. The original Cartan remains the existing
image subalgebra; the tensor equivalence is used only in the proof.
No private root-functional definition is copied or replaced.

The same file proves extension of the real Cartan evaluation identity,
and extension of real-generator vanishing to an arbitrary complexified
Lie subalgebra without an abelianity assumption. Under the original
finite-dimensional complex Killing and regular-Cartan hypotheses, the
real Cartan weight and stated positive-generator vanishing construct the
central parameter character by ordinary enveloping evaluation composed
with the verified one-sided opposite Harish-Chandra projection. Its
central scalar identity is proved under the specified linear evaluation.
A central character is a conclusion, never a supplied hypothesis.

All four permanent declarations pass ordinary Lean checking and exhaustive
transitive axiom examination. Only `propext`, `Classical.choice`, and
`Quot.sound` occur. The three necessary prerequisite source files
`RankOneCayleyConjugation`, `CayleyCartanRoot`, and `ComplexCartanRootSpaces`
were checked in the private verification directory, with unchanged
sources. The exact current sources, objects, dependencies and logs are
recorded in
`C:/Users/kayue/Desktop/ABPTV/tmp/s5pbw/projection-context/complexified-character-verified-receipt.json`.
Existing public statements and docstrings are unchanged.

The mathematical entry includes the character-extension and evaluation
proofs. For the original principal series, the real weight is the original
parameter plus half-sum composed with the prescribed Cartan coordinates.
Its identification with the actual logarithm differential still requires
the original geometric comparison. The complexification of the real
positive sum must still be identified with the complex positive-root
subalgebra. The central scalar identity at every group point and
fixed-character uniqueness remain separate unproved assertions. The full
parameter entry remains proposed.

Section 5: **60 verified; 8 unverified; 0 newly verified since the preceding
report.** The one formalized definition is separate. The selected nineteen-file
list remains ten verified and nine unverified files. No additional complete
catalogue entry, whole project build, commit or remote publication is asserted.


## Original logarithm normalization and actual Cartan evaluation, 11 November 2026

The original discrete-Cartan and positive-exponential factorization now
proves the actual logarithm differential formula. Differentiation of the
base Borel retraction and section identifies the formula on the
prescribed original Cartan. The covering differential comparison then
transfers the Borel evaluation identity to those same coordinates. These
four assertions and their local regularity declaration are proved in
`OriginalCartanLogarithmDifferential.lean`. Every declaration and all its
transitive axioms were checked; only the standard axioms occur.

The application in `CoveringCartanLogarithmEvaluation.lean` constructs the
map from the actual inverse-image Borel to the actual base Borel. It uses
the original covering restriction and the existing equivalence onto the
closed point-image subgroup. The proof derives smoothness and
surjectivity of this map's differential; the ambient covering
differential is injective. It applies the already verified inducing
covariance identity to evaluation at the identity on the actual
`normalizedPrincipalSeries`, with its actual
`normalizedPrincipalSeriesLieAction`. The resulting Cartan weight is
literally the original parameter plus the positive-root half-sum,
composed with the prescribed coordinate equivalence. Both declarations
in this file pass the same ordinary Lean and exhaustive axiom checks.

The original base factorization, section and coordinate equations remain
explicit hypotheses of these comparisons. They must be obtained from the
original algebraic group in the complete principal assertion. No global
section of a covering torus, faithful group representation of the cover,
or supplied infinitesimal character is assumed. Every existing original
principal statement and docstring is unchanged.

These are prerequisites of the existing staged infinitesimal-character
entry. They do not complete its scalar identity at every group point or
its fixed-character uniqueness theorem. The complex positive-root sum
must still be identified with the scalar extension of the prescribed
real positive sum. The other original Section 5 obligations remain.

Section 5: **60 verified; 8 unverified; 0 newly verified since the
preceding report.** One formalized definition is recorded separately.
The nineteen-file inventory remains **10 verified / 9 unverified**;
these two new prerequisite files are outside that fixed inventory.
No complete staged mathematical entry is promoted by these checks.

Exact ordinary-kernel and exhaustive-axiom records:

- `C:\Users\kayue\Desktop\ABPTV\tmp\s5pbw\projection-context\logarithm-differential-verified-receipt.json`; SHA256 `fcc4020117a5cccce020a2e62d1e9715e4fa53e8e2c959daa853cdb6d6e8d0ee`; 5 declarations.

- `C:\Users\kayue\Desktop\ABPTV\tmp\s5pbw\projection-context\covering-cartan-evaluation-verified-receipt.json`; SHA256 `59fd0945b43f22ba804b3f1cf2e4f2efd25bfe15d9ef199564c43245919a0b03`; 2 declarations.

The design ledger was amended before each new canonical source. All
seven declarations use only `propext`, `Classical.choice` and
`Quot.sound`. No unfinished proof or new axiom occurs in either file.
Design lint reports sixteen existing findings outside the touched
sources and none in either new file. No complete-project Lean build,
commit, push or remote publication is claimed.


## Original real and complex positive roots compared, 11 November 2026

The new intrinsic theorem `exists_real_root_on_complexified_cartan`
restricts every root of the actual complexified split Cartan to an
original real root on its original real tensor generators. It reuses the
existing private root comparison and original generator identity inside
`ComplexCartanRootSpaces.lean`; it does not define another functional or
copy a private construction. Every earlier definition, statement,
docstring and proof is preserved. All 41 declarations of the complete
revised file pass the ordinary Lean and exhaustive transitive-axiom
checks. The unchanged `ComplexifiedCartanCharacters.lean` has also been
rechecked against the revised dependency; its four declarations use only
standard axioms.

`ComplexPositiveRootSpaces.lean` proves the original positive-root
comparison for every original real Cartan element: the existing complex
positive subalgebra is exactly the actual scalar-extension image of the
original real positive root sum. The proof extends real root functionals
through the existing unique Cartan-character theorem. Conversely, the
original real and imaginary parts of each complex positive root vector
belong to its restricted positive real root space. No replacement
positive subalgebra or complexified Cartan is introduced.

The same file proves complex root regularity from original real root
regularity, and derives complex positive-generator vanishing from
vanishing on the original real positive sum. The original real Cartan
weight and these real positive identities consequently construct the
ordinary central parameter character and its identity under the stated
linear evaluation. All eight declarations of the new file pass the
ordinary Lean and exhaustive transitive-axiom checks. Thus the three
checked files account for 53 declarations, including seven new
mathematical assertions. This is not a count of new catalogue entries.

The actual logarithm comparison and covered-principal-series Cartan
evaluation from the preceding continuation remain unchanged. The full
original geometric constructions, scalar action at every group point,
and fixed-character uniqueness remain to be proved. In particular, the
central identity under a specified evaluation is not substituted for the
full infinitesimal-character assertion.

Section 5: **60 verified; 8 unverified; 0 newly verified since the
preceding report.** One formalized definition is recorded separately.
The fixed nineteen-file inventory remains **10 verified / 9 unverified**;
these proof files lie outside that selected inventory. No full staged
mathematical entry is promoted by this continuation.

Exact ordinary-kernel and exhaustive-axiom receipts:

- `C:\Users\kayue\Desktop\ABPTV\tmp\s5pbw\projection-context\complex-root-restriction-verified-receipt.json`; SHA256 `0e5ac2fd716b873aa8ef70b5757836258f4316d5cb021721c4dcea5afb4536fc`; 41 declarations.

- `C:\Users\kayue\Desktop\ABPTV\tmp\s5pbw\projection-context\complexified-character-verified-receipt.json`; SHA256 `15d922cebd9b1978d66d5bb4329fd0bac4173dc9625ee2d56f94c5762d35314f`; 4 declarations.

- `C:\Users\kayue\Desktop\ABPTV\tmp\s5pbw\projection-context\complex-positive-root-verified-receipt.json`; SHA256 `7d5535a1955317a9a089e24aafd8a6775cb691ef29e6a6dc50b9acd189e32aca`; 8 declarations.

The design ledger precedes both changes. Design lint has sixteen
pre-existing findings outside the touched sources and no finding in the
changed or new mathematical file. No full-project Lean build, commit,
push or remote publication is claimed.


## Central scalar action on the actual induced functions, 11 November 2026

`CentralEvaluationPropagation.lean` proves propagation of a central
identity under linear evaluation through every finite-dimensional
smooth connected-group orbit, using the actual orbit differential. Its
proof forms the intersection of kernels of all algebra evaluations.
Centrality places the actual vector difference in that subspace, and
the existing differential-invariance theorem gives group invariance.

The second assertion applies this argument to the original smooth
compact-finite equivariant functions. Smooth local finiteness is derived
from the existing induced-action theorem. The existing finite-orbit
differential compatibility identifies the compact differential with the
actual complexified induced action. Evaluation then vanishes on the
whole connected compact subgroup. Original left covariance and the
product decomposition give the scalar identity at every ambient group
point. No invariance of the compact-finite space under arbitrary ambient
right translation is assumed.

The third assertion constructs the normalized parameter character from
the original real Cartan and positive-root evaluation identities. Its
Cartan weight is literally nu plus the prescribed positive-root half-sum
in the original coordinate isomorphism. The character is ordinary
Cartan enveloping evaluation composed with the characterized opposite
Harish-Chandra projection. The conclusion is
`HasInfinitesimalCharacter` on the actual `normalizedPrincipalSeries`
with the actual `normalizedPrincipalSeriesLieAction`, hence scalar
action on every actual induced function at every group point. A parameter
character is not supplied as a hypothesis of this construction.

The complete canonical source passes the ordinary Lean check. All seven
owned declarations, including both generated auxiliary declarations,
pass exhaustive transitive-axiom checking with only the standard axioms.
The exact source, object and import hashes are retained in:

- `C:\Users\kayue\Desktop\ABPTV\tmp\s5pbw\projection-context\central-evaluation-propagation-verified-receipt.json`; SHA256 `500734b6f69f1f313a74973c0d128d0c8f38293d90c6e4d8fa17ba6be5087f0b`.

The original compact preimage is connected by the existing theorem
`connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm` under
the unchanged original hypotheses. Its transitive axioms were checked
separately and are standard; this is a recheck of an existing
prerequisite, not a newly completed catalogue entry.

The full original geometric instantiation remains outstanding: the
actual Borel and split Cartan must be constructed from the complete
principal hypotheses, and their maps must be identified with the
prescribed real Cartan and positive-root identities. Fixed-character
uniqueness and the two original finiteness assertions remain separate
unproved obligations. The complete original principal statement and its
docstring are unchanged. No unfinished proof is admitted by these results.

Section 5: **60 verified; 8 unverified; 0 newly verified since the
preceding report.** One formalized definition is recorded separately.
The fixed nineteen-file list remains **10 verified / 9 unverified**;
the new proof file is outside that list. The existing staged
infinitesimal-character entry gains these completed intermediate
assertions and explicit dependencies, with no promotion of its full scope.

The design ledger precedes the canonical source. Design lint reports
sixteen existing findings outside the touched source and none in the new
file. No complete-project Lean build, commit, push or remote publication
is claimed.


## Split Cartan and covering Borel differential, 11 November 2026

The actual inverse image of the original split Cartan under the covering
Lie isomorphism is proved to be a split Cartan. Restriction gives a
bijection of roots preserving all original Cartan values and actual root
spaces. At every prescribed Cartan element, the sum of positive root
spaces and its sum with the Cartan pull back to the corresponding sums
in the original covering Lie algebra. Regularity is preserved.

The covering-subgroup corollary applies the existing actual differential
comparison to the same original inverse-image subgroup, with its original
subspace topology and pulled-back Lie charts. Its smooth inclusion has
differential image equal to the inverse-image Cartan plus its own
positive root sum. No replacement Cartan or positive-root definition,
additional geometric hypothesis in an original theorem, or change to an
existing principal statement or docstring was introduced.

The nine public assertions in `SplitCartanPullback.lean` are checked in
ordinary Lean. Every one of its 13 owned declarations has only standard
transitive axioms. The existing `OriginalCoveringSubgroupDifferential.lean`
was separately recompiled from its current source, and all 2 of its
declarations were checked with the same axiom requirement. The check uses
an isolated output directory and does not alter another task's objects.
The design check has no findings in the new file; sixteen existing
findings are outside the changed sources.

The receipt is
`C:/Users/kayue/Desktop/ABPTV/tmp/s5pbw/projection-context/split-cartan-pullback-verified-receipt.json`,
SHA256 `510971e781c55bf7149407dcc3555a5041622812c717795d00e795a2ccf4e8a9`.

The next original application must combine the proved differential image
with the original Borel section and retraction, the actual logarithm and
its coordinates, and the original finite positive-root set. The stable
split-torus construction, both original finiteness assertions and
fixed-character uniqueness remain outstanding.

Section 5: **60 verified; 8 unverified; 0 newly verified since the
preceding report.** These are catalogue entries. The separate fixed
nineteen-file list remains ten verified and nine unverified files. This
new auxiliary file is outside that fixed list. No complete catalogue
entry, whole-project build, commit or remote publication is asserted.


## The original covering Borel factorization and one fixed projection, 11 November 2026

The actual covering Borel factorization now gives the infinitesimal
character of the whole actual smooth compact-finite normalized induced
representation. The normalization retains the literal finite image of
the positive base roots in the original torus tangent coordinates.
The proof derives the inverse-image Borel differential image, real
regularity, Cartan evaluation and positive-root vanishing from the
stated original maps and factorization, rather than assuming the two
evaluation identities.

The faithful base realization is composed with the covering projection.
Injectivity of its actual differential is derived from the trivial
kernel of the base realization and bijectivity of the covering
differential. The original Borel and torus inclusions likewise have
injective differentials by the finite-kernel theorem. A faithful group
realization of the nonlinear cover is not assumed.

One opposite Harish-Chandra projection is chosen before quantifying
over the parameter. For each parameter, the scalar-action theorem
constructs a character with the original parameter-plus-half-sum value.
Uniqueness of the opposite projection identifies its parameterwise
projection with the same fixed projection. The resulting character is
the ordinary enveloping evaluation composed with that projection.

The new source `CoveringBorelInfinitesimalCharacter.lean` has one public
theorem and two local instances. Ordinary Lean checking and the
exhaustive axiom check accept all three declarations with only
`propext`, `Classical.choice`, and `Quot.sound`. The exact accepted
direct imports are recorded in the receipt. There are no design
findings in the new source; sixteen existing findings are outside the
changed sources. Existing principal statements and docstrings are unchanged.

Receipt:
`C:/Users/kayue/Desktop/ABPTV/tmp/s5pbw/projection-context/covering-borel-character-verified-receipt.json`,
SHA256 `c8b12011aec0d09d29cdd9385034b333da2e9635123db81718477f57ee93a1e8`.

This theorem still assumes the stated original Borel factorization,
Cartan coordinates, product decomposition and compact connectedness.
The next assertion must obtain these witnesses from the original
geometric constructors, including the faithful base matrix realization.
The stable split-torus construction, both original finiteness theorems,
fixed-character uniqueness and all other staged Section 5 entries remain
in the full objective.

Section 5: **60 verified; 8 unverified; 0 newly verified since the
preceding report.** These are catalogue entries. The separate fixed
nineteen-file list remains ten verified and nine unverified files.
The new auxiliary source is outside that list. No whole-project build,
commit, push, remote publication or full original theorem completion
is claimed.
