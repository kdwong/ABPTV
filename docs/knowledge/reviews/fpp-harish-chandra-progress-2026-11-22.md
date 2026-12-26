# Spherical FPP: Harish–Chandra and original-operator comparisons

> **Current status, 23 November 2026, 09:20 HKT.** The fixed detailed
> checklist is **34 of 43 verified, 9 remaining**, within the five open
> items of the original **85 of 90** inventory. The original compact real
> form and full fixed subgroup in signature coordinates are verified.
> The original logarithm differential, actual real Lie comparison, and
> type B identification are also verified. The original geometric Weyl theorem is verified at every complex
> parameter; the final general bound remains unverified. Final Lemma 14.6
> and Fact 0(a) remain unfinished. The earlier eight-item summary below
> is historical; the current assertions are listed in
> [the detailed checklist](spherical-fpp-lemma-14-6-2026-11-21.md).


## Current formulation requested by the owner

The final declaration `sphericalFPP` is in `HarishChandraFPP.lean`. It
states the real dominant parameter bound with the existing
`IsUnitarizableHarishChandraModule` on the actual spherical constituent.
The module and its inherited actions are defined beforehand in
`OriginalSphericalConstituent.lean`, using the existing normalized principal
series and distinguished simple quotient. There is no Haar measure, basis,
integral kernel, or long list of Section 13 hypotheses in this declaration.
The supporting constituent construction passed its focused verification
(session 47496): its axiom report contains only `propext`,
`Classical.choice`, and `Quot.sound`. The earlier failed versions were
corrected by supplying the classical root finset and the existing
irreducibility theorem for the trivial complex line.
The short declaration, including the actual roots, actual quotient actions,
and the deduction of its positive Hermitian Harish--Chandra form, has now
passed type checking. Receipt:
`SphericalFPP.OriginalGeometricFPP.1edd88dff49a.1795314001759138400.log`.
`lean/tmp/fpp-harish-chandra/statement-check.json` records that precise scope.
Its axiom report contains `sorryAx`, so the final proof remains unverified.
The compact Lie hypotheses must be bound directly in this declaration;
the preceding section-variable versions left unresolved chart arguments.
No additional mathematical premise was introduced by that correction.

The final theorem has an explicitly unfinished proof; its statement draft
must not be described as a proved theorem or as an admitted FPP result.

The former long declaration is preserved unchanged as
`lean/tmp/fpp-harish-chandra/unfinished-analytic-sphericalFPP-8e3ff18fedf6.lean`.
Its final check, session 68676, is terminal at 5,000,000 heartbeats.
Diagnostics 39021 and 65047 are also terminal; neither eta expansion nor
omission of the associative Lie-ring instance resolved that old application.
The trace diagnostic 81586 is terminal and did not reach its intended
application under the small tracing allowance. None is counted as a proof.

The earlier `SphericalFPP` predicate in
`SphericalFPP/OriginalSphericalFPP.lean` remains unchanged and records the
equivalent complex-valued formulation restricted to real parameters.
The additional existential formulation of a geometric FPP has been withdrawn.
The earlier eight-item inventory is superseded by the detailed checklist linked above.
The assertions below are necessary comparison lemmas; they do not certify
completion of the final group theorem or Lemma 14.6.

## Admitted assertions

For the revised algebraic proof, the paper's own formulation of Theorem
13.10 is decisive: following (13.8), its positivity criterion concerns
the actual finite spaces `Hom_M(V_mu, C)` with the Hilbert structure inherited
from the compact representations. The accepted theorem may be applied in
that form directly. Reconstructing its criterion from a Haar kernel on the
whole principal series is unnecessary. This observation does not authorize
an independent Cartan-matrix formula or an extra admission of (13.9).
For the reducible finite derived adjoint representation, extend the criterion
by its finite orthogonal decomposition into irreducible compact types and
naturality of postcomposition on multiplicities. The actual Cartan embedding
and the normalized rank-one reflection comparison remain proved prerequisites.

The current admission record permits the Section 8 reduction, Theorem 13.10
with its original invariant-form construction, and factorization (13.12).
The separate admission of (13.9) and of the rank-one compact-picture
comparison has been withdrawn. The latter comparisons must be deduced from
the accepted form construction and the verified integral and continuation
results of Lemma 13.13. The earlier conditional FPP checks do not discharge
those obligations.

The four analytic clauses of the current actual-group draft have been
compared with the paper, pp. 738--739. The ordinary-value clause uses the
stated analyticity of the normalized standard operators when the real part
of the parameter is dominant. The Hermitian and necessary-positivity
clauses use Theorem 13.10 and its original invariant-form construction;
the latter is applied to the actual positive Hermitian Harish--Chandra
quotient. The final clause specifies the original simple operators by
their defining function-space integral and the reduced factorization
(13.12). Frobenius restriction of those operators and their Cartan
reflection formula are proved comparisons. The draft does not assume
(13.9), spherical petite detection, or an independent Cartan-matrix formula.

## Verified comparisons

The actual constituent construction in `OriginalSphericalConstituent.lean`
and the purely algebraic normalized-functional and finite-trace lemmas in
`AlgebraicInvariantFunctional.lean` and `AlgebraicMultiplicityTrace.lean`
have passed focused verification. Their reports contain only standard axioms.
The current inventory has 43 comparison modules and 67 standard-axiom
reports; these are not additional completed proof tasks. The fixed task
count remains four verified and four remaining.

The new `OriginalSphericalMultiplicity.lean` separates actual evaluation
Frobenius reciprocity from the old Haar-pairing theorem. Its first proof
has a standard-axiom report; the complete file is still under verification.
The inherited scalar dual form is constructed first on an abstract
equivariant dual and then specialized to the actual derived adjoint
representation. A general basis gives a positive dual form; identifying it
with the Hilbert structure in Theorem 13.10 additionally requires an
orthonormal basis for a compact-invariant form on that representation.
That requirement must not be omitted.

`NormalizedDistinguishedHermitian.lean` proves that a simple subquotient of
the actual normalized principal series, under smooth compact inclusion and
the Iwasawa decomposition, satisfies the existing Harish–Chandra condition.
Unitarity supplies the existing Hermitian Harish–Chandra condition and a
strictly positive invariant form. This uses the closed simple-subquotient
theorem independently of the unfinished finite-generation assertion for the
entire principal series.

The original abbreviation `SphericalPrincipalSeriesUnitarizable`, in
`LeviSplitSeriesTransport.lean:358`, asserts existence of a simple spherical
subquotient with a positive definite invariant Hermitian form for the
original actions. It does not contain `IsHarishChandraModule` as a defining
conjunct. The two theorems in `NormalizedDistinguishedHermitian.lean` prove
the Harish–Chandra and positive Hermitian Harish–Chandra assertions for
that same subquotient. No change of the abbreviation is required.

`CanonicalRootTriples.lean` constructs compatible real and complex
canonical-coroot triples from the existing normalized root homomorphisms.
`ComplexifiedDerivedAdjoint.lean` constructs the actual derived adjoint
action and proves bracket preservation and pointwise fixation of the
complexified derived Cartan by a centralizing torus element.

`DerivedCartanParameter.lean` identifies the positive system of the derived
Cartan with the original positive system and retains the original parameter
on the full Cartan. `OriginalInducingCoordinates.lean` proves equality of
the original torus tangent coordinates and the inducing coordinates from
their common original differential. Neither lemma removes central parameter
directions.

`OriginalGeometricParameters.lean` now supplies this comparison for the
existing original geometric Borel factorization. It derives the central
radical condition from the given compact real form, identifies the supplied
Cartan with the split Cartan of the existing root construction by equality
of their torus differentials, and hence proves split triangularity of that
same Cartan. The positive derived base and its parameter coordinates follow
in the original normalization. This completes the fourth fixed proof task;
the final simultaneous FPP deduction is still required.

`OriginalGeometricCartan.lean` proves that the prescribed torus
differential has image equal to the prescribed Cartan and that the
original Borel–compact intersection fixes its complexified derived Cartan.
Membership in this intersection implies membership in the commutative
split torus. Thus no independent compact fixed-vector condition is needed.
`OriginalGeometricRoots.lean` identifies the Cartan from the existing root
construction with this same prescribed Cartan and supplies its actual
normalized root homomorphisms, rotations, integrated rank-one groups, and
a faithful smooth matrix representation.

`OriginalGeometricIwasawa.lean` proves the geometric hypotheses needed for
Frobenius reciprocity for the prescribed original family. It constructs
the compact and Borel Lie structures, proves finiteness of their
intersection, and supplies a continuous retraction and smooth global
Borel–compact factors. It proves smoothness of the prescribed logarithm
and its vanishing on the finite intersection. The normalized roots and
smooth product theorem are the existing constructions; no additional
analytic assertion is assumed. Its complete check reports only the
standard axioms. The subsequent evaluation and Haar-pairing construction
in `OriginalGeometricForms.lean` has also passed its complete focused
check. Its evaluation is at the identity in the prescribed original
principal series, and its Haar trace is on the actual complexified derived
adjoint multiplicity. Independence of the spherical action from the finite
retraction retains the original prescribed logarithm and function spaces.
The original Iwasawa choices are taken from the verified preceding lemma;
no additional geometric or analytic assertion is assumed.

`OriginalCentralExtension.lean` proves existence and uniqueness of the
real extension of any derived Cartan functional that vanishes on the
centre. Its conclusion is in the original full inducing-coordinate space.
It supplies the original parameter needed for the Hermitian family without
removing central directions from the original parameter space.

`LongFormHermitian.lean` proves the finite-trace passage from a Hermitian
principal-series form to Hermitian symmetry of the induced multiplicity
operator. The hypotheses are the literal trace pairing, the induced action
of the original operator, and the construction of the principal-series form
by insertion of that operator. Hermitian symmetry is a conclusion of this
lemma.

`RankOneIntegralComparison.lean` proves the scalar action of the original
spherical rank-one integral on both dual rotation weights of absolute value
$`2n`$. `CartanIntegralRestriction.lean` evaluates its zero and opposite
weight-two terms. `OriginalCartanIntegral.lean` combines the actual rotation
orbit with invariance of the Killing form to give the original factor

$$
Q(s)f=\frac{f+s g}{1+s}\qquad(s>0),
$$

where $`f`$ and $`g`$ are the original Cartan functional and its reflected
functional. The individual opposite-weight functionals need not be
$`M`$-equivariant; only their original sum is used. No petite hypothesis on
the whole adjoint representation is assumed, and no action on an unrelated
dual space is admitted.

`OriginalDerivedCartanOrbit.lean` now derives the required orbit in the
actual derived tangent Lie algebra from the original normalized root
homomorphism, its integrated $`SL_2`$ homomorphism, and the original compact
rotation. `ComplexifiedCartanOrbit.lean` gives its complexification for the
actual compact adjoint representation. `OriginalDerivedReflection.lean`
identifies the reflected Cartan vector with the canonical derived
coreflection. Thus these orbit and reflection identities are conclusions,
rather than independent geometric assumptions.

`OriginalMultiplicityIntegral.lean` identifies the original flat-intersection
multiplicity space with its subgroup-of-$`K`$ description, preserving every
functional. Conjugation by that equivalence transfers both meromorphy and
the defining normalized integral to the original `CompactMultiplicity`.
`OriginalMultiplicityPairing.lean` proves that an injective realization in
linear maps from a finite-dimensional space admits the positive finite-trace
pairing. `OriginalMultiplicityHaarPairing.lean` applies the existing compact
Frobenius reciprocity and compact induction Haar pairing to the original
space itself. For a basis $`(u_j)`$ of the prescribed compact representation,
the resulting positive definite pairing is

$$
c(f,g)=\sum_j\int_K
 \overline{f(\rho(k)u_j)}\thinspace g(\rho(k)u_j)\thinspace dk.
$$

Its construction does not assume a separately chosen positive form on the
multiplicity space. The actual long operator must still be identified with
postcomposition under this same Frobenius reciprocity.

`OriginalMultiplicityLongForm.lean` now proves that postcomposition under
this original compact Frobenius equivalence gives a multiplicity form
equal to the finite trace of the original Haar form with the long operator
inserted in its second argument. Hermitian symmetry and nonnegativity are
conclusions. Its hypotheses specify the original Hermitian form, its Haar
formula and, for nonnegativity, its nonnegative diagonal. They do not include
a separate multiplicity-adjoint identity. The application of the admitted
Theorem 13.10 to this same family remains to be written.

`OriginalPrincipalSeriesForms.lean` further constructs the evaluation
Frobenius isomorphisms for the original normalized principal series at every
parameter. For an original intertwiner between two members of this family,
it proves the finite-trace identity for the operator induced on the original
`CompactMultiplicity B K`. The original Haar formula for an invariant
Hermitian principal-series form gives Hermitian symmetry and, when the
original form is nonnegative, nonnegativity of this multiplicity form.
Neither the Frobenius isomorphism nor the multiplicity operator is replaced
by an unrelated map.

`SmoothComplexifiedDerivedAdjoint.lean` derives smoothness and finite
dimensionality of the actual derived adjoint representation from its
injective inclusion into the existing smooth complexified tangent adjoint
representation. Thus the compact Frobenius and Haar constructions require
no independent smoothness hypothesis on this representation.

`OriginalDerivedCartanRankOne.lean` composes the actual real derived orbit,
its complexification, the canonical derived reflection and the defining
normalized integral. For every actual real derived Cartan vector it gives
the positive-real reflection factor and its canonical ordinary value at
every parameter different from minus one. `ComplexifiedCartanReflection.lean`
identifies the real and complex canonical reflections and proves that a
complex linear factor identity on the real Cartan extends to its full
complexification. The subsequent theorem
`original_derived_cartan_rankOne_on_complex_cartan` has also passed
verification. For every vector $`Z`$ of the actual complexified derived
Cartan, its original Killing-form embedding $`J`$ satisfies

$$
Q_\alpha(s)J(Z)=
 J\left(\frac{Z+s\thinspace s_\alpha Z}{1+s}\right)\qquad(s>0).
$$

Here the root, rotation, integrated root homomorphism and reflected Cartan
are the actual ones, and the original functionals are retained under the
canonical subgroup identification. No auxiliary dual-space operator or
separately assumed weight scalar occurs.

`OrdinaryMatrixRestriction.lean` proves that finite basis comparisons of
germs determine a common punctured neighbourhood for the original
restricted operators. The existing ordered-product comparison transfers
the original meromorphic factorization to its reflection matrices there.
If this product is analytic at the parameter, its canonical meromorphic
ordinary value is the value of that reflection product. No continuity
hypothesis on arbitrary isolated values is used.
`AnalyticReflectionProduct.lean` proves analyticity of the normalized
reflection entries at their ordinary arguments, their finite ordered
products and their original linear coefficients.

`OriginalFormsFPP.lean` now proves the FPP implication from the actual
principal-series forms and their Cartan restrictions. The evaluation
Frobenius maps and original Haar pairing give the literal finite trace;
the original invariant Hermitian form gives Hermitian symmetry. The long
operator retains its full original inducing parameter. Hermitianity of
the Cartan family uses the extension vanishing on the centre, whereas
nonnegativity uses the form at the given original unitary parameter.
No equality of the two complete multiplicity operators is assumed.

`OriginalFactorizationCartan.lean` derives the ordinary reflection product
from the actual simple positive-real formula, scalar meromorphy, the
original factorization germ, and its canonical ordinary representative.
`OriginalMeromorphicFPP.lean` composes this result with the original-form
deduction. It constructs a direction taking value one on every simple
coroot, proves strict positivity on every positive coroot, and supplies
all required length-additive Cartan restrictions, including on chamber
walls. The Cartan restriction is no longer an independent premise of this
combined deduction. The canonical ordinary-value condition specifies the
ordinary original long family; it is retained explicitly and is not a
continuity assertion about freely assigned isolated values.

These deductions still require specialization of the original evaluation
maps, Haar pairing, Cartan coordinates and positive-real factors to the
same geometric group. They do not certify completion of the final
all-group assertion or Lemma 14.6.

`MeromorphicCartanRestriction.lean` proves equality of the full original
restricted linear-map germs from the positive-real reflection formula and
scalar meromorphy. Finite bases of the Cartan and the original compact
representation give one common punctured neighbourhood. It also proves
that a nonconstant affine parameter line preserves this punctured germ
equality. These are proved passages from the actual integral formula to
the original length-additive meromorphic factorization.

`OddOrthogonalProjection.lean` constructs the homomorphism
$`p(g)=\det(g)g`$ from the existing full odd-dimensional isometry group to
the existing special isometry group. It proves surjectivity, fixation of
the special isometry subgroup, and centrality of the kernel, and specializes
these conclusions to `splitOddOrthogonalGroup n`. This is the algebraic
projection for a separate full-orthogonal comparison. Its smoothness and
the comparison of the original spherical principal series have not been
proved. The algebraic projection does not complete Lemma 14.6. The
admitted full linear reduction (8.3)(a),(b) provides another route: it
already includes the full Levi and its finite central factorization.

`OddOrthogonalKernel.lean` further proves finiteness of this kernel and
retains the existing special-isometry inclusion as an identity section.
The determinant determines every kernel element and takes only the
values one and minus one there. Both declarations passed their focused
checks with only standard axioms. Smoothness and principal-series
comparison remain separate obligations.

All these focused checks completed successfully. Their printed axiom
reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
The exact commands, source hashes and immutable receipts are retained in
`lean/tmp/fpp-harish-chandra/checks.json` and its `receipts` directory.
Verification of unchanged earlier proofs is retained.
The exact retained comparison counts are recorded in
`lean/tmp/fpp-harish-chandra/verified-comparisons.json`. They count constituent
comparisons; the fixed count of complete mathematical tasks is four
verified and four remaining.
The latest retained evidence comprises forty modules and sixty-three
standard-axiom reports; unchanged proofs were not recompiled merely to
refresh those counts.

`PositiveBaseSupport.lean` proves that the positive system determines the
simple-root support; positivity of every simple root of one base in the
other base suffices. `TypeBPositiveCoroots.lean` applies this to the
prescribed positive base and proves its adjacent-difference and twice-final
simple-coroot pairings. The three declarations passed focused checks and
printed only the standard axioms. The original orthogonal factor still
requires specialization to its inherited coordinates and chamber.

`OriginalPositiveTypeBCoroots.lean` subsequently passed its focused check.
It composes the original paired matrix-Cartan comparison with the
prescribed-positive-base theorem, deriving the actual simple-coroot
pairings in the original Cartan coordinates. The root-set identification
is a consequence of the existing matrix-Cartan theorem. The original
orthogonal factor still has to be specialized to these coordinates and
the inherited positive chamber; this comparison alone does not prove
Lemma 14.6. Its single axiom report contains only standard axioms.

The all-type draft `SphericalFPP/HarishChandraFPP.lean` states
`sphericalFPP` with the original `SphericalFPP` conclusion. Its evaluation
maps and Haar pairing are chosen from the proved original construction;
the Section 13 clauses concern these fixed original maps and operators.
The combined verification remains unfinished. The actual principal-series
family and its additive structures are now fixed uniformly. The errors
in the proof's introductions and one omitted namespace have been corrected.
The latest full check reached the reduction limit after 5,000,000
heartbeats. A separate stage diagnostic reaches compact Cartan fixation
and then fails to finish the Cartan-coordinate application. Explicit
finite-dimensionality and successive extraction of its chosen maps have
not resolved that failure. No completed task is added for the draft.

An isolated diagnostic of the complete preceding statement has now reached
its deliberate final failure, establishing that the statement itself can
be checked. A further diagnostic omitting the principal-family additive
instance did not resolve the Cartan application. The current diagnostic
uses the stricter transparency setting only for that application, with
the same mathematical statement. These diagnostics are not counted as
proved theorems.

`OriginalSimpleIntegral.lean` has now passed verification. It defines the
compact operator by the actual simple principal-series intertwiner and the
original Frobenius maps, and proves its normalized compact integral from
the defining function-space kernel. The main draft uses this theorem;
the compact comparison is no longer a separate hypothesis of (13.12).

The necessary assertion of Theorem 13.10 in the main draft now concerns
an actual simple spherical subquotient with a positive
`IsHermitianHarishChandraModule` form. The proof applies the already
verified simple-subquotient theorem directly to the same quotient.
The repeated optional existential equivalence has been retained only as
`lean/tmp/fpp-harish-chandra/unfinished-NormalizedSphericalHermitian-20261122.lean`.
It is not a public assertion or a verified prerequisite.

The finite-trace deduction has also passed verification with only
Hermitian symmetry of the principal-series form. Its two declarations are
`original_principalSeries_hermitian_form_fpp` and
`original_principalSeries_hermitian_meromorphic_fpp`. The original stronger
statements and docstrings are preserved as corollaries. All four axiom
reports contain only standard axioms. The full Harish--Chandra condition
on the distinguished constituent is retained; it is not imposed on the
entire principal series.

The stronger Haar-kernel versions have subsequently passed the same focused
verification. They use only Hermitian symmetry and the explicit integral
values needed by the finite-dimensional trace argument. The previous
Hermitian-form and invariant-form statements retain their exact assertions
as corollaries. The six axiom reports contain only the standard axioms.

The four affected Section 14 mathematical records now retain their
conditional deductions with `proof: gap` and `alignment: pending`, and no
longer carry `status: proved`. Their existing locations and identifiers
are preserved. Validation of these four changed records reports zero
errors. The general design check reports fifty existing findings; none
concerns these changed records. The comprehensive knowledge check was
interrupted and is not claimed as completed. No Lean proof was changed
or rechecked during the preceding clarification of the definition; the
subsequent comparison modules described above have now been checked.
The subsequent design check retains the same fifty existing findings and
reports none in these changed comparison modules. No whole-project Lean
verification or publication is claimed.

The latest design check includes `OriginalPositiveTypeBCoroots.lean`,
`OriginalGeometricCoverIwasawa.lean` and the corrected main proof:
fifty existing findings, none in the nine changed sources.
The exact current source hashes are retained in
`lean/tmp/fpp-harish-chandra/design-check-latest.json`.

## Review of the other final Section 14 assertions

The general theta implications in `ThetaUnitarity.lean` and
`ThetaMetaplecticUnitarity.lean` quantify over families of isomorphism
classes of joint representations. Their property is `True`, and their
unitarity condition concerns the given compact and real Lie actions.
Those general implications need not be strengthened. To obtain final
assertions about the original Harish--Chandra modules, their families must
be specialized to the distinguished quotients of the actual normalized
principal series, with the inherited actions. The verified
`normalizedPrincipalSeries_simpleSubquotient_isHarishChandraModule` and
`normalized_simpleSubquotient_exists_hermitianHarishChandra` apply to those
same quotients under smooth compact inclusion and the Iwasawa decomposition.

`NormalizedDistinguishedHarishChandra.lean` already supplies the corresponding
statement for the chosen genuine distinguished constituent with its
infinitesimal character. Its proof uses the simple-subquotient theorem,
without requiring finite generation of the entire principal series.
No supplementary spherical-unitarity predicate or existential equivalence
is required for the final specialization.

The current `lemma148_original_metaplectic` does concern actual normalized
principal-series actions of the supplied symplectic double covers.
Its compact subgroups and their charted structures are still parameters;
the statement does not itself supply their compact Lie-group structures,
smooth inclusions, or Iwasawa decompositions. These geometric properties
must be supplied by the original compact and Borel constructions before
invoking the full Harish--Chandra theorem for its constituents. The existing
compact symplectic Lie-structure and aligned-Cartan comparisons are relevant
prerequisites. The new `OriginalGeometricCoverIwasawa.lean` now proves
compact Lie charts, compactness, smooth inclusion and the product
decomposition on the original covering preimages directly from the original
geometric Borel factorization. Its focused check reports only the standard
axioms. The given symplectic covers and compact/Borel subgroups still
require specialization to this original geometric situation.
This review does not change the verified conditional
metaplectic or theta deductions, and it does not add any admission.
The requested final Harish--Chandra specialization is task 7 and remains
unfinished.

## Remaining deductions

The original geometric spherical-family theorem must supply the same
Cartan, rotations, logarithm and parameter in the final FPP proof. The
Cartan and parameter comparison has now been verified as described above.
Its application with the original rotations, logarithm, and intertwiners in
one final FPP deduction remains unfinished. The
original root-rotation and root-kernel theorems now supply the verified
derived and complexified orbit formulae described above. Their simultaneous
specialization to that family remains to be completed. The principal-series
form from the accepted Theorem 13.10 must be applied to the same original
common compact realization in `OriginalMultiplicityLongForm.lean`.

`OriginalCartanOrdinaryValue.lean` has also passed verification. It proves
that the canonical ordinary meromorphic value on the original Cartan is
$`(f+zg)/(1+z)`$ for every $`z\ne-1`$, and is $`f`$ at zero. The proof uses
Mathlib's canonical meromorphic normal form and uniqueness of continuation
from the positive-real integral. It does not infer an arbitrary isolated
value from punctured agreement and introduces no continuity premise on
such an arbitrary value. Its comparison with the original normalized
operator used in the final factorization remains part of the same-family
assembly. The new ordinary matrix restriction and analyticity results
provide the necessary passage from a meromorphic factorization along a
regular parameter line, including at boundary parameters.

The final all-type deduction, the full-orthogonal complex-parameter
application of Lemma 14.6, and the affected Section 14 Harish–Chandra
applications remain unfinished. The geometrically connected algebraic
factor must be identified with the real factor obtained from the full
linear reduction (8.3)(a),(b), with its inherited character and parameter.
Alternatively one could establish the smooth original-group comparison
above. The publication statuses
must retain the existing verification correction until these deductions
are verified.


## Direct finite multiplicity deduction: latest verification

The original evaluation Frobenius identification, the actual derived-adjoint
Cartan coordinate specialization, and `original_multiplicity_meromorphic_fpp`
have passed focused verification with standard axioms. The retained inventory
is 46 comparison sources and 72 axiom reports; the fixed count is still four
verified tasks and four remaining tasks. Unchanged comparisons were not rerun.
The finite multiplicity theorem proves the ordinary Cartan restriction from
the original simple integral, meromorphy and reduced factorization, including
chamber walls. Hermitian symmetry is obtained at the zero-central extension;
nonnegativity is used at the original full parameter.

The expressly authorized Section 13 results are now recorded by the single
named admission `section13_spherical_standard_intertwiners`. Its statement
passed type checking with that custom axiom and no `sorryAx`. The statement
contains no FPP inequality, Cartan reflection formula, or root identification.
It is not counted as a proved comparison. The final proposed FPP proof is
under verification and is not yet certified.


The first complete proposed native FPP proof reached Lean's reduction
limit. A diagnostic check accepted the header, original evaluation
Frobenius identification, the Section 13 application, the actual dominance
comparison and the Harish--Chandra unitarity criterion. Its cumulative
allowance was exhausted at the Cartan coordinate application. The proof
is being checked with a larger allowance; it is not yet certified. The
finite-central-action comparison for the full orthogonal application is
also under verification and is not yet counted as proved.


The finite-central-action comparison in `SphericalFiniteCentralKernel.lean`
now passes with three standard-axiom reports. It states equality to the
identity in the actual joint action algebra, so it applies to every
original constituent. The retained inventory is 47 sources / 75 reports;
fixed task counts remain 4 verified / 4 remaining. The planned orthogonal
comparison is algebraic: use the existing surjective compact/Lie-action
comparisons and invariant-form equivalences. A separate smooth-function
quotient comparison is unnecessary for this route. The required actual
maps and normalization identifications remain to be supplied, not admitted.
