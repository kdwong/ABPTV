# Spherical FPP and ABPTV Lemma 14.6

> **23 November 2026.** The general spherical theorem and Lemma 14.6 have been verified with the Section 13 intertwiners and the stated orthogonal reduction (8.3). The rank-one Cartan comparison is proved. The checklist records the position on 22 November. [Current orthogonal proof](../nodes/RepresentationTheory.RealCoveringGroups/14_theta_correspondence/orthogonal_spherical_bound.md)

## Verification on 22 November 2026

### Individual checks within the five outstanding items

**34 of 43 verified, 9 remaining.** The checklist records the individual
steps within the five outstanding items of the original count of 85 of 90.
A conditional implication is marked verified only as the implication
specified on that line.

**General spherical bound (7 of 8).**

- [x] Identify the original positive roots and the derived Cartan parameter (`OriginalGeometricParameters.lean`).
- [x] Construct the normalized root homomorphisms and rotations for the original split linear group (`OriginalGeometricRoots.lean`).
- [x] Identify the original compact multiplicity by evaluation at the identity (`OriginalSphericalMultiplicity.lean`).
- [x] Compute the original rank-one integral on the complexified derived Cartan (`OriginalDerivedCartanRankOne.lean`).
- [x] Identify the Cartan restriction with the normalized Weyl reflection factors (`DerivedAdjointCartanFactors.lean`).
- [x] Extend the derived parameter by zero on the split centre (`OriginalCentralExtension.lean`).
- [x] Deduce the bound from the finite-dimensional long intertwining form (`OriginalMultiplicityFPP.lean`).
- [ ] Verify the general bound for the original Harish–Chandra constituent under the agreed Section 13 inputs (`HarishChandraFPP.lean`).

**Determinant-one group and its inducing data (9 of 11).**

- [x] Prove smoothness of the affine orthogonal stabilizer (`OrthogonalStabilizerSmooth.lean`).
- [x] Prove smoothness of the determinant-one stabilizer and openness of its inclusion (`SpecialOrthogonalSchemeSmooth.lean`).
- [x] Identify the affine real points with the prescribed full orthogonal group and matrix topology (`OddOrthogonalRealPoints.lean`, `OddOrthogonalRealTopology.lean`).
- [x] Identify the full special isometry group as the real points of the determinant-one scheme (`SpecialOddOrthogonalRealPoints.lean`).
- [x] Prove geometric connectedness of the determinant-one scheme (`SpecialOrthogonalSchemeConnected.lean`).
- [x] Construct the closed split torus in the Witt basis (`SpecialOddOrthogonalDiagonalTorus.lean`).
- [x] Identify the image of that torus on points with the prescribed diagonal matrices over every base algebra (`SpecialOddOrthogonalDiagonalTorus.lean`).
- [x] Prove geometric maximality of the prescribed torus (`SpecialOddOrthogonalGeometricMaximalTorus.lean`).
- [x] Identify the original compact real form and its full fixed subgroup in signature coordinates (`SphericalFPP/SplitOddOrthogonalCartanInvolution.lean`, source `f84461f6899f`).
- [ ] Identify the stabilizer of the prescribed isotropic flag as the geometric Borel.
- [ ] Identify the original inducing logarithm on that Borel.

**Projection of the original constituent (7 of 8).**

- [x] Split the odd orthogonal group by its central determinant kernel (`OddOrthogonalKernel.lean`).
- [x] Compare the stabilizers of the prescribed families of subspaces under the determinant projection (`OddOrthogonalFlagProjection.lean`).
- [x] Compare absolute coefficients on the one-dimensional flag quotients (`OddOrthogonalFlagProjection.lean`).
- [x] Identify the differential of the determinant projection in the real group charts (`OddOrthogonalLieProjection.lean`).
- [x] Descend the normalized spherical inducing character at every complex parameter (`NormalizedInducingPullback.lean`).
- [x] Compare the joint actions and unitarizability of the distinguished constituents under the finite projection, given the target constituent (`SphericalProjectionUnitarity.lean`, `SphericalCentralProjection.lean`).
- [x] Identify the original spherical unitarizability condition with Harish–Chandra unitarizability of the chosen quotient (`OriginalSphericalUnitarity.lean`).
- [ ] Apply those comparisons to the prescribed full orthogonal and special orthogonal constituents.

**Section 8 reduction and Lemma 14.6 (5 of 8).**

- [x] Identify the root subsystem of the imaginary-parameter centralizer in type $`B`$ (`ImaginaryTypeB.lean`).
- [x] Evaluate the original positive simple coroots in the paired coordinates (`OriginalPositiveTypeBCoroots.lean`).
- [x] Deduce the two coordinate inequalities in those coordinates, assuming the general spherical bound (focused conditional check of `HarishChandraTypeB.lean`).
- [x] Identify the equal-value matrix blocks in the centralizer of the diagonal exponential on the special orthogonal scheme (`SpecialOrthogonalDiagonalCentralizer.lean`).
- [x] Identify its determinant-one action on the zero summand with the full split special orthogonal factor over every real algebra (`SpecialOddOrthogonalZeroWeights.lean`).
- [ ] Match the inherited Borel, compact subgroup, and restriction of the normalized parameter on that factor.
- [ ] Apply the admitted Section 8 reduction to the original constituent and the identified factor.
- [ ] Verify Lemma 14.6 for the full odd orthogonal group at the specified complex parameter.

**Weyl comparison and Fact 0(a) (6 of 8).**

- [x] Establish the distinguished original spherical constituent at every complex inducing parameter (`OriginalComplexSphericalConstituent.lean`).
- [x] Establish half-turn membership and conjugation by the original compact inducing subgroup (`OriginalGeometricRotationSigns.lean`).
- [x] Identify signed permutations with the Weyl action in the original inducing coordinates (`TypeBSignedInducingOrbit.lean`).
- [x] Arrange the real coordinates first in decreasing order of absolute value (`RealCoordinateNormalization.lean`).
- [x] Deduce the weak absolute bound from Lemma 14.6 and signed Weyl invariance (`fact0a_of_lemma146`).
- [x] Verify original spherical Weyl invariance at all complex parameters (`OriginalGeometricWeyl.lean`).
- [ ] Transport signed Weyl invariance to the prescribed full orthogonal constituent.
- [ ] Verify Fact 0(a) for that constituent.

### Proof and verification record

The mathematical proof in [Section 14](../paper/14.md#lemma-146--an-orthogonal-bound-on-real-coordinates)
uses the determinant projection and the Section 8 reduction, followed
by the general spherical fundamental-parallelepiped theorem on the real
split special orthogonal factor. The bounds concern coordinates that
are real, and the endpoint in Fact 0(a) is weak.

Focused Lean checks accepted the following declarations with only
`propext`, `Classical.choice`, and `Quot.sound`.

| Declaration | Assertion |
| --- | --- |
| `orthogonalStabilizer_smooth` | The affine stabilizer of the symmetric Gram matrix is smooth. The proof lifts preserving matrices through square-zero ideals. |
| `exists_splitOddOrthogonal_realPoints_equiv` | The real points of the existing affine bilinear stabilizer are the full odd orthogonal group, with the literal given matrices. |
| `exists_splitOddOrthogonal_realPoints_mulHomeomorph` | The original real-point topology agrees with the matrix topology, in which the determinant is continuous. |
| `exists_splitOddOrthogonal_special_product` | The determinant projection splits the full odd orthogonal group as the product of the special isometry subgroup and its finite central kernel. |
| `exists_splitOddOrthogonal_lie_projection` | With the induced charts on the open special isometry subgroup, the determinant projection is a local diffeomorphism. |
| `specialOrthogonalStabilizer_smooth` | The determinant-one stabilizer is smooth. Its inclusion is open, since the defining ideal in the full stabilizer is generated by $`(1-\det)/2`$. |
| `exists_splitSpecialOddOrthogonal_realPoints_equiv` | The real points of the affine special stabilizer are exactly the full special isometry group with the same matrices. |
| `specialOrthogonalMatrixPointHom_injective`, `mem_range_specialOrthogonalMatrixPointHom_iff`, and `specialOrthogonalMatrixPointHom_map` | Over every algebra over the base field, the matrices of the special orthogonal points are exactly the invertible matrices preserving the form and having determinant one. This identification commutes with extension of the algebra of values. |
| `exists_splitOddOrthogonal_projection_spherical_kernel` | This kernel acts trivially in the original spherical joint action algebra when the inducing and compact subgroups contain the centre. |
| `exists_unitarizable_specialOrthogonal_compact_action` | The compact action descends through the projection with preservation of unitarizability for the same Lie algebra action. |
| `exists_sphericalInducing_descend_of_finite_kernel` | The split logarithm and normalized spherical inducing character descend to the image of the inducing subgroup, with the original positive roots and arbitrary complex parameter. |
| `exists_sphericalPrincipalSeriesUnitarizable_iff_of_finite_projection` | The original spherical constituent and the constituent of the descended series have equivalent unitarizability predicates. |
| `splitOddOrthogonal_projection_map_stabilizer` and `splitOddOrthogonal_projection_abs_coefficient` | The determinant projection preserves stabilizers of prescribed subspaces and the absolute values of matrix coefficients on their flag quotients. |
| `exists_derived_adjoint_cartan_factors` | The original rank-one integral in the actual complexified derived adjoint representation restricts to the normalized reflection factor on the embedded Cartan. |
| `orthogonalReflectionSubgroup_eq_top` | Anisotropic reflections generate the isometry group of a nondegenerate symmetric bilinear form over a field of characteristic zero. |
| `exists_specialOrthogonal_reflection_curve` | Each product of two anisotropic reflections is joined to the identity by a morphism from a principal open subscheme of the affine line. |
| `exists_original_geometric_root_rotations_with_cartan_signs` | The half-turn lies in the original Borel, and each element of the compact inducing subgroup preserves or reverses every normalized root rotation. |
| `exists_typeB_original_inducing_weyl_of_signedCoordinates` | Signed equivalent complex coordinate lists are Weyl translates under the inducing-parameter action in the paired Cartan. |
| `fact0a_of_lemma146` | The strict alternatives of Lemma 14.6 and signed Weyl invariance give the weak absolute bound for every real coordinate. |

The type $`B`$ coroot calculation has also been checked with the general
spherical bound supplied as a hypothesis. The general bound remains unverified. The original geometric Weyl comparison
at every complex parameter is verified in `OriginalGeometricWeyl.lean`
(source `3b59a838d236`, standard axioms only). The identification of the descended constituent with the prescribed
real factor and the final application of the original intertwiner
comparisons to Lemma 14.6 remain open in Lean. Fact 0(a) is verified as a
deduction from Lemma 14.6.

## Historical verification on 21 November 2026

Final joint verification succeeded on 21 November 2026. The fixed inventory
contains thirteen verified proof tasks and zero remaining tasks. All forty-four
focused source checks succeeded: forty local proof files and four project
prerequisites. The final numerical record is
`lean/tmp/lemma146/verification.json`.

## Mathematical conclusions

Let $`G`$ be a split real linear group in the paper's ordinary spherical
setting. For every real dominant original inducing parameter $`\nu`$,

$$
\langle\nu,\alpha^\vee\rangle>1
\quad\text{for some simple root }\alpha
\quad\Longrightarrow\quad
J_G(\nu)\text{ is not unitarizable}.
$$

The quantifier concerns simple coroots in the chosen dominant chamber.
The proof is uniform over all finite reduced crystallographic types,
including the exceptional types and unequal root lengths. The original
inducing-parameter space may contain central directions: the coroot map
from the derived split Cartan to that original space is retained.

For the full group $`O(n+1,n)`$, let exactly the first $`m\geq1`$ coordinates
of $`\nu\in\mathbb C^n`$ be real and suppose that
$`\nu_1\geq\cdots\geq\nu_m\geq0`$. The orthogonal conclusion is

$$
\nu_m>\tfrac12
\quad\text{or}\quad
\nu_i-\nu_{i+1}>1\text{ for some }1\leq i<m
\quad\Longrightarrow\quad
J_{O(n+1,n)}(\nu)\text{ is not unitarizable}.
$$

This is Lemma 14.6, including nonreal parameters. Unitarity also gives
the weak bound $`\nu_1\leq n-\tfrac12`$. Equality is permitted by this
necessary condition. The full orthogonal group is the existing
isometry subgroup of its real symmetric bilinear form; negating that
form leaves the group unchanged and gives the signature convention
$`O(n,n+1)`$ used in the question. The identity component is not substituted
for the full group.

The formal unitarity predicate is the existing
`SphericalPrincipalSeriesUnitarizable`, concerning the distinguished
irreducible spherical constituent of the original normalized principal
series. It is not a newly defined unitarity predicate for matrices or
for a replacement representation.

## Precisely retained admissions

The owner expressly authorized the real-parameter reduction in Section 8
and the needed standard-intertwiner results in Section 13.

| Paper result | Exact use |
| --- | --- |
| (8.3)(a)--(b) | Unitarity passes from the original complex-parameter representation to the imaginary-parameter Levi and its real semisimple factors. |
| Theorem 13.10 | Original unitarity implies the longest-element opposition condition and nonnegativity of the normalized long compact-multiplicity form. |
| (13.9) | The original long form is Hermitian at a real opposing parameter. Equation (13.6) is the corresponding reflection-matrix identity. |
| (13.12), with the reduced-word parameters of (13.3) | The original long standard operator factors into the prescribed ordered simple operators. |
| Lemma 13.13 and (13.15)(a) | At compact weights $`0,\pm2`$, the normalized simple operator has scalars $`1,(1-z)/(1+z)`$. Its original compact-picture restriction is retained. |

These facts are explicit hypotheses of the principal declarations. FPP and
Lemma 14.6 are conclusions, not admissions. Every original rank-one
comparison is required only at a nonnegative real argument. The positivity
of the relevant reduced-word coroot arguments is proved; no value of a
full adjoint intertwiner at a negative pole is specified.

The hypothesis `h8` in the orthogonal declaration is (8.3)(a)--(b)
specialized to the real type-$`B_m`$ factor. It asserts the existence of
a unitary original spherical factor with real parameter and the inherited
real coordinates. It contains no coordinate bound or FPP assertion.
The particular root factor and its coroot normalization are proved as
described below.

## Original representations and root geometry

The following comparisons were checked separately before the principal
deductions.

1. The Killing form embeds the actual complex Cartan into the existing
   compact multiplicity space
   $`\mathrm{Hom}_M(\mathfrak g_{s,\mathbb C},\mathbb C)`$.
   The embedding is injective, has its literal Killing-form values, and
   intertwines the contravariant normalizer action.
2. Centralization of the original split torus fixes its tangent Cartan;
   scalar extension gives the corresponding complex assertion. The
   underlying split-group geometry is the geometry already provided by
   `exists_original_splitLinear_root_data` and
   `exists_original_geometric_spherical_root_data`.
3. The restricted Killing identification intertwines the actual root
   and coroot reflections. Its complexification identifies the original
   real parameter representation with the actual complex Cartan.
4. Orthonormal coordinates are constructed for the pullback of the
   original multiplicity inner product. Positivity of the original form
   therefore passes to the literal Cartan matrix.
5. For an actual root triple, $`D=\tfrac12\mathrm{ad}(E-F)`$ satisfies
   $`D^2H=-\alpha(H)H_\alpha/2`$ and $`D^3H=-DH`$ on the Cartan.
   These identities and the three admitted scalars give the normalized
   factor $`(I+zs_\alpha)/(1+z)`$. The entire adjoint representation is
   not assumed petite.
6. The longest element, opposition, complementary Levi, reduced words,
   inversion roots, and positive integral coroot coefficients are
   constructed from the actual finite root system. The argument uses
   no classification by Dynkin type.
7. The constant-rank assertion concerns the restricted Cartan matrices.
   Their outside-Levi factors are invertible. No constancy of the rank
   of the full adjoint intertwiner is asserted.
8. The imaginary centralizer root set splits as the full type-$`B_m`$
   root set on the zero-imaginary coordinates and roots on the
   complementary coordinates. No centralizer root has mixed support.
   The existing `root_imaginaryParameterElement_eq_zero_iff` identifies
   this root vanishing condition with vanishing of the imaginary
   parameter on the corresponding coroot, using the actual Killing form.
9. The actual type-$`B_m`$ Cartan matrix and simple-root basis give the
   coroot pairings $`\nu_i-\nu_{i+1}`$ and $`2\nu_m`$, including rank one.
   The existing `exists_rootSetB_of_typeB_pairedRootWeights` supplies
   the coordinate-root-set certificate for the project's original
   odd-orthogonal matrix-Cartan comparison.

The general contradiction deforms in the sum of the fundamental weights
at all violated simple coroots. Opposition preserves this sum. All
outside-Levi reflection factors are invertible and tend to their Weyl
reflections. The fixed Levi factor fixes the deformation vector, whereas
the limiting long operator sends it to its negative. Constancy of
the rank of a continuous Hermitian family then contradicts initial
nonnegativity. Singular long forms at reducibility parameters are
included.

## Principal declarations and evidence

All paths below are relative to `lean/tmp/lemma146`.

| Declaration | File |
| --- | --- |
| `sphericalFPP_split_linear` | `SplitLinearFPP.lean` |
| `lemma146_original_orthogonal` | `Lemma146Original.lean` |
| `lemma146_first_real_coordinate_le` | `Lemma146Original.lean` |
| `exists_original_cartan_coordinates` | `OriginalCartanCoordinates.lean` |
| `original_cartan_rank_one_of_section13` | `OriginalCartanRankOne.lean` |
| `canonical_cartan_fpp_obstruction` | `CanonicalFPP.lean` |
| `nonneg_coroot_argument_of_reduced_product` | `ReducedWordDomain.lean` |
| `typeB_imaginary_centralizer_root_decomposition` | `ImaginaryTypeB.lean` |
| `exists_typeB_simple_coroot_pairings` | `TypeBCoroots.lean` |
| `exists_original_typeB_simple_coroot_pairings` | `OriginalTypeBCoroots.lean` |

The mathematical exposition is `draft.tex`. The initial draft and its
earlier snapshots are retained separately. The fixed thirteen-task
inventory is `tasks.json`; `checks.json` records the commands, source
digests, outcomes, and axiom reports. `Complete.lean` checks the principal
conclusions together. `audit.py` compares every current local proof
file with its completed record and produces `verification.json`.

The checks use Lean 4.33.0. The accepted paper results remain hypotheses.
All seventy axiom reports contain only the standard logical axioms
`propext`, `Classical.choice`, and `Quot.sound`. No additional axiom,
`sorryAx`, or unfinished proof occurs in the checked deductions.
The final comparison with the current source files succeeded, and the
combined verification followed every constituent check.

## Scope of the verification and project review

The initial deliverable was a formalized draft and its verification.
The owner subsequently requested updating the project status. The thirty-two
required proof modules have therefore been placed under
`lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP`.
Their mathematical statements and proofs are unchanged; the imports and
declaration-level mathematical references use their permanent locations.
The default project imports include `Lemma146Original` and
`OriginalTypeBCoroots`, and hence the general FPP theorem and every required
supporting module.

The new mathematical entries `spherical_fpp` and `orthogonal_spherical_bound`
record the exact statements and assumptions. Section 14, the admissions
record, and the offline report now classify Lemma 14.6 as
“Proved in Lean (with admitted result)”. The theorem is not added to the
admissions. The existing Theorem 14.2 deduction retains its own Fact 0
hypotheses; no further conclusion of Section 14 follows merely from this
status update.

The original completed verification is retained. After the owner questioned
repeated verification, the additional compilation of relocated files was
stopped: the mathematical statements and proofs had not changed. Twenty-five
additional successful checks are retained in
`lean/tmp/lemma146/permanent-checks.json`; no completion of a second full
verification is claimed. The comparison with the original checks verifies
that all thirty-two permanent mathematical statements and proofs agree
literally with the checked drafts after removing imports, comments, and
diagnostic commands. The changed mathematical references are checked
separately, and the results are retained in
`lean/tmp/lemma146/publication/status-update-verification.json`.
The 49 relevant status, progress, and proof-section tests passed. The offline
progress page is updated. The complete blueprint refresh retained its
previous preview because concurrent source edits prevented a stable copy;
no successful complete refresh is claimed. No commit, remote publication,
or certification of every theorem in the project is claimed.

The design review checks the original definitions, faithful root and
representation comparisons, exact hypotheses, ordinary domains,
component groups, reducibility parameters, and weak endpoints.
`scripts/lint_design.py` reports 50 findings in existing, untouched
published files; none names this draft collection or a file changed
by this work. No unrelated finding has been altered. Some harmless
unused-section-variable warnings remain in supporting declarations.

The joint verification and the comparison with all current proof sources
both succeeded. All thirteen requested proof tasks are verified, with
zero remaining tasks, relative to the precisely retained admissions above.
