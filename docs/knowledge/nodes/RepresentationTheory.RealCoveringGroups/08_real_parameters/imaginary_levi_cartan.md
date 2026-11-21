---
id: unitary_shimura.imaginary_levi_cartan
title: The Cartan Decomposition for the Imaginary-Parameter Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.imaginary_parameter_centralizer
  - unitary_shimura.central_double_cover_definition
  - unitary_shimura.algebraic_cartan_lie_comparison
  - unitary_shimura.semisimple_root_normalization
  - unitary_shimura.real_subgroup_closure
  - unitary_shimura.algebraic_adjoint_graph
  - root_data.split_cartan_lie_basis
lean:
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.DynkinComponentIdeal
    - LanglandsLean.AlgebraicGroups.RootData.DynkinComponentTransport
    - LanglandsLean.AlgebraicGroups.RootData.RootIdealGeneration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.VanishingCorootBase
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviDynkinBase
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviDynkinComponent
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneIdealImage
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneIdealSubgroup
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedIdealCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSubgroupClosureCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealMatrixRestrictionDeterminant
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RegularFunctionOfMatrixRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanDerivedIdealClosure
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviIdealClosure
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorIdentityComponent
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorCentralIsogeny
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorSimpleRoots
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviComponentCartanBase
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleRootHomComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentRootHoms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentIsogeny
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRootLengthRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviLinearFactorComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSphericalNormalization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviGeometricSphericalNormalization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSpecifiedSphericalComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorCoverComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCoverComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRotationTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedFactorSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedSphericalFactor
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCoveredCompactTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCoveredSeriesTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorConjugation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorRotationData
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviGenuineSeriesTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorConstituentUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelPositiveRoots
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviPositiveRootCoordinates
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanInvolution
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneLieHom
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviReflectionCoordinates
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCentralParameter
  declarations:
    - Langlands.RootData.exists_atom_rootSet_eq_dynkinComponent
    - Langlands.RootData.exists_unique_atom_rootSet_eq_dynkinComponent
    - Langlands.RootData.exists_dynkinComponent_rootSet_eq_of_isAtom
    - Langlands.RootData.exists_unique_atom_of_dynkinComponent_of_pairing
    - Langlands.RootData.exists_equiv_dynkinComponents_simpleIdeals_of_pairing
    - Langlands.RealCoveringGroups.center_and_derived_simpleIdeals_direct_sum
    - Langlands.RealCoveringGroups.factorIdeal_comap_direct_sum
    - Langlands.RealCoveringGroups.center_sup_iSup_map_factorCartans_eq_of_simpleIdeal_ranges
    - Langlands.RealCoveringGroups.iSup_map_cartans_eq_of_pairwise_commuting_ranges
    - Langlands.RealCoveringGroups.homLieDifferential_injective_and_range_of_factor_lift
    - Langlands.RealCoveringGroups.bijective_factorIdealAssignment_of_rootVector_membership
    - Langlands.RootData.lieIdeal_eq_of_simpleRootSet_eq
    - Langlands.RootData.lieSpan_rootSl2Subalgebras_eq_ideal
    - Langlands.RootData.lieSpan_image_rootSl2Subalgebras_eq_map_ideal
    - Langlands.RealCoveringGroups.range_sl2Hom_eq_sl2SubalgebraOfRoot
    - Langlands.RealCoveringGroups.lieSpan_range_rootHom_eq_map_ideal
    - Langlands.RealCoveringGroups.span_range_rootHom_eq_map_ideal
    - Langlands.RealCoveringGroups.closure_exp_lines_eq_exponentialSubgroup_of_span
    - Langlands.RealCoveringGroups.iSup_map_rankOne_connectedComponent_eq_exponentialSubgroup
    - Langlands.RealCoveringGroups.mem_derivedIdeal_of_lie_killingCompl_eq_zero
    - Langlands.RealCoveringGroups.mem_center_sup_derivedIdeal_of_lie_killingCompl_eq_zero
    - Langlands.RealCoveringGroups.realSubgroupClosure_differential_le_center_sup_derivedIdeal
    - Langlands.RealCoveringGroups.realSubgroupClosure_differential_eq_derivedIdeal_of_regularFunctions
    - Langlands.RealCoveringGroups.hasDerivAt_realMatrix_det_of_one
    - Langlands.RealCoveringGroups.realMatrix_det_exp_smul
    - Langlands.RealCoveringGroups.matrix_exp_mul_eq_mul_exp_of_mul_eq
    - Langlands.RealCoveringGroups.exists_evaluation_compressed_matrix_det_sub_one
    - Langlands.RealCoveringGroups.exists_matrixRestriction_of_central_eigenvector
    - Langlands.RealCoveringGroups.exists_regularFunction_of_matrixRestriction
    - Langlands.RealCoveringGroups.exists_regularFunction_vanishing_derived_of_central_mem_splitTorus
    - Langlands.RealCoveringGroups.exists_realSubgroupClosure_differential_eq_derivedIdeal_of_splitCartan
    - Langlands.RealCoveringGroups.exists_realSubgroupClosure_differential_eq_derivedIdeal_of_cartanRange
    - Langlands.RealCoveringGroups.exists_realDifferential_range_eq_comap_of_subgroup_factor
    - Langlands.RealCoveringGroups.exists_splitTorusFactor_cartan_imaginaryParameterLevi
    - Langlands.RealCoveringGroups.exists_derivedIdealClosure_imaginaryParameterLevi
    - Langlands.RealCoveringGroups.exists_derivedIdealClosure_imaginaryParameterLevi_of_cartanInvolution
    - Langlands.RealCoveringGroups.exists_lieEquiv_derivedIdeal_of_closedImmersion_differential_range
    - Langlands.RealCoveringGroups.map_realPoints_connectedComponentOfOne_eq_derivedIdealSubgroup
    - Langlands.RealCoveringGroups.exists_derivedIdealClosure_with_identityComponent_imaginaryParameterLevi
    - Langlands.RealCoveringGroups.exists_leviFactorCentralIsogeny_of_lieEquiv
    - Langlands.RealCoveringGroups.originalLevi_connectedFactor_of_centralIsogeny
    - Langlands.RealCoveringGroups.exists_originalLevi_real_connected_product_of_component_isogenies
    - Langlands.RealCoveringGroups.realGroupHom_ker_le_center_of_centralIsogeny_comp
    - Langlands.RootData.coroot_mem_span_simpleCoroots_of_mem_rootSet
    - Langlands.RootData.exists_dominant_imaginary_corootFunctional_of_ideal
    - Langlands.RootData.exists_complementaryIdeal_base
    - Langlands.RootData.exists_componentIdeal_base
    - Langlands.RealCoveringGroups.exists_lieEquiv_intertwining_simpleRootHoms
    - Langlands.RealCoveringGroups.exists_lieEquiv_extending_cartan_of_matched_simpleCoroots
    - Langlands.RealCoveringGroups.exists_derivedLevi_componentLieEquiv
    - Langlands.RealCoveringGroups.exists_derivedLeviRootHom
    - Langlands.RealCoveringGroups.exists_originalLevi_componentIsogeny
    - Langlands.RealCoveringGroups.exists_original_simpleFactor_lieEquiv_of_cartanMap
    - Langlands.RootData.rootLength_mul_eq_of_subdiagram
    - Langlands.RootData.maximal_rootLength_iff_of_subdiagram_of_exists_long
    - Langlands.RootData.isG2_ambient_of_subdiagram
    - Langlands.RootData.isG2_or_maximal_rootLength_of_ambient_isG2
    - Langlands.RootData.metaplectic_simpleRoot_iff_of_subdiagram
    - Langlands.RootData.associatedPairing_of_subdiagram
    - Langlands.RealCoveringGroups.leviFactor_doubleCover_classification
    - Langlands.RealCoveringGroups.originalLeviFactor_doubleCover_classification
    - Langlands.RealCoveringGroups.exists_originalLevi_componentIsogeny_with_cover
    - Langlands.RealCoveringGroups.exists_originalLeviFactor_realParameter
    - Langlands.RealCoveringGroups.exists_map_rotation_eq_or_reverse_of_simple
    - Langlands.RealCoveringGroups.exists_map_liftedRotation_eq_or_reverse_of_simple
    - Langlands.RealCoveringGroups.exists_leviCartan_inducing_pullback
    - Langlands.RealCoveringGroups.exists_splitLeviCartan_trivial_inducing_pullback
    - Langlands.RealCoveringGroups.exists_connectedLeviCartan_genuine_inducing_constituent
    - Langlands.RealCoveringGroups.leviCartan_genuine_and_endpoints_of_embedding
    - Langlands.RealCoveringGroups.nonempty_trivialCartanEquiv_of_splitLeviCartan_embedding
    - Langlands.RealCoveringGroups.exists_leviCartan_inducing_pullback_of_coverLift
    - Langlands.RealCoveringGroups.exists_splitLeviCartan_trivial_inducing_of_coverLift
    - Langlands.RealCoveringGroups.exists_distinguishedGenuineFactor_of_selectedLeviCartan
    - Langlands.RealCoveringGroups.exists_distinguishedSphericalFactor_of_selectedLeviCartan
    - Langlands.RealCoveringGroups.exists_sphericalCompact_extension_on_selectedCartan
    - Langlands.RealCoveringGroups.coveringPreimageContinuousMulEquiv
    - Langlands.RealCoveringGroups.exists_connectedLeviFactor_equiv_over_projection
    - Langlands.RealCoveringGroups.exists_genuineCompact_extension_on_connectedLeviFactor
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_comp_of_coveringEquiv
    - Langlands.RealCoveringGroups.normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv
    - Langlands.RealCoveringGroups.normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv_of_logarithm
    - Langlands.RealCoveringGroups.doubleCoverPullbackContinuousMulEquivOfConj
    - Langlands.RealCoveringGroups.exists_originalLeviFactor_conjugation_of_adjoint_range
    - Langlands.RealCoveringGroups.exists_originalLeviFactor_conjugation_of_simpleRoots
    - Langlands.RealCoveringGroups.normalizedPrincipalSeries_distinguished_unitarizable_iff_of_automorphism
    - Langlands.RealCoveringGroups.doubleCoverPullback_distinguished_unitarizable_iff_of_conj
    - Langlands.RealCoveringGroups.doubleCoverPullback_distinguished_unitarizable_iff_of_cartan_constituents
    - Langlands.RealCoveringGroups.doubleCoverPullback_coordinate_unitarizable_iff_of_cartan_constituents
    - Langlands.RealCoveringGroups.originalLeviFactor_exists_compactType_and_unitarizable_iff
    - Langlands.RealCoveringGroups.splitLeviFactor_coordinate_selectedCompact_and_unitarity_iff
    - Langlands.RealCoveringGroups.exists_prescribedCover_map_to_connectedLeviFactor
    - Langlands.RealCoveringGroups.leviFactorPreimageHom
    - Langlands.RealCoveringGroups.leviFactor_rotations_of_prescribedCover
    - Langlands.RealCoveringGroups.normalizedPrincipalSeries_distinguished_unitarizable_iff_spherical_of_splitEquiv
    - Langlands.RealCoveringGroups.normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
    - Langlands.RealCoveringGroups.splitLeviFactor_selectedCompact_and_unitarity_iff
    - Langlands.RealCoveringGroups.splitLeviFactor_fullCover_distinguished_unitarity_iff
    - Langlands.RealCoveringGroups.genuineLeviFactor_selectedCompact_and_unitarity_iff
    - Langlands.RealCoveringGroups.exists_normalizedRootFamily_on_borelCompactIntersection
    - Langlands.RootData.associatedFactor_cartan_square_of_simpleCoroots
    - Langlands.RealCoveringGroups.exists_linearLeviFactor_lieEquiv_and_cartan_square
    - Langlands.RealCoveringGroups.sphericalLeviFactor_mem_iff_of_cartan_square
    - Langlands.RealCoveringGroups.genuineLeviFactor_mem_iff_of_real_comparison_and_cartan_square
    - Langlands.RealCoveringGroups.sphericalComplementarySeries_eq_of_borel_normalizations
    - Langlands.RealCoveringGroups.geometricBorel_sphericalComplementarySeries_eq_of_factorizations
    - Langlands.RealCoveringGroups.original_geometric_sphericalComparison_of_specified_factorizations
    - Langlands.RealCoveringGroups.original_borel_logarithm_eq_comp_torus_logarithm
    - Langlands.RealCoveringGroups.geometricBorel_logarithm_smooth_of_factorization
    - Langlands.RealCoveringGroups.exists_splitLeviCartan_trivial_inducing_of_section
    - Langlands.RealCoveringGroups.exists_connectedLeviCartan_genuine_inducing_of_equiv
    - Langlands.RealCoveringGroups.realGroupHom_comp_rankOne_eq_of_differential
    - Langlands.RealCoveringGroups.realGroupHom_differential_of_rankOne_comp_eq
    - Langlands.RootData.exists_base_of_vanishing_coroots
    - Langlands.RealCoveringGroups.exists_derivedLevi_base_of_dominant_imaginaryPart
    - Langlands.RealCoveringGroups.exists_derivedLevi_basedRootComparison
    - Langlands.RealCoveringGroups.exists_derivedLevi_simpleIdeals_of_dominant_imaginaryPart
    - Langlands.RealCoveringGroups.exists_equiv_retainedDynkinComponents_derivedLevi_simpleIdeals
    - Langlands.RealCoveringGroups.imaginaryLeviCorootSpan
    - Langlands.RealCoveringGroups.imaginaryLeviCenterCartan
    - Langlands.RealCoveringGroups.imaginaryParameterCentralizer_toSubmodule
    - Langlands.RealCoveringGroups.borel_inf_imaginaryParameterCentralizer_toSubmodule
    - Langlands.RealCoveringGroups.mem_imaginaryLeviCenterCartan_iff
    - Langlands.RealCoveringGroups.imaginaryParameterElement_mem_imaginaryLeviCenterCartan
    - Langlands.RealCoveringGroups.imaginaryLeviCenterCartan_map_and_purelyImaginary_iff
    - Langlands.RealCoveringGroups.exists_leviComponentCorootSpan_equiv_and_parameter
    - Langlands.RealCoveringGroups.exists_matchedImaginaryLeviDynkinComponents
    - Langlands.RealCoveringGroups.root_restrict_imaginaryLeviCenterCartan_eq_zero_iff
    - Langlands.RealCoveringGroups.isCompl_imaginaryLeviCorootSpan_imaginaryLeviCenterCartan
    - Langlands.RealCoveringGroups.factorCartan_range_eq_span_simpleCoroots
    - Langlands.RealCoveringGroups.sup_iSup_factorCartan_ranges_eq_top
    - Langlands.RealCoveringGroups.im_eq_zero_on_imaginaryLeviCorootSpan
    - Langlands.RealCoveringGroups.originalLevi_center_realPart_eq_zero_and_coroot_imagPart_eq_zero
    - Langlands.RealCoveringGroups.imaginaryParameterCentralizer_center_iff
    - Langlands.RealCoveringGroups.cartanInImaginaryCentralizer
    - Langlands.RealCoveringGroups.imaginaryLeviCorootSpan_eq_comap_derived
    - Langlands.RealCoveringGroups.imaginaryParameterCentralizer_ideal_eq_bot_of_isNilpotent_ad
    - Langlands.RealCoveringGroups.exists_cartanEquiv_imaginaryParameterLevi
    - Langlands.RealCoveringGroups.exists_originalLevi_centerCartan_linearMap
    - Langlands.RealCoveringGroups.exists_originalLevi_centerCartan_linearMap_in_log_coordinates
    - Langlands.RealCoveringGroups.mem_rootSpace_iff_of_imaginaryLevi_differential
    - Langlands.RealCoveringGroups.mem_weightSpace_iff_of_imaginaryLevi_differential
    - Langlands.RealCoveringGroups.isTriangularizable_of_imaginaryLevi_differential
    - Langlands.RealCoveringGroups.exists_rootEquiv_imaginaryParameterLevi
    - Langlands.RealCoveringGroups.leviBorel_eq_cartan_sup_positiveRootSpaces
    - Langlands.RealCoveringGroups.imaginaryLevi_positiveRoots_in_cartanCoordinates
    - Langlands.RealCoveringGroups.isAddIndecomposable_imaginaryLevi_of_isAddIndecomposable
    - Langlands.RealCoveringGroups.exists_cartanInvolution_data_imaginaryParameterLevi
    - Langlands.RealCoveringGroups.exists_normalizedRankOneLieHom_imaginaryParameterLevi
    - Langlands.RealCoveringGroups.imaginaryParameterLevi_reflectedParameter_comp
    - Langlands.RealCoveringGroups.imaginaryLevi_reflectedParameter_in_cartanCoordinates
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, decomposition preceding equation (8.2)
---

# The Cartan Decomposition for the Imaginary-Parameter Levi

**Proposition.** Let $\mathfrak d$ be a split semisimple Lie algebra
over a field of characteristic zero, with a prescribed split Cartan
subalgebra and a base $\Delta$ of its root system. Each connected
component $C$ of the Dynkin diagram of $\Delta$ determines a unique
minimal nonzero ideal of $\mathfrak d$ whose root spaces contain exactly
the simple root spaces indexed by $C$. Every minimal nonzero ideal
arises in this way.

**Proof.** Let $V_C$ be the span of the roots in $C$. A simple reflection
in $C$ preserves $V_C$ by the reflection formula. Every simple
reflection outside $C$ fixes $V_C$ pointwise, because the corresponding
Cartan pairings vanish. Thus $V_C$ is invariant under all root
reflections. Under the order isomorphism between invariant root
subspaces and Lie ideals, it determines an ideal $I_C$. The simple
roots whose spaces lie in $I_C$ are exactly the simple roots in $C$ by
linear independence of $\Delta$. If a nonzero ideal $J$ is contained
in $I_C$, its root set is nonempty and invariant under reflections. It
contains a simple root, since every root is Weyl-conjugate to a simple
root. If the root space of $\alpha$ lies in $J$, so does the coroot
$\alpha^\vee$, by the bracket with the negative root space. For each
adjacent $\beta$, bracketing $\alpha^\vee$ with the root space of
$\beta$ shows that this root space lies in $J$. It follows along paths
in $C$ that $J$ contains all simple root spaces in $C$. The order
isomorphism now gives $J=I_C$. Two minimal nonzero ideals with a
simple root space in common have a nonzero intersection and hence
coincide. Finally, any minimal nonzero ideal contains a simple root
space by the reflection argument. It therefore coincides with the
ideal attached to the component of that root. $\square$

**Corollary.** Suppose a set of ambient simple roots is in bijection
with a base of a split semisimple Lie algebra, and the bijection
preserves all Cartan pairings. Then every connected component of the
induced diagram on that set determines a unique simple ideal whose
simple root spaces are exactly those indexed by the component.

**Proof.** The bijection and its inverse preserve adjacency, since
adjacency is the nonvanishing of an off-diagonal Cartan pairing. They
therefore preserve the equivalence relations generated by adjacency.
Apply the preceding proposition to the corresponding component of
the base. $\square$

**Lemma.** Two ideals of a split semisimple Lie algebra that contain
the same simple root spaces are equal.

**Proof.** The root set of each ideal is invariant under all root
reflections. Every root is Weyl-conjugate to a simple root, so the
two ideals have the same root set. Their root spans coincide and the
order isomorphism with invariant root subspaces gives equality.
$\square$

**Lemma.** Let $I$ be an ideal of a split semisimple Lie algebra
$\mathfrak d$. For each root whose root space lies in $I$, take the
rank-one Lie subalgebra generated by the root space and its opposite.
These subalgebras generate $I$. Under any Lie algebra homomorphism
$f\colon\mathfrak d\to\mathfrak g$, their images generate $f(I)$.

**Proof.** The decomposition of $I$ into its Cartan weight spaces
expresses it as the linear sum of those rank-one subalgebras. Their
Lie span is contained in $I$ and contains their linear sum. Apply $f$
and use preservation of Lie spans under Lie algebra homomorphisms.
$\square$

**Lemma.** Let $\alpha$ be a root of the split semisimple Lie algebra
$\mathfrak d$ over $\mathbb R$. Let $\phi_\alpha\colon
\mathfrak{sl}_2(\mathbb R)\to\mathfrak d$ be a nonzero Lie homomorphism
sending the upper and lower elementary matrices into the $\alpha$
and $-\alpha$ root spaces, respectively. Its image is the rank-one
Lie subalgebra for $\alpha$. Consequently, for an ideal $I$ of
$\mathfrak d$ and a Lie homomorphism $f\colon\mathfrak d\to\mathfrak g$,
the images of $f\circ\phi_\alpha$ for the roots of $I$ span $f(I)$ as a
real vector space and hence generate it as a Lie algebra.

**Proof.** The image triple is nonzero, and its upper and lower members
span the two one-dimensional root spaces. Its diagonal member is their
bracket. These three members span the image because the standard
$\mathfrak{sl}_2$ triple is a basis. The preceding lemma identifies
the linear span and the Lie subalgebra generated by their images under $f$. $\square$

**Proposition.** Let $G$ be a finite-dimensional real Lie group with
Lie algebra $\mathfrak g$. Let $I$ be an ideal of a split semisimple
real Lie algebra with prescribed split Cartan subalgebra, and let
$f$ be a Lie homomorphism from that Lie algebra to $\mathfrak g$.
Suppose that for each root $\alpha$ of $I$, a smooth group homomorphism
$p_\alpha\colon K\to G$ from a finite-dimensional real Lie group
has differential image equal to the image of $f\circ\phi_\alpha$,
where $\phi_\alpha$ is as in the preceding lemma. Then the subgroups
$p_\alpha(K^\circ)$ generate the connected immersed subgroup of
$G$ with Lie algebra $f(I)$.

**Proof.** More generally, let $V$ be a subset spanning a Lie
subalgebra $S$ of $\mathfrak g$ as a real vector space. Choose a
basis of $S$ in $V$, and lift it to the Lie algebra of the connected
immersed integration of $S$. The product of the one-parameter
subgroups of the lifted basis has invertible differential at the
origin. Its image contains an identity neighborhood, so the
subgroup generated by the lifted one-parameter subgroups is open.
Connectedness implies that it is the entire integration.
Mapping to $G$, the exponentials of the lines in $V$ therefore
generate the connected immersed subgroup of $S$.

Apply this with $S=f(I)$ and with $V$ the union of the differential
images of the $p_\alpha$. The preceding lemma gives the span
condition. For each $\alpha$, naturality of the exponential
identifies $p_\alpha(K^\circ)$ with the subgroup generated by
exponentials of its differential image. The claim follows.
$\square$

**Proposition.** Let $\Delta$ be a base of a finite real root system,
and let $f$ be a real linear functional on its coroot space with
$f(\alpha^\vee)\geq 0$ for each $\alpha\in\Delta$. Suppose a root
pairing is identified through injective linear maps on the root and
coroot spaces with the ambient roots $\beta$ satisfying
$f(\beta^\vee)=0$ and their corresponding coroots. Then the roots
corresponding to $\{\alpha\in\Delta:f(\alpha^\vee)=0\}$ form a base of
that root pairing.

**Proof.** The coroot of each retained root lies in the span of the
retained simple coroots, by dominance and the signed nonnegative
integral expansion in the simple coroots. The polarization isomorphism
carries each ambient root to a nonzero scalar multiple of its coroot,
so each retained root lies in the span of the retained simple roots.
By uniqueness of the ambient coordinates, all coefficients outside the
retained simple roots vanish in the integral root expansion. The same
argument applies to the integral coroot expansion. Transport these
expansions and linear independence through the two injective maps.
$\square$

For the actual derived Levi, the inclusion of the derived Cartan into
the ambient split Cartan identifies the retained coroots. The projection
of the Levi Cartan onto its derived summand gives the corresponding
inclusion on the dual spaces, because each Levi root vanishes on the
center. Under the normalized rank-one comparison these are the two
embeddings of the preceding proposition. Hence the retained ambient
simple roots give a base of the derived Levi root system, and evaluation
of roots on coroots preserves all Cartan pairings.
The Cartan-pairing corollary gives a bijection from the finite set of
connected components of the retained ambient diagram to the simple
ideals of the actual derived Levi algebra.

**Proposition.** Let $d:\mathfrak l\hookrightarrow\mathfrak g$ be the
Levi inclusion on Lie algebras, and let $\Phi_\alpha$ be the prescribed
rank-one Lie homomorphism for a retained simple root $\alpha$. Write
$E=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$.
For each simple ideal $I$ of $[\mathfrak l,\mathfrak l]$,
the vector $\Phi_\alpha(E)$ belongs to $d(I)$ if and only if $I$
corresponds to the component containing $\alpha$.

**Proof.** The retained root homomorphism lifts to the derived Levi.
Its positive vector lies in the root space corresponding to $\alpha$
under the based root comparison. Thus the lift lies in the simple
ideal indexed by the component containing $\alpha$. Injectivity of
$d$ makes it the unique preimage of $\Phi_\alpha(E)$. It is nonzero
because a nonzero homomorphism from $\mathfrak{sl}_2(\mathbb R)$ is
injective. Distinct simple ideals have trivial
intersection, so an ideal containing that lift must be the indexed
ideal. $\square$

Let \(\mathfrak g\) be a finite-dimensional real semisimple Lie algebra
with split Cartan subalgebra \(\mathfrak a\). For a complex-valued parameter
\(\nu\) on \(\mathfrak a\), let \(\mathfrak l\) denote the Lie centralizer of
the Killing-form dual of \(\operatorname{Im}\nu\). Let \(\Delta_0\) be the set
of roots \(\alpha\) for which \(\operatorname{Im}\nu(\alpha^\vee)=0\). Put
\[
\mathfrak a_0=\operatorname{span}_{\mathbb R}\{\alpha^\vee:\alpha\in\Delta_0\},
\qquad
\mathfrak z_0=\bigcap_{\alpha\in\Delta_0}\ker\alpha.
\]

**Proposition.** The Lie centralizer \(\mathfrak l\) is the sum of
\(\mathfrak a\) and the root spaces for \(\Delta_0\). Its center is
\(\mathfrak z_0\), and \(\mathfrak a\cap[\mathfrak l,\mathfrak l]=\mathfrak a_0\).
Moreover,
\(\mathfrak a=\mathfrak a_0\oplus\mathfrak z_0\), and the restriction of
\(\nu\) to \(\mathfrak a_0\) is real.

**Proof.** The Cartan preserves the Lie centralizer by the Jacobi identity.
Decompose the centralizer into its intersections with the Cartan weight
spaces. The zero weight space is \(\mathfrak a\), which is contained in the
centralizer. A nonzero weight space contributes exactly when its root lies
in \(\Delta_0\), by the
[[node:unitary_shimura.imaginary_parameter_centralizer|root-space criterion]].
An element of the center normalizes \(\mathfrak a\) and hence belongs to
\(\mathfrak a\), since a Cartan subalgebra is self-normalizing. An element of
\(\mathfrak a\) commutes with these root spaces precisely when each
corresponding root evaluates to zero on that element.

The restriction of the Killing form to the split Cartan is positive
definite. Indeed, its value on \((H,H)\) is the sum of the squares of the
root evaluations on \(H\), and the restriction is nondegenerate. The
Killing pairing with \(\alpha^\vee\) is a nonzero scalar multiple of
\(\alpha\), so \(\mathfrak z_0\) is the orthogonal complement of
\(\mathfrak a_0\). The direct sum follows from positive definiteness.
The imaginary part of \(\nu\) vanishes on the generators of
\(\mathfrak a_0\) and hence on the span.

For each root in \(\Delta_0\), the positive and negative root vectors of
an \(\mathfrak{sl}_2\)-triple lie in \(\mathfrak l\). Their bracket is the
coroot, so \(\mathfrak a_0\subseteq[\mathfrak l,\mathfrak l]\). Conversely,
invariance of the ambient Killing form implies that
\([\mathfrak l,\mathfrak l]\) is orthogonal to the center of \(\mathfrak l\).
Within \(\mathfrak a\), the orthogonal complement of \(\mathfrak z_0\) is
\(\mathfrak a_0\). This proves the equality. \(\square\)


**Proposition.** Let $H\in\mathfrak a$ be regular and let $\mathfrak b$
be the Borel Lie algebra given by $H$. Then $\mathfrak b\cap\mathfrak l$
is the sum of $\mathfrak a$ and the root spaces for the roots
$\alpha\in\Delta_0$ satisfying $\alpha(H)>0$.

**Proof.** The two subalgebras are stable under $\mathfrak a$, so their
intersection is the sum of its intersections with the Cartan weight
spaces. Its weight-zero space is $\mathfrak a$. For a nonzero root
$\alpha$, the root space belongs to $\mathfrak b$ if $\alpha(H)>0$.
If $\alpha(H)<0$, independence of the Cartan weight spaces makes
its intersection with $\mathfrak b$ zero. The root space lies in
$\mathfrak l$ exactly when $\alpha\in\Delta_0$. The sum of the
indicated weight spaces gives the asserted intersection. $\square$

**Proposition.** Let \(\mathfrak i\) be an ideal of \(\mathfrak l\).
If \(\operatorname{ad}_{\mathfrak g}(x)\) is nilpotent for every
\(x\in\mathfrak i\), then \(\mathfrak i=0\).

**Proof.** For \(H\in\mathfrak i\cap\mathfrak a\), nilpotence gives
\(\operatorname{tr}(\operatorname{ad}_{\mathfrak g}(H)^2)=0\).
By positive definiteness of the Killing form on \(\mathfrak a\), one has
\(H=0\).

The ideal \(\mathfrak i\) is invariant under \(\mathfrak a\), so it is
the sum of its intersections with the weight spaces. Suppose that
\(0\ne x\in\mathfrak i\cap\mathfrak g_\alpha\) for a nonzero root
\(\alpha\). Then \(\alpha\in\Delta_0\), so the opposite root space
\(\mathfrak g_{-\alpha}\) is contained in \(\mathfrak l\). The ambient
Killing form pairs opposite root spaces nondegenerately. Hence there is
\(y\in\mathfrak g_{-\alpha}\) with \(\kappa(x,y)\ne0\), where \(\kappa\)
denotes that form. The bracket \([x,y]\) equals \(\kappa(x,y)H_\alpha\),
where \(H_\alpha\in\mathfrak a\) is the Killing-form dual of \(\alpha\).
This gives a nonzero element of \(\mathfrak i\cap\mathfrak a\), a
contradiction. Every weight-space intersection is therefore zero.
\(\square\)

**Proposition.** Let $\mathfrak j$ be a real Lie algebra and let
$d\colon\mathfrak j\to\mathfrak g$ be an injective Lie algebra homomorphism
with image $\mathfrak l$. Then $\mathfrak c=d^{-1}(\mathfrak a)$ is a
Cartan subalgebra of $\mathfrak j$, and $d$ restricts to an isomorphism
$e\colon\mathfrak c\to\mathfrak a$. The adjoint action of every element
of $\mathfrak c$ is triangularizable over $\mathbb R$. The assignment
$\alpha\mapsto\alpha\circ e$ is a bijection from $\Delta_0$ onto the roots
of $(\mathfrak j,\mathfrak c)$. Under $d$, the corresponding ordinary and
generalized root spaces agree. If $H\in\mathfrak a$ is regular, each
ambient simple root in $\Delta_0$ for $H$ is simple for $e^{-1}(H)$ in
$\mathfrak j$.

**Proof.** Since $\mathfrak a\subseteq\mathfrak l$, the restriction of
$d$ to $\mathfrak c$ is an isomorphism onto $\mathfrak a$. An element of
$\mathfrak j$ normalizing $\mathfrak c$ maps under $d$ to an element
normalizing $\mathfrak a$, hence belongs to $\mathfrak c$. Thus
$\mathfrak c$ is an abelian self-normalizing subalgebra. For every
$Y\in\mathfrak c$ and $\lambda\in\mathbb R$, the map $d$ intertwines
$\operatorname{ad}_{\mathfrak j}(Y)-\lambda I$ with
$\operatorname{ad}_{\mathfrak g}(eY)-\lambda I$ and therefore intertwines
all their powers. Injectivity identifies the corresponding kernels
with the intersections of the ambient kernels with $\mathfrak l$.
Triangularizability follows by restriction of the ambient adjoint action
to the invariant subspace $\mathfrak l$. By the root-space criterion,
the nonzero roots with nonzero intersection are precisely $\Delta_0$.
This gives the bijection and the asserted root-space identifications.
Positivity is preserved under pullback by $e$. A decomposition of a
retained ambient simple root into two positive roots of $\mathfrak j$
would therefore give a decomposition into two positive ambient roots,
contrary to simplicity. $\square$

**Corollary.** Let $\mathfrak b\subseteq\mathfrak g$ be the split Borel
Lie algebra determined by a regular element $H\in\mathfrak a$.
Under the preceding isomorphism onto $\mathfrak l$, the inverse
image of $\mathfrak b\cap\mathfrak l$ is the sum of $\mathfrak c$
and the root spaces for the roots of $(\mathfrak j,\mathfrak c)$
that are positive on $e^{-1}(H)$.

**Proof.** The images of these summands under $d$ are $\mathfrak a$
and the positive ambient root spaces retained in $\mathfrak l$.
Their sum is $\mathfrak b\cap\mathfrak l$ by the Borel intersection
calculation. Since $d$ is injective, this determines the inverse
image. $\square$

**Corollary.** Let $c\colon\mathfrak a\to A$ be an isomorphism of real
vector spaces and give $\mathfrak c$ the coordinates $c\circ e$.
The positive Levi roots in these coordinates form the same set of
linear forms on $A$ as the positive ambient roots in $\Delta_0$.
Consequently their half-sums agree in these coordinates.

**Proof.** The root corresponding to $\alpha\in\Delta_0$ is
$\alpha\circ e$, and it is positive on $e^{-1}(H)$ precisely when
$\alpha(H)>0$. Its expression on $A$ is $\alpha\circ c^{-1}$.
The root bijection therefore identifies the two sets. $\square$

**Proposition.** In the preceding notation, let $\vartheta$ be a Cartan
involution of $\mathfrak g$ acting by $-1$ on $\mathfrak a$. Then
$d$ transports its restriction to an involution $\vartheta_{\mathfrak j}$
of $\mathfrak j$. The solvable radical of $\mathfrak j$ is central.
The form $(X,Y)\mapsto-\kappa_{\mathfrak d}(X,\vartheta_{\mathfrak j}Y)$
is positive definite, where $\mathfrak d=[\mathfrak j,\mathfrak j]$ and
$\kappa_{\mathfrak d}$ is the Killing form of $\mathfrak d$.

**Proof.** Since $\vartheta$ negates the Killing-form dual of
$\operatorname{Im}\nu$, it preserves its centralizer. Restriction and
transport through $d$ give the asserted involution. The positive definite
inner product $q(X,Y)=-\kappa_{\mathfrak g}(dX,\vartheta dY)$ satisfies
$q([X,Y],Z)=q(Y,[-\vartheta_{\mathfrak j}X,Z])$ by Killing invariance.
Consequently the adjoint of $\operatorname{ad}X$ on $\mathfrak d$ is
$-\operatorname{ad}(\vartheta_{\mathfrak j}X)$. If $X\in\mathfrak d$
centralizes $\mathfrak d$, then $\vartheta_{\mathfrak j}X$ also
centralizes $\mathfrak d$, and
$q([X,Y],[X,Y])=q(Y,[-\vartheta_{\mathfrak j}X,[X,Y]])=0$
for every $Y\in\mathfrak j$. Thus $X$ is central in $\mathfrak j$.
For $Y,Z\in\mathfrak j$, the adjoint identity gives $q([Y,Z],X)=0$.
Hence $X$ is orthogonal to $\mathfrak d$ and is zero. For nonzero
$X\in\mathfrak d$, the trace of $\operatorname{ad}X$ times its adjoint
on $\mathfrak d$ is therefore strictly positive. This trace is
$-\kappa_{\mathfrak d}(X,\vartheta_{\mathfrak j}X)$.
The derived algebra is semisimple by the Killing criterion.
The solvable radical of $\mathfrak j$ has zero intersection with
$\mathfrak d$, since that intersection is a solvable ideal of
$\mathfrak d$. Every bracket with the radical lies in that intersection.
Thus the radical is central. $\square$

**Proposition.** For $\alpha\in\Delta_0$, suppose
$\phi\colon\mathfrak{sl}_2(\mathbb R)\to\mathfrak g$ is a nonzero Lie
homomorphism whose upper triangular generator maps to the $\alpha$ root
space, and which intertwines negative transpose with $\vartheta$.
Then $\phi=d\circ\psi$ for a unique Lie homomorphism
$\psi\colon\mathfrak{sl}_2(\mathbb R)\to\mathfrak j$.
The diagonal matrix $\operatorname{diag}(1,-1)$ maps under $\psi$ to
the intrinsic coroot of the restriction of $\alpha\circ e$ to
$\mathfrak c\cap\mathfrak d$. Under $d$ this coroot maps to $\alpha^\vee$.

**Proof.** The upper and lower generators map to opposite root spaces
for $\alpha$ and $-\alpha$, which lie in $\mathfrak l$. Their bracket is
the image of the diagonal generator. This proves existence by restriction
and uniqueness by injectivity. The three generators are themselves
brackets, so $\psi$ has image in $\mathfrak d$. The transported weight
and involution identities make $\psi$ a normalized rank-one homomorphism
for the corresponding root of $\mathfrak d$. The intrinsic
[[node:unitary_shimura.semisimple_root_normalization|coroot normalization]]
identifies its diagonal element with the derived coroot. Applying the
same normalization to $\phi$ gives the asserted image in $\mathfrak g$.
$\square$

**Corollary.** Let $H_\alpha\in\mathfrak a$ and $H_\beta\in\mathfrak c$
be the corresponding coroots in the preceding proposition, and put
$\beta=\alpha\circ e$. For every complex-valued parameter $\xi$ on
$\mathfrak a$, one has
$$
(\xi-\xi(H_\alpha)\alpha)\circ e
=(\xi\circ e)-(\xi\circ e)(H_\beta)\beta ,
$$
where the real roots are viewed as complex-valued real-linear forms.

**Proof.** The preceding proposition gives $e(H_\beta)=H_\alpha$.
Substitute this equality and $\beta=\alpha\circ e$ in the two sides.
$\square$

**Corollary.** In the common inducing coordinates $c$ and $c\circ e$,
the Levi reflection determined by the restricted rank-one
homomorphism equals the ambient reflection for the corresponding root.

**Proof.** In these coordinates the Levi diagonal generator and
ambient coroot have the same image. The two root forms both equal
$\alpha\circ c^{-1}$. Substitution in the reflection formula proves
the assertion. $\square$

**Corollary.** Suppose that the imaginary part of $\nu$ is dominant and
$\nu=w(-\overline\nu)$ for some Weyl element $w$. Then the restriction of
$\nu$ to the central Cartan of its imaginary-parameter Levi is purely
imaginary, and its restriction to the span of the Levi coroots is real.

**Proof.** The stabilizer of the dominant imaginary part is generated by
the simple reflections whose coroots it annihilates. The roots of these
reflections vanish on the central Cartan, so every generator fixes it
pointwise. The relation with $-\overline\nu$ therefore gives
$\nu(x)=-\overline{\nu(x)}$ on that Cartan. The imaginary part vanishes
on each retained coroot by definition, hence on their real span.
$\square$

**Corollary.** Let $G$ be a smooth affine real algebraic group with
reductive real Lie algebra $\mathfrak l$, center $\mathfrak z$, and
derived algebra $\mathfrak d$. Let $I$ be an ideal of $\mathfrak d$
and $Q$ the Zariski closure in $G$ of the connected immersed subgroup
with Lie algebra $I$. The differential image of $Q$ lies in
$\mathfrak z+I$. Its intersection with $\mathfrak d$ is $I$.

**Proof.** The Killing orthogonal complement $J$ of $I$ is a
complementary ideal of $\mathfrak d$. The brackets between $I$
and $J$ vanish, because they lie in the intersection. By the
[[node:unitary_shimura.real_subgroup_closure|adjoint comparison for the Zariski closure]],
the differential image of $Q$ centralizes $J$. Write any vector
in this image as $z+x+y$ with $z\in\mathfrak z$, $x\in I$, and
$y\in J$. Then $y$ commutes with both $I$ and $J$. It is central
in the semisimple algebra $\mathfrak d$, hence zero. This proves
the upper inclusion. The immersed inclusion factors smoothly
through $Q(\mathbb R)$ and its differential image is $I$, which
gives the reverse inclusion on $\mathfrak d$. $\square$

**Corollary.** Under the hypotheses of the preceding corollary,
suppose there is a family of regular functions on $G$ vanishing on
the connected immersed subgroup with Lie algebra $I$, such that the
common kernel of their differentials at the identity intersects
$\mathfrak z$ trivially. Then the differential image of $Q$ equals $I$.

**Proof.** The pullback of every such function to $Q$ vanishes.
Consequently its differential annihilates the differential image of
$Q$, and hence also $I$. For each vector in that image, write the
vector as $z+x$ with $z\in\mathfrak z$ and $x\in I$. All the
differentials annihilate $z$, so the separation hypothesis gives
$z=0$. The reverse inclusion is the differential of the factorization
of the immersed subgroup through $Q(\mathbb R)$. $\square$

**Lemma.** Let $d\colon\mathfrak l\to\mathfrak{gl}(V)$ be a
finite-dimensional real representation, and let $Z$ be a central
element of $\mathfrak l$ such that $d(Z)$ has a nonzero real eigenvalue
$a$. Its $a$-eigenspace $W$ is invariant under $d(\mathfrak l)$.
The trace of the restricted action vanishes on
$[\mathfrak l,\mathfrak l]$ and takes the value $a\dim W$ at $Z$.

**Proof.** Each $d(X)$ commutes with $d(Z)$ and hence preserves
$W$. The restricted action is a Lie homomorphism, so its trace
annihilates brackets. The action of $Z$ on $W$ is multiplication
by $a$, giving the asserted nonzero trace. $\square$

**Lemma.** For a real matrix curve through the identity, the
derivative of the determinant is the trace of the derivative of
the curve. In particular,
$\det(\exp(tA))=\exp(t\operatorname{tr}A)$ for every real square
matrix $A$ and every $t\in\mathbb R$.

**Proof.** In the determinant expansion by rows, differentiating
at the identity replaces one row at a time, and the sum of the
resulting determinants is the trace. The determinant of
$\exp(tA)$ is a one-parameter multiplicative function with this
derivative at zero, which proves the formula. $\square$

**Lemma.** Let $r$ be a real algebraic matrix representation, let
$U$ and $P$ be fixed real matrices with $PU=1$, and suppose $U$
includes the coordinates of a subspace of the representation
space. Then $g\mapsto\det(Pr(g)U)-1$ is a regular function.
If $AU=UB$ for two square real matrices of the respective sizes,
then $\exp(A)U=U\exp(B)$.

**Proof.** The entries of $r$ are regular functions, and matrix
multiplication by fixed matrices and the determinant are polynomial
in those entries. For the exponential assertion, induction gives
$A^kU=UB^k$ for every nonnegative integer $k$. Summing the two
convergent exponential series gives the identity. $\square$

**Proposition.** Let $G$ be a smooth affine real algebraic group
with Lie algebra $\mathfrak l$, and let $r$ be an algebraic matrix
representation of $G$. Suppose $d$ is its differential and there
are matrices $P$ and $U$ with $PU=1$ and a Lie homomorphism $D$
satisfying $d(X)U=UD(X)$ for every $X\in\mathfrak l$. If
$\operatorname{tr}D$ vanishes on $[\mathfrak l,\mathfrak l]$ and
$\operatorname{tr}D(Z)\ne0$, there is a regular function vanishing
on the connected immersed derived subgroup with nonzero differential
on $Z$ at the identity.

**Proof.** Take $g\mapsto\det(Pr(g)U)-1$. By naturality of the
exponential and the preceding intertwining identity, each derived
exponential preserves the subspace given by $U$ and induces an
endomorphism of determinant one there. This property is preserved
under products and inverses. On the exponential line generated by
$Z$, the function is $t\mapsto\exp(t\operatorname{tr}D(Z))-1$.
Its derivative at zero is $\operatorname{tr}D(Z)\ne0$. $\square$

**Proposition.** Let $G$ be a smooth affine real algebraic group
whose real Lie algebra $\mathfrak l$ is reductive, and suppose the
differential image of a split torus homomorphism into $G$ contains
the center of $\mathfrak l$. For each ideal $I$ of the derived
Lie algebra, the Zariski closure of the connected immersed subgroup
with Lie algebra $I$ is a smooth geometrically connected closed
subgroup of $G$ with differential image $I$. The hypothesis on the
center holds, in particular, when the torus differential image is a
Cartan subalgebra.

**Proof.** Let $Z$ be a nonzero central tangent vector. Choose a
faithful algebraic matrix representation and restrict it to the split
torus. The split torus acts through real weight spaces. Consequently,
the differential action of $Z$ is diagonalizable over $\mathbb R$
and is nonzero, by injectivity of the differential. Choose an
eigenspace for a nonzero eigenvalue. By the preceding results, the
restricted action has trace zero on the derived Lie algebra and
nonzero trace on $Z$. Its determinant, formed by inclusion and
projection in the chosen coordinates and then reduced by one,
is a regular function vanishing on the connected immersed derived
subgroup. Its differential is nonzero on $Z$. These functions
therefore separate the center and vanish on the connected immersed
subgroup with Lie algebra $I$. Apply the preceding closure criterion.
The final assertion follows because the center lies in every Cartan
subalgebra. $\square$

**Corollary.** Let $L$ be the algebraic centralizer of the
exponential of the imaginary-parameter element. Assume the original
split torus has differential image the ambient split Cartan and
the Lie algebra of $L(\mathbb R)$ is reductive. For every ideal $I$
of the derived algebra of $L(\mathbb R)$, the Zariski closure in $L$
of the connected immersed subgroup with Lie algebra $I$ is smooth
and geometrically connected, and its differential image in
$\operatorname{Lie}(L(\mathbb R))$ is $I$.

**Proof.** The original split torus factors through $L$ because it
centralizes the exponential of the imaginary-parameter element.
The factorization preserves multiplication and the identity by
cancellation of the closed inclusion. The differential of that
inclusion is injective, so the differential image of the torus
in $L$ is the inverse image of the original Cartan. The Cartan
comparison identifies this inverse image with a Cartan subalgebra
of $\operatorname{Lie}(L(\mathbb R))$. Apply the split-Cartan
closure theorem to $I$. $\square$

**Corollary.** In the preceding corollary, the reductivity
hypothesis on $\operatorname{Lie}(L(\mathbb R))$ follows from an
ambient Cartan involution acting as negation on the ambient split
Cartan. If $Q$ is the resulting closure for an ideal $I$, the
differential of its inclusion induces an isomorphism
$\operatorname{Lie}(Q(\mathbb R))\simeq I$.

**Proof.** Restriction of the ambient Cartan involution gives
central solvable radical for the Levi Lie algebra. Apply the
preceding corollary. The differential of the closed immersion
is injective and its image is the image of $I$ under the
inclusion of the derived Lie algebra. Comparing these two
injective maps with the same image gives the claimed isomorphism.
$\square$

**Corollary.** In the preceding corollary, the inclusion
$Q(\mathbb R)\to L(\mathbb R)$ maps the identity component of
$Q(\mathbb R)$ onto the connected immersed subgroup of
$L(\mathbb R)$ with Lie algebra $I$.

**Proof.** The exponential map is a local diffeomorphism at zero,
so the identity component of $Q(\mathbb R)$ is generated by its
one-parameter subgroups. Naturality of the exponential identifies
the image of each such one-parameter subgroup with the one
generated by its differential image. The differential image
of the inclusion is $I$. Hence the image of the identity component
is the subgroup generated by $\exp(I)$. $\square$

**Corollary.** In the preceding corollary, let $H$ be a smooth
geometrically connected affine real algebraic group that is
algebraically simply connected. Every Lie algebra isomorphism
$e:\operatorname{Lie}(H(\mathbb R))\to I$ gives an étale central
isogeny $H\to Q$. Its composite with $Q\to L$ has differential
equal to $e$ followed by the inclusion of $I$, and its image
on the identity component of $H(\mathbb R)$ is the subgroup
generated by $\exp(I)$.

**Proof.** The differential of $Q\to L$ identifies its Lie algebra
with $I$. Since $I$ is an ideal in the semisimple derived algebra,
it has zero center. Apply the algebraic graph construction to $e$
followed by the inverse of this identification. The chain rule
gives the stated differential for the composite. Naturality of
the exponential and generation by one-parameter subgroups give
the assertion about the real identity component. $\square$

**Proposition.** Let $\mathfrak d$ be a split semisimple real Lie
algebra with split Cartan $\mathfrak a$ and simple roots $\Delta$.
For an ideal $I$ let $\Phi_I$ be the roots whose root spaces are
contained in $I$. Then the roots of $(I,\mathfrak a\cap I)$
identify with $\Phi_I$. Their base is $\Delta\cap\Phi_I$, and their
Cartan matrix is the corresponding submatrix of the ambient Cartan
matrix. In particular, for the simple ideal attached to a connected
component of $\Delta$, this submatrix is the Cartan matrix of that
component.

**Proof.** Decompose $\mathfrak d$ as the sum of $I$ and its
complementary ideal, and decompose $\mathfrak a$ by intersection
with the two ideals. The roots of $I$ extend by zero on the second
Cartan summand. Conversely, each root in $\Phi_I$ restricts to a
nonzero root of $I$ because its coroot lies in $I$ and the
root evaluates to $2$ on its coroot. The inclusion preserves root
spaces and coroots, so it preserves the root-coroot pairings.

Every coroot of $\Phi_I$ belongs to the real span of the coroots
of $\Delta\cap\Phi_I$. To see this, use induction by reflection
in ambient simple roots. Reflection in a simple root in $\Phi_I$
subtracts a multiple of its coroot. Reflection in any other
simple root fixes the coroot because the two ideals commute.
The linear functional taking value zero on the simple coroots
in $I$ and value one on the other simple coroots is therefore
zero on every coroot of $\Phi_I$. Conversely, dominance implies
that every coroot on which the functional vanishes lies in
the span of the selected simple coroots and hence belongs to $I$.
A root whose coroot belongs to $I$ belongs to $\Phi_I$, by
its evaluation on that coroot. The base theorem for vanishing
coroots now gives $\Delta\cap\Phi_I$ as the intrinsic base.
The component assertion follows from the characterization of
the simple ideals by their ambient simple roots. $\square$

**Corollary.** For two simple split real Lie algebras with
matching Cartan matrices, the Lie algebra isomorphism can be
chosen to intertwine the prescribed nonzero simple root
homomorphisms from $\mathfrak{sl}_2(\mathbb R)$, provided their
upper and lower root elements lie in the indicated root spaces.

**Proof.** The Cartan element of each triple is the corresponding
coroot. Apply the isomorphism theorem preserving the prescribed
simple root triples. The standard Cartan, upper and lower root
elements span $\mathfrak{sl}_2(\mathbb R)$, so equality on these
three elements gives equality of the homomorphisms. $\square$

**Corollary.** Let $f:H\to L$ be a morphism of smooth affine real
algebraic groups. Let $p:\mathrm{SL}_2(\mathbb R)\to H(\mathbb R)$
and $q:\mathrm{SL}_2(\mathbb R)\to L(\mathbb R)$ be smooth
homomorphisms. If $df\circ dp=dq$, then $f(\mathbb R)\circ p=q$.

**Proof.** The chain rule gives equality of the differentials
at the identity. Both maps agree on each exponential by
naturality of the exponential. These elements generate
$\mathrm{SL}_2(\mathbb R)$ because it is connected. $\square$

**Proposition.** Let $L$ be the imaginary-parameter Levi for a dominant
imaginary part, and let $E$ be a connected component of the ambient
simple roots with real coroot parameter. Let $\mathfrak u$ be a simple
split real Lie algebra with simple roots indexed by $E$ and Cartan
matrix equal to the ambient submatrix on $E$. Fix nonzero simple
root homomorphisms in $\mathfrak u$ and the original normalized
root homomorphisms of the ambient Lie algebra. There is a Lie
algebra isomorphism from $\mathfrak u$ onto the simple ideal of the
derived Levi indexed by $E$ whose composite with the ambient
inclusion intertwines the prescribed simple root homomorphisms.

**Proof.** Each retained original rank-one Lie homomorphism
factors through the Levi Lie algebra. Its three generator images
lie in the derived algebra by the $\mathfrak{sl}_2$ bracket
identities. The transported Cartan evaluations identify the
positive and negative root spaces containing these images.
For a root in $E$, both root spaces belong to its simple ideal,
which consequently contains the entire rank-one image. The
intrinsic base of that ideal has the Cartan matrix on $E$. The
isomorphism preserving the prescribed simple root homomorphisms
for matching Cartan matrices gives the assertion. $\square$

**Corollary.** Suppose $\mathfrak u$ is the Lie algebra of the
real points of a smooth geometrically connected affine real
algebraic group $H$ that is algebraically simply connected.
There is an étale central isogeny from $H$ onto the algebraic
closure of the corresponding immersed subgroup of the original
Levi. The composite into the ambient group identifies the
prescribed simple rank-one homomorphisms on real points, when
their differentials are the Lie homomorphisms of the preceding
proposition.

**Proof.** Restrict the Cartan involution to the Lie algebra of
the original Levi. The Levi Lie algebra has central radical,
and its split Cartan is the differential image of the original
split torus factored through the Levi. The closure theorem gives
the algebraic subgroup for the indicated ideal. Apply the
central isogeny theorem with the Lie algebra isomorphism from
the preceding proposition. The differential of the composite
into the ambient group intertwines the prescribed simple
root homomorphisms. The rank-one comparison on the connected
group $\mathrm{SL}_2(\mathbb R)$ gives equality on real points.
$\square$

**Proposition.** Suppose the connected double covers of the ambient
group and of the source group $H$ satisfy the following full-rotation
formula. The full rotation at a root has a nonclosed lift precisely when
the root is long or the root system is of type $G_2$. Suppose also that
$H(\mathbb R)$ is path connected and locally path connected. Pull back
the ambient double cover by the composite of the factor isogeny and the
Levi inclusion. The pullback is connected precisely when some retained
simple root is long in the ambient system or the ambient system is of
type $G_2$. In this case the pullback is equivalent to the prescribed
connected double cover of $H(\mathbb R)$ and the equivalence preserves
the distinguished kernel involution. In the disconnected case the
projection has a continuous homomorphic section.

**Proof.** The factor map preserves the prescribed simple rank-one
homomorphisms, so the lift of each simple full rotation has the same
return condition as in the ambient cover. Simple rotations detect
connectedness by the [[node:unitary_shimura.central_double_cover_definition|rotation criterion]].

On adjacent simple vertices, the two Cartan entries determine the
ratio of squared root lengths. Since the retained diagram is connected
and its Cartan matrix is the ambient submatrix, the intrinsic squared
root lengths are proportional to their ambient values. Each length
occurs at a simple vertex. If the component contains an ambient long
simple root, its intrinsic long simple roots are exactly those that
are ambient long. A component of type $G_2$ forces an ambient Cartan
entry of $-3$ and hence ambient type $G_2$. In ambient type $G_2$,
the component has either one vertex, in which case its simple root
is intrinsically long, or both vertices, in which case it is itself
of type $G_2$. Thus in the connected case the pullback agrees with
the prescribed cover on all simple rotations. The difference-cover
comparison gives the equivalence, which preserves the unique
nonidentity element of the kernel. In the disconnected case, the
identity component projects isomorphically onto $H(\mathbb R)$ and
the inverse is the section. $\square$

For the real points of the algebraic factor map, surjectivity of
the prescribed connected cover gives connectedness of the base.
The real Lie charts give local path connectedness and hence path
connectedness. Equality of the real Cartan pairings gives equality
of the integral Cartan pairings by injectivity of $\mathbb Z\to\mathbb R$.
Thus the comparison applies to the real-point homomorphism once the
rotation formulas and the equality of simple rank-one maps are given.
Applying this comparison to the constructed central isogeny yields the
two alternatives for its pullback and preserves the identification of
the prescribed simple rank-one homomorphisms.

**Proposition.** Let $H$ and $G$ be the real groups of a simple Levi
factor and of the ambient group, with normalized rank-one families.
Assume that conjugation by the quarter-turns gives the root reflections
up to reversal of the rotation parameter in each family.
Suppose the factor map identifies the simple rank-one homomorphisms
of $H$ with the prescribed ambient homomorphisms. Suppose the lifted
half-turns generate the compact Cartan in a prescribed connected double
cover of $H$. If the pullback of the ambient cover splits, the section
pulls the ambient pseudospherical inducing action back to the trivial
action of the base compact Cartan of $H$. If the pullback is equivalent
over $H$ to the prescribed connected cover, then every irreducible
subrepresentation of the pulled-back genuine pseudospherical inducing
action is genuine and satisfies the pseudospherical endpoint condition.
Such a subrepresentation exists when the inducing action is finite
dimensional and nonzero and the source compact Cartan is finite.

**Proof.** Uniqueness of lifting identifies the rotations for the simple
roots. Conjugation by a quarter rotation realizes the corresponding
reflection of the root index up to reversal of the rotation parameter.
The same holds for the inverse quarter rotation, since the root
reflection is involutive. Induction by simple reflections therefore
identifies the image of each source rotation with an ambient rotation
up to reversal. The half-turns and their inverses lie in the ambient
compact Cartan, so generation gives the homomorphism of compact
Cartans. Inversion preserves exclusion of the eigenvalue $-1$.
In the split case the projected half-turns generate the base compact
Cartan and have square one. Their operators thus act as the identity.
In the connected case the homomorphism sends the distinguished
involution to the ambient one. An injective intertwiner preserves
genuineness and carries each eigenvector to a nonzero eigenvector
with the same eigenvalue. This proves the assertions on the irreducible
subrepresentations. Existence follows from complete reducibility for
finite groups over $\mathbb C$. $\square$

The same conclusion holds for any already chosen irreducible
subrepresentation. The homomorphism of compact Cartans is obtained by
restricting the chosen lift of the factor map. In the split case the
pulled-back coefficient acts trivially, so every irreducible
subrepresentation is equivalent to the one-dimensional trivial
representation. Indeed, any nonzero vector spans an invariant line.

For a connected covered factor with its normalized root family, the
half-turn condition and irreducibility give a pseudospherical Cartan
type. The compact extension theorem gives a smooth irreducible compact
representation on the same coefficient space with that Cartan
restriction. The distinguished involution lies in the Cartan, so the
compact representation is genuine. The Cartan retraction theorem gives
the distinguished subquotient of the normalized principal series for
that coefficient and the given parameter.

For a split factor, the equivalence from the trivial scalar Cartan type
identifies that type with the selected representation. The trivial
scalar compact representation is irreducible, smooth, and of level
zero. It restricts to the trivial Cartan type. Apply the Cartan
retraction theorem with these two types to obtain the distinguished
spherical subquotient at the same normalized parameter.

**Proposition.** Let $p:Q\to G$ be the factor projection and
$q:\widetilde G\to G$ the prescribed connected double cover. Suppose
$e:Q\to\widetilde G$ is an isomorphism of topological groups with
$q\circ e=p$. Write $B$, $K$, and $M=B\cap K$ for the Borel, maximal
compact, and compact Cartan subgroups of $G$. Suppose the prescribed
cover satisfies the hypotheses of the pseudospherical compact
extension theorem and $p^{-1}(K)$ has a finite-dimensional Lie group
structure with its subgroup topology. An irreducible representation of $p^{-1}(M)$
that is genuine at the inverse image of the distinguished involution
and excludes the eigenvalue $-1$ at the transported half-turns
extends to $p^{-1}(K)$. This extension is smooth and irreducible and
has level at most $1/2$ for the transported rotations.

**Proof.** Restrict $e$ to the inverse images of $M$ and $K$. Transfer
the selected Cartan representation to $q^{-1}(M)$ by the inverse of
the Cartan isomorphism. The resulting representation satisfies
the hypotheses of the compact extension theorem. Pull back its
extension along the compact isomorphism. The two restrictions of $e$
commute with the Cartan inclusions, and the transported rotations
have the same imaginary infinitesimal operators. $\square$

Suppose, in addition, that both inverse images of $B$ admit
retractions to their compact Cartans. Suppose the retraction on
$q^{-1}(B)$ is continuous, that $q^{-1}(M)$ is discrete, and that
the kernel of the retraction on $p^{-1}(B)$ is connected.
Composing the retraction on $q^{-1}(B)$ with the
restriction of $e$ gives a homomorphism that is trivial on that
connected kernel. Both homomorphisms coincide on $p^{-1}(M)$,
so the retractions commute with $e$. When the logarithms are pulled
back from the same base logarithm on $B$, the resulting normalized
inducing actions agree under $e$ for the same parameter and
positive-root half-sum.

When both covers are finite-dimensional real Lie groups, $e$ and
its inverse are smooth. Pullback of functions by $e$ intertwines
the normalized smooth, compact-finite principal series. The
chain rule identifies their infinitesimal actions through the
complexification of $de$. Consequently the distinguished
constituents have equivalent unitarizability conditions for
compact types matched by the restriction of $e$.

**Proposition.** Let $p:Q\to G$ be the projection from the connected
source of a simple Levi factor. The prescribed connected double
cover $q:\widetilde G\to G$ admits a continuous surjective
homomorphism $v:\widetilde G\to Q$ with $pv=q$ in both covering
cases. In the nonsplit case $v$ is the inverse of the equivalence
with the prescribed cover and the distinguished involution maps
to the ambient distinguished involution. In the split case $p$
is an isomorphism and $v=p^{-1}q$.

**Proof.** In the nonsplit case restrict the equivalence of the
pullback with the prescribed connected cover to the identity
component and take its inverse. In the split case the image of
the continuous splitting is the identity component of the
pullback. The restricted projection is therefore an isomorphism
with inverse induced by the splitting. $\square$

Suppose that the prescribed cover has a normalized root family on
its connected compact subgroup and that its rank-one Lie
homomorphisms integrate to the prescribed base homomorphisms.
Assume the hypotheses of normalized compact generation and
quarter-reflection on the prescribed cover.
With the finite-dimensional Lie structures on the compact
inverse images, the images under $v$ of the normalized rotations
are smooth. Their images in $G$ are the prescribed rank-one
rotations, and the addition law, $4\pi$ period, and
quarter-conjugation identities on the prescribed cover pass
through $v$. The restriction of $v$ to each compact or Cartan
inverse image is surjective since $pv=q$. Thus the rotations
generate the full compact inverse image in $Q$, and if the
prescribed half-turns generate the covering Cartan, their
images generate the compact Cartan in $Q$. Each half-turn
belongs to that Cartan. If $p$ is injective, its square is the
identity because its image is the rank-one image of minus the
identity.

**Proposition.** In the split case assume the Cartan retractions
and logarithms of the two normalized series satisfy the preceding
compatibility hypotheses. If the selected Cartan coefficient is
equivalent to the scalar trivial representation, the unitarizability
criterion for the distinguished constituent on the connected
source coincides with that for the ordinary spherical constituent
on the base at the same parameter.

**Proof.** Pull back the normalized series through the projection
isomorphism. On the base, apply the Cartan coefficient equivalence
pointwise to the induced functions. It intertwines the action of
the compact group and the differentiated action. The corresponding
trivial compact representations on the two coefficient spaces are
equivalent. Composition with this compact type equivalence
preserves the nonzero occurrences in the simple subquotients, so
the unitarizability criterion is unchanged. $\square$

For the split factor selected by the product criterion, use
its embedding in the trivial coordinate restriction to obtain
the scalar Cartan equivalence. The trivial compact extension
and the spherical comparison therefore apply to the same
chosen coefficient on the Borel and compact intersection.

For a nonsplit factor, express the normalized root family
on the Borel and compact intersection of the prescribed
cover. The two descriptions of the compact Cartan have the
same lifted half-turns, so their generation property agrees.
The transported Cartan type has the specified
half-turn spectral exclusion and the distinguished
involution acts by minus the identity. Extend this genuine
pseudospherical type on the prescribed compact subgroup
and pull back its extension. The level bounds refer to the
prescribed rotations and their lifts on the original source,
respectively. The resulting normalized distinguished
constituents have equivalent unitarizability conditions
at the same parameter.

**Proposition.** Let $c_{ij}$ be the ambient Cartan entries and let
$d_i$ be two at a metaplectic simple root and one otherwise. Suppose
the associated Cartan entries $c^\sharp_{ij}$ satisfy
$d_i c^\sharp_{ij}=d_j c_{ij}$, and likewise for the intrinsic associated
entries of the component. On a covered component the ambient associated
entries agree with the intrinsic associated entries. On a split
component the ambient associated entries agree with the original
entries of the component.

**Proof.** On a covered component the corresponding multipliers are
equal by the comparison of simple metaplectic roots. The original
Cartan entries are equal, so cancellation of the common nonzero
multiplier gives equality of the associated entries. On a split
component all the ambient multipliers are one. The defining identity
then gives the original Cartan entries. $\square$

Suppose that the Cartan inclusions of the original and linear
factors, and the ambient and factor comparison maps, take their
prescribed values on matched simple coroots. On each such coroot,
the two composites around the Cartan square multiply the same
ambient coroot by the same scalar. This scalar is one in the
split case and equals the intrinsic multiplier in the nonsplit
case. Since the simple coroots form a basis, the composites agree
on the whole factor Cartan. Composing with the ambient parameter
identifies the restricted linear parameter with the factor
parameter obtained from the intrinsic comparison.

**Proposition.** Let $\mathfrak g_1$ and $\mathfrak g_2$ be split
simple real Lie algebras, with split Cartans $\mathfrak a_1$ and
$\mathfrak a_2$ and a bijection between their simple roots preserving
the Cartan entries. A prescribed linear isomorphism
$c\colon\mathfrak a_1\to\mathfrak a_2$ carrying each simple coroot
to its counterpart extends to a Lie algebra isomorphism
$e\colon\mathfrak g_1\to\mathfrak g_2$.

**Proof.** Choose simple root triples with the specified coroots.
The equality of Cartan matrices gives an isomorphism carrying
each triple to its counterpart. Its restriction to $\mathfrak a_1$
agrees with $c$ on the basis of simple coroots. $\square$

For split maximal tori $A_i$ of the two groups, let
$c_i\colon\operatorname{Lie}(A_i)\to\mathfrak a_i$ be the
isomorphisms obtained by differentiating their inclusions.
If the given comparison is
$F\colon\operatorname{Lie}(A_2)\to\operatorname{Lie}(A_1)$,
apply the proposition to $c=c_2 F^{-1}c_1^{-1}$. The Lie
isomorphism $e$ carries the first torus inclusion image
onto the second, and $c_1^{-1}(e|_{\mathfrak a_1})^{-1}c_2=F$.
Thus the map on parameters in [[result:4.20]] must be
$\lambda\mapsto\lambda\circ F$.

**Proposition.** Write $V_{\mathbb C}^*=\operatorname{Hom}_{\mathbb R}(V,\mathbb C)$
for a real vector space $V$. Let $e_{\mathfrak a}\colon\mathfrak a_1\to\mathfrak a_2$
be the Cartan isomorphism, and put $F=c_1^{-1}e_{\mathfrak a}^{-1}c_2$.
Suppose that for linear maps $u_1\colon W'\to W$,
$u_2\colon\mathfrak a_2\to Y$, $D\colon Y\to W$, and
$D_1\colon\mathfrak a_1\to W'$ the Cartan square satisfies
$Du_2=u_1D_1e_{\mathfrak a}^{-1}$. Let $U_i$ be the specified spherical
complementary series in $\operatorname{Lie}(A_i)_{\mathbb C}^*$, and assume
$U_1=(\lambda\mapsto\lambda\circ F)^{-1}(U_2)$. For every
$\nu\in W_{\mathbb C}^*$,
\[
\nu u_1D_1c_1\in U_1
\quad\Longleftrightarrow\quad
\nu Du_2c_2\in U_2.
\]
If $U_0\subseteq W'_{\mathbb C}{}^*$ is the genuine complementary series and
$\eta\in U_0$ is equivalent to $\eta D_1c_1\in U_1$ for every real
parameter $\eta$, then for every $\nu$ with $\nu u_1$ real,
\[
\nu u_1\in U_0
\quad\Longleftrightarrow\quad
\nu Du_2c_2\in U_2.
\]

**Proof.** The Cartan square gives
$(\nu u_1D_1c_1)F=\nu u_1D_1e_{\mathfrak a}^{-1}c_2=\nu Du_2c_2$.
The assumed inverse-image formula for $U_1$ gives the first equivalence.
For the second equivalence, apply the real-parameter hypothesis at
$\eta=\nu u_1$ and then apply the first equivalence. $\square$

For the linear Levi comparison, let $u$ and $u'$ be the
inclusions of the simple Cartans into the original and
associated ambient Cartans, respectively. Let $D$ be the
ambient Cartan map and $D_1$ the intrinsic factor map. In the
split case the first simple Lie algebra is that of $G_E$
and $D_1$ is the identity on its Cartan. In the nonsplit case
the first simple Lie algebra is that of the intrinsic associated
group and $D_1$ is its associated Cartan map. The second
simple Lie algebra is that of the corresponding subgroup of
the ambient associated group in both cases. Assume the
prescribed simple-coroot identities for $D\circ u'$,
$u$, and $D_1$. The Cartan-entry identities and the equality
of the coroot multipliers identify the entries of the two
simple Cartan matrices. In the split case both multipliers
are one. Thus the isomorphism $e$ extending the matching
of the coroot bases exists by the preceding proposition.
Writing $c$ for its Cartan restriction, one has
$$D\circ u'=u\circ D_1\circ c^{-1}.$$
Indeed, the two composites agree on each simple coroot of
the second Lie algebra. In particular the pullback of the
ambient parameter along the left side is the pullback of
the intrinsic linear factor parameter along $c^{-1}$.

**Proposition.** Fix the Borel subgroup, the compact subgroup,
and the split Cartan of a linear factor. Suppose two normalized
spherical families use positive systems describing the same
Borel differential image, and that their smooth Borel logarithms
have the prescribed differentials on the full split Cartan.
Under the change of Cartan coordinates, their distinguished
complementary-series sets agree.

**Proof.** The Borel differential image is the sum of the split
Cartan and the positive root spaces. It determines the positive
root spaces, so the roots agree in the two coordinate systems.
After changing coordinates the logarithm differentials agree
on the split Cartan. The differentials of the two vector
characters vanish on each of the positive root spaces, so
they agree on the whole Borel Lie algebra. Since the Borel
has finitely many components and a real vector group has no
nontrivial finite subgroup, the two logarithms agree after
changing coordinates. Thus the normalized spherical inducing
representations agree. The resulting isomorphism of smooth
compact-finite principal series intertwines the differentiated
actions and preserves the compact type. It gives the asserted
equality of unitarizability conditions. $\square$

The Borel logarithm in a finite-positive factorization equals
the split-torus logarithm composed with the Borel projection.
To see this, fix a Borel element and write the projection as
the product of its finite factor and the exponential of its
Borel logarithm. The factorization and injectivity of the
torus inclusion express the finite factor as an element of
the split torus with square one. The torus logarithm vanishes
on this factor, and its value on the exponential is the
specified Borel logarithm. Smoothness follows by composition
when the torus projection is smooth.

For the original geometric Borel, the closed immersion identifies
its real points homeomorphically with the subgroup. The algebraic
torus projection thus induces a continuous homomorphism on the
subgroup, which is smooth in its compatible Lie group structure.
The prescribed Borel logarithm is smooth by the preceding
factorization argument.

For two original linear factors with the data of [[result:4.20]],
let $A_i$ be their split tori and let $U_i$ be the spherical
complementary series in $\operatorname{Hom}_{\mathbb R}(\operatorname{Lie}(A_i),\mathbb C)$
for the respective specified geometric Borel factorizations.
Let $F\colon\operatorname{Lie}(A_2)\to\operatorname{Lie}(A_1)$
be the inverse Cartan restriction of the prescribed Lie algebra
isomorphism in the torus coordinates. Then $\nu\in U_1$ if and
only if $\nu\circ F\in U_2$.
Indeed, [[result:4.20]] gives two spherical families related by
the prescribed map of the torus tangent spaces. On each factor
the preceding normalization proposition identifies that family
with the family from the specified geometric Borel factorization.

**Proposition.** Let $g$ be a smooth homomorphism from a split simple
group into the ambient group. Suppose that $g$ intertwines the normalized
rank-one homomorphisms for the source simple roots with the corresponding
homomorphisms for the retained ambient simple roots. Let $\nu$ be a
complex-valued real-linear functional on the ambient split Cartan that is
real on those ambient simple coroots. Then $dg$ maps the source split
Cartan into the ambient split Cartan and the pullback of $\nu$ is real.

**Proof.** Differentiate each intertwining identity on the diagonal
generator of $\mathfrak{sl}_2$. The resulting identity sends each source
simple coroot to its matched ambient coroot. The source simple coroots
form a basis of the source split Cartan, so $dg$ carries that Cartan into
the ambient split Cartan. The imaginary part of the pullback vanishes on
the same basis and therefore vanishes identically. $\square$

**Corollary.** Suppose that the imaginary part of $\nu$ is dominant
and that the sets $E_i$ of matched simple roots for the factor maps
exhaust the vanishing simple roots. Then the images of the simple-factor
Cartans, together with the central Cartan, span the split Cartan of the
Levi.

**Proof.** Each factor differential takes a basis of simple coroots to
the coroots of $E_i$, so its range is their span. The selected simple
coroots span all the coroots on which the imaginary part of $\nu$
vanishes, by dominance. Their span is complementary to the central
Cartan by the Cartan decomposition. $\square$

**Proposition.** The Killing-form dual $H_\nu$ of the imaginary part of
$\nu$ lies in the central Cartan $\mathfrak z$ of the imaginary-parameter
Levi. For every ambient root $\alpha$, its restriction to $\mathfrak z$
vanishes if and only if the imaginary part of $\nu(\alpha^\vee)$ vanishes.
In particular, each nonzero restriction of an ambient root to
$\mathfrak z$ takes a nonzero value at $H_\nu$.

**Proof.** The central Cartan is the common kernel of the roots whose
coroots are annihilated by the imaginary part. The Killing-form relation
between a root and its coroot shows that exactly these roots vanish at
$H_\nu$. Thus $H_\nu$ lies in the common kernel. A root vanishing on the
central Cartan must vanish at $H_\nu$. Conversely, a root vanishing at
$H_\nu$ belongs to the family defining the common kernel. $\square$

**Proposition.** Suppose that a real split-Cartan isomorphism $D$
identifies the root indices of two split groups and takes each source
coroot to a nonzero multiple of its matched target coroot. Suppose that
the pullback of each target root is a nonzero multiple of its matched
source root. If the target parameter is $\nu$, take the source parameter
to be $\nu\circ D$. Then $D$ identifies the central Cartans of the two
imaginary-parameter Levis, and their central parameters are purely
imaginary simultaneously.

**Proof.** The imaginary parts of the values on matched coroots vanish
simultaneously by the coroot identity. For the roots so selected, a
source Cartan element lies in the kernel of the source root precisely
when its image lies in the kernel of the matched target root. Taking
the intersection proves the Cartan assertion by surjectivity of $D$.
The parameter assertion follows from the pullback identity. $\square$

**Proposition.** Under the preceding root and coroot comparisons,
suppose the bases correspond and the coroot multipliers are positive.
The root correspondence identifies the Dynkin diagrams of the
vanishing simple roots and their connected components. On each
component, $D$ identifies the two coroot spans, and the restricted
source parameter is the pullback of the restricted target parameter.
Both restrictions are real.

**Proof.** A simple coroot has zero imaginary parameter on one side
exactly when the matched coroot has zero imaginary parameter on the
other. Each Cartan pairing is the evaluation of a root on a coroot.
The two scaling identities thus preserve nonzero pairings, and hence
preserve adjacency and its generated equivalence relation. For each
component, $D$ takes its generating coroots to nonzero multiples of
the matched generating coroots. This gives the equivalence of spans.
Restrict the transpose parameter identity to this equivalence.
The imaginary part vanishes on the generators, so it vanishes
throughout both spans. $\square$
