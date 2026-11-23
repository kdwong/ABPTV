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

**Proof.** Use the order isomorphism between Lie ideals and Weyl-invariant root spans. The span of $C$ is stable under its simple reflections and fixed pointwise by the other simple reflections, by the Cartan pairings. The corresponding ideal $I_C$ contains precisely the simple root spaces indexed by $C$, by linear independence of the base.

Every nonzero ideal has a root, and its Weyl-invariant root set therefore contains a simple root $\alpha$. Bracketing its root space with the opposite root space gives the coroot in the ideal. For each neighbor $\beta$ of $\alpha$, bracketing that coroot with the $\beta$-space gives the entire $\beta$-space, since the Cartan pairing is nonzero. All simple root spaces in the component of $\alpha$ thus belong to the ideal. Weyl invariance and the order isomorphism show that it contains the corresponding $I_C$. This proves minimality and exhaustion. Two minimal ideals containing the same simple root space meet nontrivially and hence coincide. $\square$

**Corollary.** A bijection of simple roots preserving Cartan pairings transports the component-to-simple-ideal correspondence. Two ideals of a split semisimple Lie algebra containing the same simple root spaces are equal.

**Proof.** Nonvanishing of the off-diagonal Cartan pairings gives adjacency, so the bijection preserves components in both directions. For the second assertion, every root is Weyl-conjugate to a simple root and the root sets of ideals are Weyl-invariant. Equality of the root sets gives equality of the corresponding ideals. $\square$

**Lemma (rank-one generation).** Let $I$ be an ideal of a split semisimple real Lie algebra
$\mathfrak d$ with split Cartan $\mathfrak a$. For each root $\alpha$ of $I$, let
$\phi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak d$ be a nonzero homomorphism taking the
upper and lower elementary generators to the respective $\pm\alpha$ root spaces. For every Lie
homomorphism $f:\mathfrak d\to\mathfrak g$, the subspaces $f\phi_\alpha(\mathfrak{sl}_2)$ span
$f(I)$ and generate it as a Lie algebra. If $\mathfrak g=\operatorname{Lie}(G)$ and smooth
homomorphisms $p_\alpha:K_\alpha\to G$ have these differential images, then the subgroups
$p_\alpha(K_\alpha^\circ)$ generate the connected immersed subgroup of $G$ with Lie algebra
$f(I)$.

**Proof.** Simplicity of $\mathfrak{sl}_2$ implies that $\phi_\alpha$ is injective. Its upper
and lower vectors span the two root lines and their bracket is the coroot. The Cartan summand
of the semisimple ideal $I$ is spanned by its coroots. Its remaining summands are its root
spaces, so the triples span $I$. Taking images gives the assertion about $f(I)$. More
generally, if vectors span a Lie subalgebra $S$ linearly, select a basis from them. In the
connected integration of $S$, the product of the one-parameter subgroups for this basis has
invertible differential at zero. Its image contains an identity neighborhood, which generates
the connected group. Apply this to the union of the differential images. Naturality of the
exponential and generation of $K_\alpha^\circ$ by one-parameter subgroups identify the
corresponding exponential subgroups with $p_\alpha(K_\alpha^\circ)$. $\square$

Let $\mathfrak g$ be split semisimple over $\mathbb R$, let $\mathfrak a$ be a split Cartan,
and let $\kappa$ be the Killing form. For a complex-valued real-linear parameter $\nu$ on
$\mathfrak a$, let $T\in\mathfrak a$ be the $\kappa$-dual of $\operatorname{Im}\nu$ on
$\mathfrak a$. Write $\mathfrak l=Z_{\mathfrak g}(T)$,
$\Phi_0=\{\alpha:\operatorname{Im}\nu(\alpha^\vee)=0\}$, and put
$$
\mathfrak a_0=\operatorname{span}_{\mathbb R}\{\alpha^\vee:\alpha\in\Phi_0\},
\qquad \mathfrak z_0=\bigcap_{\alpha\in\Phi_0}\ker\alpha .
$$

**Proposition (root decomposition of the Levi).** The centralizer is $\mathfrak l=\mathfrak
a\oplus\bigoplus_{\alpha\in\Phi_0}\mathfrak g_\alpha$. Its centre is $\mathfrak z_0$, its
derived Cartan is $\mathfrak a\cap[\mathfrak l,\mathfrak l]=\mathfrak a_0$, and $\mathfrak
a=\mathfrak z_0\oplus\mathfrak a_0$. The restriction of $\nu$ to $\mathfrak a_0$ is real. For
regular $H\in\mathfrak a$, intersection with the Borel algebra determined by $H$ retains the
Cartan and precisely the root spaces with $\alpha\in\Phi_0$ and $\alpha(H)>0$. An ideal $J$ of
$\mathfrak l$ whose elements act nilpotently by the ambient adjoint representation is zero.

**Proof.** On $\mathfrak g_\alpha$, $\operatorname{ad}T$ acts by $\alpha(T)$, which vanishes
exactly for $\alpha\in\Phi_0$ by the [[node:unitary_shimura.imaginary_parameter_centralizer|root-space criterion]]. The Borel assertion follows by selecting
the positive weights. The centralizer of $\mathfrak a$ is $\mathfrak a$ itself, so the centre
of $\mathfrak l$ is the displayed intersection of kernels. On $\mathfrak a$,
$\kappa(H,H)=\sum_\alpha\alpha(H)^2$ is positive definite, and $\kappa(\alpha^\vee,-)$ is a
nonzero multiple of $\alpha$. Thus $\mathfrak z_0=\mathfrak a_0^\perp$. Each retained coroot
is a bracket of opposite root vectors in $\mathfrak l$. Conversely, invariance of $\kappa$
makes $[\mathfrak l,\mathfrak l]$ orthogonal to $\mathfrak z_0$. This proves the assertion
about the derived Cartan. The imaginary part vanishes on its spanning coroots.

For $X\in J\cap\mathfrak a$, nilpotence gives $\kappa(X,X)=0$, hence $X=0$. The ideal $J$
decomposes into Cartan weight spaces. A nonzero $X\in J\cap\mathfrak g_\alpha$ would have
$\alpha\in\Phi_0$ and could be paired nontrivially with $Y\in\mathfrak
g_{-\alpha}\subset\mathfrak l$. By Killing invariance $[X,Y]$ is a nonzero multiple of the
Killing dual of $\alpha$, in $J\cap\mathfrak a$, a contradiction. $\square$

**Proposition (transport to a Levi realization).** Let $d:\mathfrak j\to\mathfrak g$ be an
injective real Lie algebra homomorphism with image $\mathfrak l$, put $\mathfrak
c=d^{-1}(\mathfrak a)$, and let $e=d|_{\mathfrak c}$. Then $\mathfrak c$ is a split Cartan of
$\mathfrak j$, $e:\mathfrak c\to\mathfrak a$ is an isomorphism, and its pullback gives the
bijection $\alpha\mapsto\alpha e$ from $\Phi_0$ to the roots of $\mathfrak j$. It identifies
ordinary and generalized root spaces, positive root spaces for $H$ and $e^{-1}H$, and the
corresponding Borel intersection. Retained ambient simple roots are simple in the Levi. In
coordinates $c:\mathfrak a\simeq A$ and $ce:\mathfrak c\simeq A$, the positive Levi roots and
their half-sum equal the retained positive ambient roots and their half-sum.

**Proof.** The decomposition of $\mathfrak l$ transports through $d$, with diagonal Cartan
action and zero weight space $\mathfrak c$. The normalizer of $\mathfrak c$ maps into the
normalizer $\mathfrak a$ of $\mathfrak a$, so $\mathfrak c$ is abelian and self-normalizing.
For $Y\in\mathfrak c$, $d$ intertwines all powers of $\operatorname{ad}Y-\lambda$ with the
corresponding operators for $eY$. Their kernels in the image give the generalized weight
spaces. Positivity is preserved by evaluation at $e^{-1}H$. A sum of two positive Levi roots
equal to a retained ambient simple root would give the same decomposition in the ambient
system. In the common coordinates each retained root is $\alpha c^{-1}$. $\square$

**Proposition (Cartan involution and root homomorphisms).** Suppose $\vartheta$ is an ambient
Cartan involution acting by $-1$ on $\mathfrak a$. It induces an involution
$\vartheta_{\mathfrak j}$ on $\mathfrak j$. Write $\mathfrak d=[\mathfrak j,\mathfrak j]$. The
radical of $\mathfrak j$ is its centre, and $-\kappa_{\mathfrak d}(X,\vartheta_{\mathfrak
j}Y)$ is positive definite on $\mathfrak d$. For $\alpha\in\Phi_0$, let
$\phi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g$ be a nonzero homomorphism with upper vector of
weight $\alpha$ intertwining negative transpose and $\vartheta$. There is a unique lift $\psi$
through $d$. The diagonal generator maps to the intrinsic coroot of $(\alpha e)|_{\mathfrak
c\cap\mathfrak d}$, and $d$ maps it to $\alpha^\vee$. In particular, reflections of parameters
commute with pullback by $e$ and coincide in the common inducing coordinates.

**Proof.** Since $\vartheta T=-T$, $\vartheta$ preserves $\mathfrak l$. On $\mathfrak j$ the
positive form $q(X,Y)=-\kappa(dX,\vartheta dY)$ gives
$(\operatorname{ad}X)^*=-\operatorname{ad}(\vartheta_{\mathfrak j}X)$. Hence $\mathfrak
d^{\perp_q}=Z(\mathfrak j)$, so $\mathfrak j=\mathfrak d\oplus Z(\mathfrak j)$ and
$Z(\mathfrak d)=0$. On $\mathfrak d$, $-\kappa_{\mathfrak d}(X,\vartheta_{\mathfrak j}X)$ is
the sum of squares of the matrix entries of $\operatorname{ad}_{\mathfrak d}X$ in an
orthonormal basis. It is positive for $X\ne0$. The Killing criterion makes $\mathfrak d$
semisimple, giving the radical assertion.

The involution puts the lower vector in the opposite root space, so the two root vectors and
their bracket belong to $\mathfrak l$. Injectivity of $d$ gives the unique lift, and the
bracket identities put its entire image in $\mathfrak d$. Apply [[node:unitary_shimura.semisimple_root_normalization|coroot normalization]] to the lifted
and ambient triples. If $\beta=\alpha e$, then $e(\beta^\vee)=\alpha^\vee$, with the intrinsic
coroot included in $\mathfrak c$. For every parameter $\xi$,
$$
(\xi-\xi(\alpha^\vee)\alpha)e
=\xi e-(\xi e)(\beta^\vee)\beta .
$$
Transport by $c$ gives the same assertion in inducing coordinates. $\square$

**Lemma (the retained base).** In a finite real root system with base $\Delta$, let $f$ be
nonnegative on the simple coroots. The roots with $f(\alpha^\vee)=0$ have base
$\Delta_0=\{\alpha\in\Delta:f(\alpha^\vee)=0\}$. This assertion transports to any root pairing
identified with that subsystem by injective maps of the root and coroot spaces.

**Proof.** The simple-coroot expansion of a positive coroot has nonnegative integral
coefficients. Its value under $f$ vanishes exactly when all its coefficients outside
$\Delta_0$ vanish. The invariant positive form carries each root to a nonzero multiple of its
coroot. Thus each retained root lies in the span of $\Delta_0$, and uniqueness of the
simple-root expansion gives the integral expansion there. Negatives follow by sign. The
indicated linear injections preserve these expansions and independence. $\square$

**Corollary (simple ideals and parameters).** Assume $\operatorname{Im}\nu$ is dominant and
take $f=\operatorname{Im}\nu$. The derived Levi has base $\Delta_0$, with the ambient Cartan
entries. Its simple ideals are indexed by the connected components of $\Delta_0$. A prescribed
retained positive simple root vector belongs to the image of precisely the ideal of its
component. If $\nu=w(-\overline{\nu})$ for a Weyl element $w$, then $\nu$ is purely imaginary
on $\mathfrak z_0$.

**Proof.** The derived Cartan includes the retained coroots in $\mathfrak a$. Each retained
root kills $\mathfrak z_0$, so projection along $\mathfrak z_0$ extends the derived root to
its ambient form. The two injections preserve Cartan pairings by the normalized rank-one
comparison. The lemma and the component-to-ideal correspondence give the base and the ideals.
The positive vector is nonzero by injectivity of its rank-one homomorphism, and distinct
simple ideals intersect trivially. Finally Equality of imaginary parts puts $w$ in the
stabilizer of $\operatorname{Im}\nu$, which is generated by the simple reflections in
$\Delta_0$. Each fixes $\mathfrak z_0$ pointwise. Restriction of $\nu=w(-\overline\nu)$ gives
the last assertion. $\square$

**Lemma (algebraic closure of a derived ideal).** Let $G$ be a smooth affine real algebraic
group with reductive real Lie algebra $\mathfrak l=\mathfrak z\oplus\mathfrak d$, where
$\mathfrak z$ is its centre and $\mathfrak d=[\mathfrak l,\mathfrak l]$. For an ideal
$I\subseteq\mathfrak d$ let $S_I$ be the connected immersed subgroup with Lie algebra $I$, and
let $Q$ be its Zariski closure in $G$. Its tangent image $\mathfrak q$ satisfies
$I\subseteq\mathfrak q\subseteq I+\mathfrak z$ and $\mathfrak q\cap\mathfrak d=I$. If regular
functions vanishing on $S_I$ separate $\mathfrak z$ by their differentials at the identity,
then $\mathfrak q=I$. This separation holds if the differential image of a split torus
contains $\mathfrak z$, in particular if that image is a Cartan subalgebra. In this case $Q$
is smooth and geometrically connected, and $Q(\mathbb R)^\circ$ maps onto $S_I$.

**Proof.** The complementary ideal $J=I^{\perp_{\kappa_{\mathfrak d}}}$ commutes with $I$. The
[[node:unitary_shimura.real_subgroup_closure|adjoint comparison for the Zariski closure]] implies that $\mathfrak q$ centralizes $J$, hence lies in $I+\mathfrak z$, since
$Z(J)=0$. The inclusion of $S_I$ factors smoothly through $Q(\mathbb R)$, giving the lower
inclusion. A regular function vanishing on $S_I$ vanishes on $Q$, so its differential kills
both $\mathfrak q$ and $I$. The separation hypothesis kills the central component of every
vector in $\mathfrak q$.

For the split torus assertion choose a faithful algebraic representation
$r:G\to\mathrm{GL}(V)$. If $0\ne Z\in\mathfrak z$ lies in the differential image of the split
torus, then $dr(Z)$ is nonzero and real-diagonalizable. Choose its eigenspace $W$ for a
nonzero eigenvalue $a$. Centrality makes $W$ invariant under $dr(\mathfrak l)$. The restricted
Lie action $D$ has trace zero on $\mathfrak d$, whereas $\operatorname{tr}D(Z)=a\dim W\ne0$.

More generally, let $U:W\to V$ and $P:V\to W$ satisfy $PU=1$ and $dr(X)U=UD(X)$ for all $X$.
The regular function $F(g)=\det(Pr(g)U)-1$ has $dF_1(X)=\operatorname{tr}D(X)$ by the
differential of the determinant at the identity. Indeed, differentiating the determinant
expansion leaves the sum of the diagonal derivatives. Termwise exponentiation gives
$\exp(dr(X))U=U\exp(D(X))$. The one-parameter homomorphism $t\mapsto\det\exp(tD(X))$ has
derivative $\operatorname{tr}D(X)$ at zero, hence equals $\exp(t\operatorname{tr}D(X))$. Thus
the connected immersed derived subgroup preserves $U(W)$ with determinant one there, since it
is generated by derived exponentials. Consequently $F$ vanishes on $S_I$, while $dF_1(Z)\ne0$.
Apply this construction with $U$ the inclusion of the chosen eigenspace and $P$ a linear
retraction, for each nonzero $Z$. Every Cartan contains the centre. Smoothness and geometric
connectedness follow from the closure theorem for a connected immersed subgroup in
characteristic zero. Naturality of the exponential identifies the image of $Q(\mathbb
R)^\circ$ with the group generated by $\exp(I)$, namely $S_I$. $\square$

**Corollary (algebraic simple factors).** Let $L$ be the algebraic centralizer of $\exp(T)$ in
the ambient group, with split torus of tangent image $\mathfrak a$. Assume its real Lie
algebra is reductive, as follows in the presence of the preceding Cartan involution. For every
ideal $I$ of its derived Lie algebra, the inclusion of the algebraic subgroup $Q$ above
identifies $\operatorname{Lie}(Q(\mathbb R))$ with $I$. If $H$ is smooth, geometrically
connected, affine and algebraically simply connected over $\mathbb R$, every isomorphism
$u:\operatorname{Lie}(H(\mathbb R))\simeq I$ induces an étale central isogeny $H\to Q$. The
composite into $L$ has differential the inclusion composed with $u$ and has image $S_I$ on the
real identity component.

**Proof.** The original split torus centralizes $\exp(T)$, so it factors through $L$. The
closed inclusion has injective differential, and the inverse image of $\mathfrak a$ is a
Cartan by the Levi comparison. Apply the closure lemma. The isogeny follows by the
[[node:unitary_shimura.algebraic_adjoint_graph|algebraic graph theorem]] for simply connected source and centre-free semisimple Lie algebra, applied
through $\operatorname{Lie}(Q(\mathbb R))\simeq I$. The chain rule and generation by
one-parameter subgroups give the last assertions. $\square$

**Proposition (matching the prescribed rank-one factors).** For each ideal $I$ of a split
semisimple real Lie algebra with Cartan $\mathfrak a$ and base $\Delta$, its roots with
respect to $\mathfrak a\cap I$ are the restrictions of the ambient roots whose root spaces lie
in $I$. Its base consists of the retained members of $\Delta$ and its Cartan matrix is the
corresponding submatrix. In particular, let $E$ be a connected component of $\Delta_0$ for the
imaginary-parameter Levi and let $\mathfrak u$ be split simple with the Cartan matrix on $E$.
An isomorphism from $\mathfrak u$ to the corresponding simple ideal may be chosen to match
prescribed nonzero simple rank-one homomorphisms on their respective positive and negative
root lines. When $\mathfrak u=\operatorname{Lie}(H(\mathbb R))$ as above, the composite $H\to
Q\to L$ also matches their prescribed integrations on $\mathrm{SL}_2(\mathbb R)$.

**Proof.** In the decomposition into $I$ and its complementary ideal, the Cartan splits by
intersection. Roots of $I$ extend by zero on the other summand. Conversely, each retained root
restricts nontrivially, since its coroot belongs to $I$ and evaluates to $2$ under that root.
The component-to-ideal correspondence expresses $I$ as a sum of the ideals of whole Dynkin
components. Reflections in other components act trivially on its roots, and the root systems
of distinct components are disjoint. Hence the restrictions of the retained simple roots form
its base, with the same coroots and Cartan pairings.

Each retained ambient simple triple lies in its indicated ideal. Two simple split real Lie
algebras with matching Cartan matrices and specified simple triples admit an isomorphism
matching the triples by the presentation with Serre relations. Equality on the three
generators identifies the entire rank-one homomorphisms. Apply the preceding isogeny to this
isomorphism. More generally, two smooth homomorphisms on $\mathrm{SL}_2(\mathbb R)$ with the
same differential agree on all exponentials and hence on the connected group. This applies to
the prescribed maps after composition with the real-point homomorphism. $\square$

**Proposition (restriction of the double cover).** Let $f:H\to G$ be the map on real points of
the simple factor constructed above. Suppose $H$ is path connected and locally path connected.
Let $\widetilde G\to G$ and $\widetilde H\to H$ be the prescribed connected double covers.
Assume in each that a full root rotation has nonclosed lift exactly at the long roots or in
type $G_2$. The pullback of $\widetilde G$ to $H$ is connected precisely when the component
contains an ambient long simple root or the ambient system has type $G_2$. In that case it is
equivalent over $H$ to $\widetilde H$, with corresponding nontrivial kernel elements.
Otherwise its projection admits a continuous homomorphic section.

**Proof.** The equality of the prescribed simple rank-one maps identifies the return of each
lifted simple full rotation with its ambient return. The [[node:unitary_shimura.central_double_cover_definition|rotation criterion]] gives the test for
connectedness. On a connected component the common Cartan entries give the same ratios of
squared lengths along every edge. If the component contains an ambient long simple root, its
intrinsic long roots are therefore exactly its ambient long roots. An intrinsic triple edge
forces ambient type $G_2$. In ambient type $G_2$ the component is either a single
intrinsically long simple root or the entire system. Thus in the connected case the two covers
have identical returns on the simple generators. The difference-cover criterion identifies the
covers, and the equivalence preserves the unique nontrivial kernel element. A disconnected
double cover of a connected locally path-connected group projects isomorphically from its
identity component, providing the section. For these real Lie groups the connected prescribed
cover makes the base connected, and Lie charts give the path hypotheses. Equality of the real
Cartan entries implies equality of their integral values. $\square$

**Proposition (rotations and compact Cartan coefficients).** Let $Q$ be the identity component
of the pullback and $p:Q\to H$ its projection. Write $q:\widetilde H\to H$ for the prescribed
cover. There is a continuous surjective homomorphism $v:\widetilde H\to Q$ with $pv=q$.
Normalized rotations on the prescribed cover that integrate the specified rank-one maps
descend through $v$ with their addition, period and quarter-turn relations. If the rotations
generate the covering compact subgroup, their images generate the corresponding compact
inverse image. If the half-turns generate the covering Cartan, their images generate the
Cartan inverse image. For the coefficient assertions suppose the half-turns generate the
covering Cartan, the factor map matches the prescribed simple rank-one maps, and conjugation
by quarter-turns realizes root reflections up to reversal in both groups. For a split
restriction the ambient pseudospherical coefficient pulls back along the section to a trivial
compact Cartan action. For a connected restriction every irreducible subrepresentation of the
pulled-back genuine coefficient is genuine and excludes the eigenvalue $-1$ at every lifted
half-turn. Such a subrepresentation exists for a nonzero finite-dimensional coefficient and
finite compact Cartan.

**Proof.** For a connected restriction take $v$ inverse to the cover equivalence. For a split
restriction take $v=p^{-1}q$. In the former case the distinguished involution maps to the
ambient involution. Surjectivity and $pv=q$ give surjectivity on each compact and Cartan
inverse image. Homomorphisms preserve the rotation addition law, the $4\pi$ period and the
quarter-turn identities. The images project to the prescribed base rotations and are smooth
for the stated finite-dimensional Lie structures. Generation descends. In the split case $p$
is injective, so each half-turn in $Q$ squares to one because it projects to the rank-one
image of the matrix $-1$.

For simple roots, uniqueness of lifts matches source rotations with ambient rotations.
Conjugation by quarter-turns and their inverses extends this to all roots by simple
reflections, up to reversal of the rotation parameter. Thus half-turns map to ambient
half-turns or their inverses. Inversion preserves exclusion of the eigenvalue $-1$. A
square-one operator with this exclusion acts trivially, proving the split assertion on
generators. Its irreducible subrepresentations are scalar trivial, since every line is
invariant. For a connected restriction an injective intertwiner preserves eigenvectors and the
action of the distinguished involution by $-1$. Existence follows from complete reducibility
for the finite Cartan. $\square$

**Proposition (transport of the distinguished constituent).** Let $p:Q\to H$ and $q:\widetilde
H\to H$ be any two coverings identified by a topological group isomorphism $e:Q\to\widetilde
H$ over $H$. Let $B,K,M=B\cap K$ be the Borel, compact and compact Cartan subgroups. Assume
the hypotheses of the pseudospherical compact extension theorem on $\widetilde H$, and give
$p^{-1}(K)$ its finite-dimensional Lie group structure with the subgroup topology. Every
irreducible representation of $p^{-1}(M)$ that is genuine and excludes $-1$ at the transported
half-turns extends on the same space to a smooth irreducible representation of $p^{-1}(K)$ of
level at most $1/2$.

Suppose further that both Borel inverse images retract onto their compact Cartans, that the
retraction on $q^{-1}(B)$ is continuous with discrete target, and that the retraction on
$p^{-1}(B)$ has connected kernel. If both logarithms come from the same base logarithm, the
normalized inducing actions agree under $e$ at the same parameter and positive-root half-sum.
For finite-dimensional Lie covers, matched compact types then select distinguished
constituents with equivalent unitarizability conditions. Independently, for a split factor
with corresponding retractions and logarithms and scalar trivial selected Cartan coefficient
up to equivalence, its distinguished constituent and the ordinary spherical constituent of its
base have equivalent unitarizability conditions at the same parameter.

**Proof.** The restrictions of $e$ to the Cartan and compact inverse images commute with their
inclusions. Transport the Cartan action to $\widetilde H$, apply the compact extension theorem
there, and pull back the extension. The compact isomorphism is smooth and intertwines the
infinitesimal rotation operators, preserving the level bound. On the Borel inverse image the
second retraction composed with $e$ kills the connected kernel of the first, since its target
is discrete. Both agree via $e$ on the Cartan, so the retractions correspond. Their finite
Cartan factors and their common logarithmic factors therefore give the same normalized action.

Pullback of induced functions by the smooth group isomorphism intertwines the compact actions
and, by the chain rule, the complexified infinitesimal actions. A change of coefficient by an
intertwining isomorphism acts pointwise on these functions. These maps identify the
corresponding compact-type occurrences in the simple subquotients and transport their
invariant positive forms. For a connected restriction apply this to the genuine half-turn
coefficient just proved and its compact extension. The compact Cartan as a Borel intersection
has the same generating half-turns. For a split restriction use $p:Q\simeq H$ and the scalar
equivalence of the chosen irreducible coefficient. The trivial compact extension is smooth and
irreducible of level zero. In either case the Cartan retraction theorem yields the
distinguished subquotient for that coefficient at the given parameter. $\square$

**Proposition (the Cartan comparison on a simple factor).** Label the corresponding simple roots
of a component by $i$. Write $c_{ij}$ for its ordinary Cartan entries and $d_i$ for the
multiplier, equal to two at a metaplectic simple root and one otherwise. The associated entries
satisfy $d_i c^\sharp_{ij}=d_j c_{ij}$. When the restricted ambient cover is connected, the
intrinsic and ambient associated entries coincide. For a split restriction the ambient
associated entries coincide with the ordinary entries of the factor. In both cases the Cartan
square of the factor and ambient comparison maps commutes.

**Proof.** On a connected restriction the preceding rotation comparison identifies the intrinsic
multipliers with the ambient ones on the component. The ordinary entries agree with the ambient
submatrix. Division by $d_i$ in the displayed identity gives the first assertion. For a split
restriction all the ambient multipliers on the component are one, proving the second. In the
prescribed Cartan square each composite takes a matched simple coroot to the same multiple of
its ambient coroot. The simple coroots form a basis of the factor Cartan. $\square$

**Proposition (transport of the spherical parameter).** Let $\mathfrak g_i$ be split simple real
Lie algebras with Cartans $\mathfrak a_i$ and matching Cartan matrices. Let $e_{\mathfrak
a}:\mathfrak a_1\to\mathfrak a_2$ take each simple coroot to its counterpart. It extends to a
Lie algebra isomorphism. For the split torus tangent identifications
$c_i:\operatorname{Lie}(A_i)\to\mathfrak a_i$, write $F=c_1^{-1}e_{\mathfrak a}^{-1}c_2$. At the
prescribed spherical realizations of [[result:4.20]], a complex parameter $\lambda$ belongs to the
first complementary series $U_1$ exactly when $\lambda F$ belongs to the second, $U_2$.

**Proof.** Choose simple root triples with the specified coroots. Their common Cartan matrix
gives the isomorphism by the presentation by simple generators and Serre relations. It agrees
with $e_{\mathfrak a}$ on a basis. The inverse Cartan restriction in torus coordinates is
therefore $F$.

To identify the spherical families in [[result:4.20]] with the prescribed geometric ones, fix the
Borel and compact subgroups. The Borel tangent image determines the positive roots. Two smooth
Borel logarithms with the same differential on the Cartan after change of coordinates have equal
differentials everywhere, since each positive root vector is a bracket and the logarithms are
additive characters. Their difference factors through the finite component group of the Borel
and hence vanishes in the real vector target. In the finite-positive factorization the Borel
logarithm equals the torus logarithm of the Borel projection. Indeed its finite torus factor has
square one and contributes zero. The geometric torus projection is continuous on the closed real
Borel subgroup and smooth as a continuous Lie group homomorphism, so this argument applies to
its logarithm. The normalized inducing characters now coincide in the given coordinates. The
resulting identification of principal series preserves the compact type and the differentiated
action. This proves the claimed transport. $\square$

**Corollary (comparison of the constituents).** Let $u_1:W'\to W$ and $u_2:\mathfrak a_2\to Y$
be the factor Cartan inclusions, and let $D_1:\mathfrak a_1\to W'$ and $D:Y\to W$ be the
intrinsic and ambient comparison maps. Suppose $D u_2=u_1D_1e_{\mathfrak a}^{-1}$. For any
$\nu\in\operatorname{Hom}_{\mathbb R}(W,\mathbb C)$ one has
$$
\nu u_1D_1c_1\in U_1\quad\Longleftrightarrow\quad \nu D u_2c_2\in U_2 .
$$
For a nonsplit restriction let $U_0$ denote the genuine complementary series in
$\operatorname{Hom}_{\mathbb R}(W',\mathbb C)$. Suppose that for every real-valued $\eta$ one
has $\eta\in U_0$ if and only if $\eta D_1c_1\in U_1$. Whenever $\nu u_1$ is real-valued, the
condition on the right of the displayed equivalence is equivalent to $\nu u_1\in U_0$.

**Proof.** Composition with $F$ takes the parameter on the left to the one on the right. Apply
spherical transport, followed in the nonsplit case by the real-parameter hypothesis at $\eta=\nu
u_1$. For a split restriction the first factor is the original linear group and $D_1$ is its
identity Cartan map. $\square$

**Proposition (centres and component parameters).** Let $\nu$ be an ambient parameter with
dominant imaginary part, $\Delta_0$ the simple roots whose coroots it annihilates in imaginary
part, and $\mathfrak z$ the centre of the imaginary-parameter Levi algebra. In the split Cartan
the component coroot spans and $\mathfrak z$ form a direct sum. The parameter on each component
span is real. The element $H_\nu$ of the ambient Cartan, defined by
$\kappa(H_\nu,X)=\operatorname{Im}\nu(X)$ on the ambient Cartan, belongs to $\mathfrak z$. A
root $\alpha$ restricts to zero on $\mathfrak z$ exactly when
$\operatorname{Im}\nu(\alpha^\vee)=0$.

If a Cartan isomorphism $D$ identifies the two bases and takes matched roots and coroots to
nonzero multiples in the dual and primal directions, it identifies the central Cartans. A
parameter and its pullback $\nu D$ are purely imaginary on their respective centres
simultaneously. Under the positive coroot multipliers of the comparison, $D$ identifies the
vanishing subdiagrams, their connected components, and the restricted real parameters.

**Proof.** Differentiating a matched rank-one homomorphism on its diagonal generator sends each
simple factor coroot to its retained ambient coroot. These coroots form a basis for the factor
Cartan and give its range. Dominance identifies the vanishing subsystem with that generated by
$\Delta_0$, so the earlier Cartan decomposition gives the direct sum. The imaginary part
vanishes on each component basis. The centre is the common kernel of the vanishing roots. A root
vanishes at $H_\nu$ precisely when its coroot has zero imaginary parameter, by the Killing-form
root-coroot identity. Thus $H_\nu$ belongs to the common kernel, and any root vanishing on the
centre vanishes at $H_\nu$. The converse holds by the definition of the common kernel.

The coroot scaling preserves vanishing of the imaginary parameter. The dual root scaling
identifies the kernels of corresponding roots and hence their intersections. Since the central
parameters are related by pullback along an isomorphism, their real parts vanish simultaneously.
Scaling by nonzero factors also preserves the vanishing of Cartan entries, hence adjacency in
the Dynkin diagram. On each matched component the coroot basis identifies the two spans and
restriction gives the claimed parameter identity. $\square$
