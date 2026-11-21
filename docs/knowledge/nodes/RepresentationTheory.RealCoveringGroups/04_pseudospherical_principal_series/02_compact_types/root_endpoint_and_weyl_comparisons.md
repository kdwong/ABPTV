---
id: unitary_shimura.root_endpoint_and_weyl_comparisons
title: The prescribed endpoint commutator and generation of Weyl invariance
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.integrated_root_rotation_periods
  - unitary_shimura.pseudospherical_types
  - unitary_shimura.connected_rank_one_rotation_period
  - unitary_shimura.algebraic_cartan_lie_comparison
  - unitary_shimura.ambient_cartan_root_normalization
  - tori.split_torus_scheme
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootEndpointCommutator
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylGeneration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicNormalizerQuotient
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerTorusAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerRootLinearAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerWeylGeneration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactNormalizerInvariance
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootChambers
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLocalChart
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootCurves
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootCurveTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointTangent
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootProduct
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusMatrix
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexRootSubgroups
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanChamberStabilizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticCartanParity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticRootLengths
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoverMonodromy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneFundamentalGroup
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CWCoveringSections
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FlagCoveringEndpoints
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticEndpointExistence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanRetraction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalExponentialTorus
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicMatrixPolar
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedMetaplecticEndpoint
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFlagComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2BruhatCell
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanRank
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerWeylReflectionComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPetiteWeyl
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringNormalizerQuarterGeneration
  declarations:
    - Langlands.RealCoveringGroups.exists_compactNormalizerQuotient_equiv_rootWeylGroup
    - Langlands.RealCoveringGroups.exists_coveringNormalizer_quarter_generators
    - Langlands.RealCoveringGroups.exists_weylGroup_equiv_of_reflection_generators
    - Langlands.RealCoveringGroups.closure_eq_top_of_generating_quotient
    - Langlands.RealCoveringGroups.characterRealUnit_cocharacterRealMap_of_eq_zpow
    - Langlands.RealCoveringGroups.characterRealUnit_mul
    - Langlands.RealCoveringGroups.characterRealUnit_trivial
    - Langlands.RealCoveringGroups.exists_addSubgroup_characterTangentFunctional_trivial
    - Langlands.RealCoveringGroups.exists_addSubgroup_normalizedRootGenerator_sign_of_fixed_torus_point
    - Langlands.RealCoveringGroups.exists_addSubgroup_normalizedRootGenerator_sign_of_torus_point
    - Langlands.RealCoveringGroups.proj_prescribedRootElements_mem_center_and_ne_one_of_pairing
    - Langlands.RealCoveringGroups.realPointsDimension_le_of_splitCartan_basis
    - Langlands.RealCoveringGroups.exists_endpoint_sq_eq_kernel_of_generates_of_card_le
    - Langlands.RealCoveringGroups.prescribedRootElements_sq_criterion_of_algebraic_cartan
    - Langlands.RealCoveringGroups.rankOneRotation_monodromy_of_algebraic_cartan
    - Langlands.RealCoveringGroups.isMetaplecticRankOneMap_criterion_of_algebraic_cartan
    - Langlands.RealCoveringGroups.exists_realPoint_posDef_sqrt_mem_connectedComponent
    - Langlands.RealCoveringGroups.cartanFixedSubgroup_connectedComponent_of_algebraic_matrix
    - Langlands.RealCoveringGroups.commutatorElement_root_endpoints
    - Langlands.RealCoveringGroups.commutatorElement_prescribedRootElements
    - Langlands.RealCoveringGroups.normalizedRootGenerator_lieAdjoint_eq_smul_of_upper_root
    - Langlands.RealCoveringGroups.normalizedRootRotation_conj_of_upper_root_sign
    - Langlands.RealCoveringGroups.commute_prescribedRootElements_iff_lieAdjoint
    - Langlands.RealCoveringGroups.mem_coveringCartan_center_iff_lieAdjoint
    - Langlands.RealCoveringGroups.commute_rootRotation_of_mem_coveringCartan_center
    - Langlands.RealCoveringGroups.quarterRotation_conj_eq_endpoint_mul_of_neg_lieAdjoint
    - Langlands.RealCoveringGroups.quarterRotation_conj_eq_ite_of_lieAdjoint
    - Langlands.RealCoveringGroups.lieAdjoint_prescribedRootElement_eq_ite_pairingIn
    - Langlands.RealCoveringGroups.nonempty_equiv_comp_conj
    - Langlands.RealCoveringGroups.nonempty_equiv_comp_of_mem_closure
    - Langlands.RealCoveringGroups.nonempty_equiv_comp_of_quotient_generators
    - Langlands.RealCoveringGroups.compactNormalizerConj
    - Langlands.RealCoveringGroups.nonempty_equiv_comp_of_compactNormalizer_generators
    - Langlands.RealCoveringGroups.nonempty_equiv_comp_of_coveringNormalizer_generators
    - Langlands.RealCoveringGroups.normalizerQuotientMap
    - Langlands.RealCoveringGroups.normalizerQuotientMap_injective
    - Langlands.RealCoveringGroups.normalizerQuotientComapEquiv
    - Langlands.RealCoveringGroups.exists_torus_restriction_of_mem_realNormalizer
    - Langlands.RealCoveringGroups.mem_realNormalizer_of_torus_conjugationIso
    - Langlands.RealCoveringGroups.comap_complexPoints_subgroupSchemePoints
    - Langlands.RealCoveringGroups.complexPoint_mem_normalizer_of_mem_realNormalizer
    - Langlands.RealCoveringGroups.realNormalizerQuotientToComplex
    - Langlands.RealCoveringGroups.realNormalizerQuotientToComplex_injective
    - Langlands.RealCoveringGroups.exists_common_point_of_isDominant
    - Langlands.RealCoveringGroups.mem_torus_of_mem_normalizer_of_dominant_product
    - Langlands.RealCoveringGroups.mem_torus_of_mem_normalizer_of_dominant_product_and_matrix_support
    - Langlands.RealCoveringGroups.exists_simpleReflection_word_of_regular
    - Langlands.RealCoveringGroups.quotient_closure_eq_top_of_positive_stabilizer
    - Langlands.RealCoveringGroups.quotient_closure_eq_top_of_positive_linear_stabilizer
    - Langlands.RealCoveringGroups.regular_eq_zero_of_vanish_on_open
    - Langlands.RealCoveringGroups.isDominant_of_open_realPoints_range
    - Langlands.RealCoveringGroups.isDominant_complexification_of_open_realPoints_range
    - Langlands.RealCoveringGroups.irreducibleSpace_complexification_of_geometricallyConnected
    - Langlands.RealCoveringGroups.isDominant_scalarExtension_of_open_realPoints_range
    - Langlands.RealCoveringGroups.irreducibleSpace_scalarExtension_of_geometricallyConnected
    - Langlands.RealCoveringGroups.exists_algebraic_curve_of_lie_eq_smul
    - Langlands.RealCoveringGroups.exists_factor_of_comp_polynomial_infinite_realPoints
    - Langlands.RealCoveringGroups.exists_algebraic_curve_of_lie_eq_smul_over_algebras
    - Langlands.RealCoveringGroups.algebraic_curve_eq_finite_exp_of_lie_eq_smul
    - Langlands.RealCoveringGroups.algebraic_curve_conj_complexPoint_of_lieAdjoint_eq_smul
    - Langlands.RealCoveringGroups.exists_bracket_eq_smul_of_algebraicAdjointRoot
    - Langlands.RealCoveringGroups.algebraic_curve_eval_dualNumber_eq_realPointTangent
    - Langlands.RealCoveringGroups.algebraic_curve_conj_complexPoint_of_conj_tangent
    - Langlands.RealCoveringGroups.exists_algebraic_curve_conj_complexPoint_of_normalizer_weight
    - Langlands.RealCoveringGroups.algebraic_curve_eval_neg_eq_inv
    - Langlands.RealCoveringGroups.orderedRootProduct
    - Langlands.RealCoveringGroups.orderedRootProduct_eval
    - Langlands.RealCoveringGroups.isDominant_complexification_orderedRootProduct
    - Langlands.RealCoveringGroups.exists_dominant_orderedRootProduct_of_root_vectors
    - Langlands.RealCoveringGroups.complex_rootProductSource_finiteType_irreducible
    - Langlands.RealCoveringGroups.complexPointEquiv
    - Langlands.RealCoveringGroups.complexPointEquiv_natural
    - Langlands.RealCoveringGroups.complexPointMulEquiv
    - Langlands.RealCoveringGroups.diagonal_splitTorus_points_of_diagonal_squares
    - Langlands.RealCoveringGroups.exists_splitTorus_matrix_weight_basis
    - Langlands.RealCoveringGroups.exists_closedImmersion_diagonal_on_splitTorus
    - Langlands.RealCoveringGroups.exists_perm_of_conjugates_diagonal
    - Langlands.RealCoveringGroups.exists_realPoint_factor_of_complexPoint_factor
    - Langlands.RealCoveringGroups.existsUnique_torus_conjugationIso_of_mem_complexNormalizer
    - Langlands.RealCoveringGroups.complexNormalizerTorusAction
    - Langlands.RealCoveringGroups.complexNormalizerTorusAction_apply
    - Langlands.RealCoveringGroups.complexNormalizerQuotientTorusAction
    - Langlands.RealCoveringGroups.realPointTangentDualAut
    - Langlands.RealCoveringGroups.complexNormalizerQuotientLinearAction
    - Langlands.RealCoveringGroups.complexNormalizerQuotientLinearAction_character
    - Langlands.RealCoveringGroups.complexNormalizerQuotientLinearAction_bijOn_differentiatedAdjointRoots
    - Langlands.RealCoveringGroups.complexNormalizerQuotientRootSpanAction
    - Langlands.RealCoveringGroups.complexNormalizerQuotientLinearAction_real_reflection_apply
    - Langlands.RealCoveringGroups.exists_generators_compactNormalizerQuotient_of_normalized_reflections
    - Langlands.RealCoveringGroups.exists_generators_compactNormalizerQuotient_of_derived_coroot_reflections
    - Langlands.RealCoveringGroups.original_pseudospherical_weyl_invariance
    - Langlands.RealCoveringGroups.complexNormalizerTorusAction_eq_of_real_conjugationIso
    - Langlands.RealCoveringGroups.exists_real_imaginary_tangent_of_complex_conj_weight
    - Langlands.RealCoveringGroups.bijOn_algebraicAdjointRoots_of_complex_conj
    - Langlands.RealCoveringGroups.exists_complex_scalar_of_complex_conj_root_tangent
    - Langlands.RealCoveringGroups.complexNormalizerTorusAction_bijOn_algebraicAdjointRoots
    - Langlands.RealCoveringGroups.existsUnique_real_imaginary_tangent
    - Langlands.RealCoveringGroups.real_imaginary_tangent_conjugation
    - Langlands.RealCoveringGroups.real_imaginary_tangent_of_real_adjoint_eigenvalue
    - Langlands.RealCoveringGroups.mem_complexTorus_of_mem_normalizer_of_root_curves
    - Langlands.RealCoveringGroups.mem_complexTorus_of_normalizes_positive_root_curves
    - Langlands.RealCoveringGroups.mem_complexTorus_of_preserves_positive_algebraicRoots
    - Langlands.RealCoveringGroups.prescribedRootElements_conj_of_cartanInteger
    - Langlands.RealCoveringGroups.prescribedRootElements_conj_eq_ite_even
    - Langlands.RealCoveringGroups.prescribedRootElements_sq_eq_of_root_transport
    - Langlands.RealCoveringGroups.prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
    - Langlands.RealCoveringGroups.sq_eq_one_of_signed_conjugations
    - Langlands.RealCoveringGroups.sq_eq_sq_of_mutual_inversion
    - Langlands.RealCoveringGroups.exists_odd_even_pairingIn_of_short
    - Langlands.RealCoveringGroups.endpoint_sq_eq_one_of_short
    - Langlands.RealCoveringGroups.endpoint_sq_eq_sq_of_odd_pairings
    - Langlands.RealCoveringGroups.endpoint_sq_eq_sq_of_rootLength_eq
    - Langlands.RealCoveringGroups.endpoint_sq_eq_kernel_iff_long_of_exists
    - Langlands.RealCoveringGroups.endpoint_sq_eq_sq_of_isG2
    - Langlands.RealCoveringGroups.monodromyPerm_projected_path_apply_identity
    - Langlands.RealCoveringGroups.monodromyPerm_projected_path_eq_one_iff
    - Langlands.RealCoveringGroups.exists_monodromyPerm_ne_one_of_pathConnected
    - Langlands.RealCoveringGroups.exists_monodromyPerm_ne_one_of_closure_range
    - Langlands.RealCoveringGroups.exists_rotation_square_eq_kernel_of_projected_loops_generate
    - Langlands.RealCoveringGroups.rotation_square_eq_kernel_of_projected_loop_generates
    - Langlands.RealCoveringGroups.isMetaplecticRankOneMap_of_fundamentalGroup_surjective
    - Langlands.RealCoveringGroups.zpowers_sl2_rotation_loop_eq_top
    - Langlands.RealCoveringGroups.exists_covering_section_of_oneSkeleton
    - Langlands.RealCoveringGroups.bijective_of_covering_section_oneSkeleton
    - Langlands.RealCoveringGroups.bijective_of_CW_oneCell_lifts
    - Langlands.RealCoveringGroups.subgroup_eq_of_lifted_CW_oneCells
    - Langlands.RealCoveringGroups.exists_homeomorph_coveringCompactFlag
    - Langlands.RealCoveringGroups.natCard_cover_preimage
    - Langlands.RealCoveringGroups.natCard_le_two_pow_of_commuting_involutions
    - Langlands.RealCoveringGroups.exists_endpoint_sq_eq_kernel_of_generates
    - Langlands.RealCoveringGroups.exists_endpoint_sq_eq_kernel_of_flag_cells
    - Langlands.RealCoveringGroups.exists_continuous_lift_sq
    - Langlands.RealCoveringGroups.connectedSpace_cover_preimage_of_square_polar_factor
    - Langlands.RealCoveringGroups.exists_realPoint_of_diagonalExponential_of_integerPoints
    - Langlands.RealCoveringGroups.connectedSpace_preimage_cartanFixedSubgroup_of_algebraic_matrix
    - Langlands.RealCoveringGroups.natCard_compactCartanIntersection_eq_two_pow
    - Langlands.RealCoveringGroups.exists_homeomorph_compactFlag_of_mul_mem_nhds
    - Langlands.RealCoveringGroups.sl2UpperTriangular
    - Langlands.RealCoveringGroups.sl2OpenBruhatCellHomeomorph
    - Langlands.RealCoveringGroups.exists_sl2BruhatCell_halfRotation
    - Langlands.RealCoveringGroups.closure_rootEndpoints_eq_closure_simple
    - Langlands.RealCoveringGroups.prescribedRootElements_conj_eq_ite_pairingIn
    - Langlands.RealCoveringGroups.prescribedRootElements_sq_reflectionPerm
    - Langlands.RealCoveringGroups.prescribedRootElements_sq_criterion
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Lemma 4.5, p. 710, Lemma 4.8, p. 711, and Lemma 4.11(3), pp. 712–713
    - artifact: adams-nonlinear-covers-2004
      locator: Theorems 1.5–1.6 and Section 5
    - artifact: milne-algebraic-groups-2022
      locator: Theorem 21.37 and Corollaries 21.38–21.39
---

# The prescribed endpoint commutator and generation of Weyl invariance

**Proposition.** Let \(\alpha\) be a character and \(c\) a cocharacter of
the original split torus, and suppose that \(\alpha\circ c\) is the
\(n\)-th power map, where \(n\in\mathbb Z\). On real points,
\(\alpha_{\mathbb R}(c_{\mathbb R}(t))=t^n\) for every \(t\in\mathbb R^\times\).
If a compact Cartan element acts on the upper root vector by a sign,
then conjugation by a lift of that element carries the normalized
rotation to the same rotation with its parameter multiplied by that sign.

Let \(x,y\) be two prescribed root endpoints and let \(z\) be the
kernel involution in the covering Cartan. Suppose that each endpoint
whose square differs from \(z\) is central. Suppose further that
\(yxy^{-1}=x\) when \(\alpha_{\mathbb R}(c_{\mathbb R}(-1))=1\) and
\(yxy^{-1}=x^{-1}\) otherwise. Then
\[
[x,y]=
\begin{cases}
z^n & \text{if }x^2=y^2=z,\\
1 & \text{otherwise}.
\end{cases}
\]

**Proof.** The evaluation formula is obtained by taking real points
of the composite of the two original morphisms. The compact generator
is the sum of the upper root vector and its image under the Cartan
involution. The compact adjoint action commutes with the involution,
so both summands acquire the same sign. Naturality of the exponential
and uniqueness of the identity-based covering lift give the asserted
conjugation of the rotation.

If either square differs from \(z\), centrality gives a trivial commutator.
When both squares equal \(z\), the displayed conjugation relation gives
\([y,x]=1\) for even \(n\) and \([y,x]=x^{-2}=z\) for odd \(n\).
Inversion gives the same formula for \([x,y]\) because \(z^2=1\).
For the prescribed rotations, the square criterion identifies the first
case with metaplecticity of both rank-one maps. The nonmetaplectic
centrality theorem supplies the centrality hypotheses. The upper-root
weight comparison at the projected coroot endpoint supplies the sign.
\(\square\)

**Proposition.** Let \(\rho\) be a representation of a group \(M\).
If composition by every member of a set of automorphisms \(S\) of
\(M\) preserves the isomorphism class of \(\rho\), then composition
by any member of the subgroup generated by \(S\) preserves that class.

**Proof.** Precomposition preserves equivalences. Thus the automorphisms
preserving the class of \(\rho\) contain the identity and are closed under
composition and inversion. The subgroup generated by \(S\) is contained
in this subgroup. An inner automorphism is intertwined by the action
of its conjugating element. In a quotient whose kernel acts by inner
automorphisms, the chosen lifts of generators together with the kernel
generate the original group. Applying the same argument to these lifts
gives invariance for every representative. \(\square\)

## The original normalizer quotients

**Proposition.** Let \(\mathbf G\) be an affine algebraic group over \(\mathbb R\) and let \(\mathbf A\) be a closed split torus in \(\mathbf G\). Put \(G=\mathbf G(\mathbb R)\), \(A=\mathbf A(\mathbb R)\), and let \(K\leq G\). Scalar extension induces an injective homomorphism
\[
N_K(A)/(K\cap A)\longrightarrow
N_{\mathbf G(\mathbb C)}(\mathbf A(\mathbb C))/\mathbf A(\mathbb C).
\]
If \(p:E\to G\) is surjective, it identifies the quotient of the normalizer of \(p^{-1}(A)\) in \(p^{-1}(K)\) by \(p^{-1}(K\cap A)\) with \(N_K(A)/(K\cap A)\).

**Proof.** If \(n\in N_G(A)\), conjugation by \(n\) and by \(n^{-1}\) send every real square of \(\mathbf A\) into \(\mathbf A\). The squares are Zariski dense in the split torus. The conjugation morphisms therefore restrict to inverse automorphisms of the closed torus scheme. In particular the complex point of \(n\) normalizes \(\mathbf A(\mathbb C)\). If that point belongs to \(\mathbf A(\mathbb C)\), each regular function in the defining ideal vanishes at the complex point. Injectivity of \(\mathbb R\hookrightarrow\mathbb C\) implies that each such function vanishes at \(n\), so \(n\in A\). This gives the asserted injection. Conversely, an algebraic conjugation isomorphism of \(\mathbf A\) induces a bijection on its real points, so its conjugating element belongs to \(N_G(A)\).

For the second assertion, surjectivity of \(p\) gives \(N_E(p^{-1}(A))=p^{-1}(N_G(A))\). Thus \(p\) induces a surjection of the normalizer quotients. Its kernel is trivial because the denominator of the source is the full inverse image of the denominator of the target. \(\square\)

Conjugation by \(N_K(A)\) preserves \(K\cap A\), and every element of \(K\cap A\) induces an inner automorphism of that intersection. Thus the preceding invariance argument applies to the action of this quotient on representation classes once its generators are given. The comparison below identifies the full complex normalizer quotient with the compact quotient using representatives of the simple reflections. [Milne, Theorem 21.37 and Corollaries 21.38–21.39](https://www.jmilne.org/math/Books/iAG2022.pdf#page=446)

**Lemma.** Let \(X\) be a scheme over \(\mathbb R\) and put \(X_{\mathbb C}=X\times_{\operatorname{Spec}\mathbb R}\operatorname{Spec}\mathbb C\). Projection induces a bijection \(X_{\mathbb C}(\mathbb C)\simeq X(\mathbb C)\), natural in \(X\). If \(X\) is a group scheme, the bijection is an isomorphism of groups.

**Proof.** For a morphism \(\operatorname{Spec}\mathbb C\to X\) over \(\mathbb R\), that morphism and the identity of \(\operatorname{Spec}\mathbb C\) determine a unique point of the pullback over \(\mathbb C\). Projection to \(X\) inverts this construction. Composition with a morphism over \(\mathbb R\) commutes with projection, giving naturality. The pullback functor preserves products in the slice category, so multiplication of points is preserved. \(\square\)

**Lemma.** Let \(k\) be an algebraically closed field. Let \(X,Y,Z\) be irreducible \(k\)-schemes, with \(X\) and \(Y\) locally of finite type over \(k\). If \(f:X\to Z\) and \(g:Y\to Z\) are dominant, then \(f(X(k))\cap g(Y(k))\) is nonempty.

**Proof.** By dominance, the generic points of \(X\) and \(Y\) both map to the generic point of \(Z\). Thus \(X\times_Z Y\) is nonempty. The projection to \(X\) is locally of finite type by base change, since \(Y\) is locally of finite type over \(k\). Hence \(X\times_Z Y\) is locally of finite type over \(k\). A closed point of this nonempty scheme has residue field \(k\). Its two projections give the desired points. \(\square\)

**Proposition.** Let \(\mathbf G\) be an algebraic group with irreducible underlying scheme over an algebraically closed field \(k\). Let \(T,B,U,V\) be subgroups of \(\mathbf G(k)\) with \(B=TV\), \(B\cap U=\{1\}\), and \(T\cap V=\{1\}\). Suppose \(T\) normalizes \(U\) and \(V\), and the identity is the only element of either \(U\) or \(V\) commuting with every element of \(T\). Suppose a dominant morphism \(f:X\to\mathbf G\), with \(X\) irreducible and locally of finite type over \(k\), satisfies \(f(X(k))\subseteq BU\). Then every element of \(\mathbf G(k)\) normalizing both \(T\) and \(U\) belongs to \(T\).

**Proof.** Let \(n\) normalize \(T\) and \(U\). By the lemma applied to \(f\) and the composite of \(f\) with right translation by \(n\), there are \(b_1,b_2\in B\) and \(u_1,u_2\in U\) satisfying \(b_1u_1=b_2u_2n\). It follows that
\[
n=(b_2^{-1}b_1)(u_1n^{-1}u_2^{-1}n)\in BU.
\]
Write \(n=bu\) with \(b\in B\) and \(u\in U\). For any \(t\in T\), the element \(d=ntn^{-1}\) belongs to \(T\), and
\[
(bt)^{-1}(db)=t^{-1}ut\,u^{-1}\in B\cap U.
\]
Thus \(u\) commutes with \(T\), and \(u=1\). Write \(n=tv\) with \(t\in T\) and \(v\in V\). The same calculation, with the subgroups \(T,V\) in place of \(B,U\), gives \(v=1\). Therefore \(n\in T\). \(\square\)

**Corollary.** In the preceding proposition, suppose \(\mathbf G(k)\) has a faithful representation in \(\operatorname{GL}_d(k)\) in which \(T\) is diagonal. Write \(t_i\) for the \(i\)-th diagonal entry of \(t\in T\). Let \(w_1,\ldots,w_d\in\mathbb R\) satisfy the condition that for every pair \(i,j\) with \(w_i\ne w_j\), some \(t\in T\) has \(t_i\ne t_j\). Suppose that every \(u\in U\) satisfies \(u_{ij}=\delta_{ij}\) whenever \(w_i\le w_j\), and every \(v\in V\) satisfies \(v_{ij}=\delta_{ij}\) whenever \(w_j\le w_i\). Assume \(T\) normalizes \(U\) and \(V\). Then \(B=TV\) is a subgroup, the stated disjointness and centralizer conditions hold, and the conclusion applies whenever \(f(X(k))\subseteq BU\).

**Proof.** Since \(T\) normalizes \(V\), the set \(TV\) is a subgroup. For \(b=tv\in TV\) and \(w_i>w_j\), one has \(b_{ij}=t_i v_{ij}=0\). Thus an element of \(B\cap U\) has all the entries of the identity. An element of \(T\cap V\) is diagonal with every diagonal entry equal to one. If \(u\in U\) commutes with every \(t\in T\), then \((t_i-t_j)u_{ij}=0\) for all \(i,j\) and all \(t\in T\). For \(w_i>w_j\), choose \(t\) with \(t_i\ne t_j\) to obtain \(u_{ij}=0\). The remaining entries of \(u\) equal those of the identity by hypothesis. Reversing the order of the \(w_i\) gives the same conclusion for \(V\). Faithfulness gives the corresponding statements in \(\mathbf G(k)\). \(\square\)

**Lemma.** Suppose \(k\) is an extension field of \(\mathbb R\), and set \(H=\operatorname{diag}(w_1,\ldots,w_d)\) for \(w_i\in\mathbb R\). If a nilpotent matrix \(D\in M_d(k)\) satisfies \([H,D]=cD\) with \(c>0\), then \(\exp(tD)_{ij}=\delta_{ij}\) whenever \(w_i\le w_j\), for every \(t\in k\). The subgroup generated by any family of such exponentials has the same entry condition.

**Proof.** The commutator identity gives \((w_i-w_j-c)D_{ij}=0\). Thus \(D_{ij}=0\) when \(w_i\le w_j\). If matrices \(X,Y\) both vanish at such entries, then so does \(XY\), since a nonzero summand \(X_{ia}Y_{aj}\) requires \(w_i>w_a>w_j\). It follows that every positive power of \(tD\) vanishes at these entries. The finite exponential therefore has the stated entries. The product \((I+X)(I+Y)\) has the same condition by expansion. Inverses of the generators have the same form, since \(\exp(tD)^{-1}=\exp(-tD)\). The entry condition passes to the generated subgroup. \(\square\)

**Corollary.** Let \(T\leq\operatorname{GL}_d(k)\) consist of diagonal matrices, and let \(S\subseteq\operatorname{GL}_d(k)\) be closed under inversion. Fix \(w_1,\ldots,w_d\in\mathbb R\) and suppose \(s_{ij}=\delta_{ij}\) whenever \(w_i\leq w_j\), for every \(s\in S\). The subgroup \(U\) generated by all \(tst^{-1}\) with \(t\in T\) and \(s\in S\) satisfies the same entry condition. It contains \(S\) and is normalized by \(T\) and by every element that normalizes \(T\) and preserves \(S\) under conjugation.

**Proof.** Conjugation by a diagonal matrix multiplies each entry by the ratio of the corresponding diagonal entries, so it preserves the required zeros and the diagonal entries. The set of conjugates is closed under inversion and contains \(S\). The preceding multiplication argument gives the entry condition for \(U\). If \(a\in T\), conjugation by \(a\) replaces \(t\) by \(at\) in each generator \(tst^{-1}\). If \(n\) normalizes \(T\) and preserves \(S\), its conjugation replaces \(t,s\) by \(ntn^{-1},nsn^{-1}\), respectively. In either case the set of generators is preserved, hence so is \(U\). \(\square\)

**Lemma.** Let \(\mathbf T\) be a split torus over \(\mathbb R\) and let \(j:\mathbf T\to\operatorname{GL}_{d,\mathbb R}\) be an algebraic homomorphism. Suppose \(j(t^2)\) is diagonal for every \(t\in\mathbf T(\mathbb R)\). Then \(j(q)\) is diagonal for every point \(q\) of \(\mathbf T\) over any commutative real algebra.

**Proof.** Each off-diagonal entry of \(j\) is a regular function on \(\mathbf T\). Choose a basis of the character lattice. The real square points have coordinates \((\mathbb R_{>0})^r\) in the corresponding split torus of rank \(r\). A Laurent polynomial that vanishes on this set is zero, since multiplication by a monomial reduces the assertion to a polynomial vanishing on a nonempty Euclidean open set. Thus every off-diagonal entry vanishes as a regular function. Evaluating these functions gives the conclusion over any real algebra. \(\square\)

**Lemma.** Let \(\mathbf T\) be a split torus over \(\mathbb R\) and let \(j:\mathbf T\to\operatorname{GL}_{d,\mathbb R}\) be an algebraic homomorphism. There are a basis \(v_1,\ldots,v_d\) of \(\mathbb R^d\) and algebraic characters \(\chi_1,\ldots,\chi_d\) of \(\mathbf T\) such that
\[
j(t)v_i=\chi_i(t)v_i
\qquad(t\in\mathbf T(\mathbb R),\ 1\leq i\leq d).
\]

**Proof.** For \(v\in\mathbb R^d\) and \(\ell\in(\mathbb R^d)^*\), the function \(t\mapsto\ell(j(t)v)\) is regular because it is a real linear combination of matrix entries of \(j\). The character decomposition for the split torus expresses every vector as a sum of vectors of algebraic character weight. These vectors span \(\mathbb R^d\), so a basis can be chosen among them. \(\square\)

**Corollary.** Let \(\mathbf T\) be a split torus in an affine real algebraic group \(\mathbf G\), and let \(j:\mathbf G\hookrightarrow\operatorname{GL}_{d,\mathbb R}\) be a closed immersion. There is a real change of basis for \(j\) in which the image of \(\mathbf T\) is diagonal over every commutative real algebra.

**Proof.** Apply the preceding lemma to the restriction of \(j\) to \(\mathbf T\). The change of basis gives an algebraic automorphism of \(\operatorname{GL}_{d,\mathbb R}\), so the resulting representation of \(\mathbf G\) is still a closed immersion. In the new basis the square real torus points are diagonal. The preceding separation argument for these points gives diagonality over every commutative real algebra. \(\square\)

**Lemma.** Let \(k\) be a field and let \(g\in\operatorname{GL}_d(k)\). There exists a permutation \(\sigma\in S_d\) such that, for every \(x,y\in k^d\) satisfying
\[
g\operatorname{diag}(x)g^{-1}=\operatorname{diag}(y),
\]
one has \(y_{\sigma(i)}=x_i\) for every \(i\).

**Proof.** Since \(\det g\ne 0\), some summand in its expansion as a sum over \(S_d\) is nonzero. Let \(\sigma\) index that summand. Then \(g_{\sigma(i),i}\ne 0\) for every \(i\). The \((\sigma(i),i)\) entry of \(g\operatorname{diag}(x)=\operatorname{diag}(y)g\) is \(g_{\sigma(i),i}x_i=y_{\sigma(i)}g_{\sigma(i),i}\). Cancellation proves the claim. \(\square\)

**Proposition.** Let \(\mathbf G\) be an affine algebraic group over \(\mathbb R\) and let \(\mathbf T\subseteq\mathbf G\) be a closed split torus. For every \(n\in N_{\mathbf G(\mathbb C)}(\mathbf T(\mathbb C))\), there is a unique algebraic group automorphism \(s_n\) of \(\mathbf T\) over \(\mathbb R\) such that \(s_n(t)=ntn^{-1}\) for every \(t\in\mathbf T(\mathbb C)\). The assignment \(n\mapsto s_n\) induces a group homomorphism from \(N_{\mathbf G(\mathbb C)}(\mathbf T(\mathbb C))/\mathbf T(\mathbb C)\) to \(\operatorname{Aut}_{\mathbb R}(\mathbf T)\). If \(n\) is the scalar extension of a real point whose conjugation restricts to an algebraic automorphism of \(\mathbf T\), this restriction is \(s_n\).

**Proof.** Choose a closed embedding \(j:\mathbf G\hookrightarrow\operatorname{GL}_{d,\mathbb R}\) in which \(\mathbf T\) is diagonal. By the preceding lemma, one permutation \(\sigma\) describes the action of \(j(n)\) on the diagonal entries of \(j(t)\) for every \(t\in\mathbf T(\mathbb C)\). Let \(Q\) be the real permutation matrix sending the \(i\)-th standard basis vector to the \(\sigma(i)\)-th standard basis vector. Then
\[
Qj(t)Q^{-1}=j(ntn^{-1})
\qquad(t\in\mathbf T(\mathbb C)).
\]
The left-hand side is the value of a morphism \(\mathbf T\to\operatorname{GL}_{d,\mathbb R}\) over \(\mathbb R\). Each regular function vanishing on \(j(\mathbf T)\) pulls back to a regular function on \(\mathbf T\) vanishing on the squares of its real points. Indeed, the displayed identity gives zero after evaluation over \(\mathbb C\), and the evaluation at a real square lies in \(\mathbb R\). Separation by the real squares gives factorization through the closed immersion \(j|_{\mathbf T}\). The factor is a group homomorphism since its composite with \(j|_{\mathbf T}\) is a group homomorphism and a closed immersion is a monomorphism.

Morphisms of \(\mathbf T\) that agree on its complex points agree on its real squares by injectivity of scalar extension on real points, and hence are equal. Applying the construction to \(n^{-1}\) gives the inverse of the factor for \(n\), since their composites act as the identity on complex points. Uniqueness also gives \(s_{nm}=s_n\circ s_m\) and identifies \(s_n\) with the indicated restriction when \(n\) is real. The complex points of \(\mathbf T\) commute, so their conjugation action on \(\mathbf T\) is trivial. This gives the homomorphism on the quotient. \(\square\)

**Proposition.** Let \(\mathbf G\) be a smooth affine algebraic group over \(\mathbb R\), let \(A=\mathbb R[\mathbf G]\), and let \(\varepsilon:A\to\mathbb R\) be evaluation at the identity. Suppose \(q\in\mathbf G(\mathbb C[\epsilon]/(\epsilon^2))\) reduces to the identity modulo \(\epsilon\). Write its evaluation on \(a\in A\) as
\[
q(a)=\varepsilon(a)+\epsilon\,\delta(a).
\]
There are unique \(v,w\in\operatorname{Lie}(\mathbf G(\mathbb R))\) such that \(\operatorname{Re}\delta(a)=d a_1(v)\) and \(\operatorname{Im}\delta(a)=d a_1(w)\) for every \(a\in A\). Here \(d a_1\) is the differential at the identity of the regular function \(a\) evaluated on \(\mathbf G(\mathbb R)\). Conjugation of \(q\) by a point \(g\in\mathbf G(\mathbb R)\) replaces the two vectors by \(\operatorname{Ad}(g)v\) and \(\operatorname{Ad}(g)w\). If this conjugation multiplies the infinitesimal coefficient by \(c\in\mathbb R\), then \(\operatorname{Ad}(g)v=cv\) and \(\operatorname{Ad}(g)w=cw\).

**Proof.** Multiplicativity of evaluation gives
\[
\delta(ab)=\varepsilon(a)\delta(b)+\delta(a)\varepsilon(b).
\]
Since \(\varepsilon\) is real-valued, the same identity holds for both real and imaginary parts of \(\delta\). Each part, together with the constant coefficient \(\varepsilon\), therefore defines a point over \(\mathbb R[\epsilon]/(\epsilon^2)\) reducing to the identity. The real tangent comparison gives the unique \(v\) and \(w\). Conjugation by \(g\) is a morphism over \(\mathbb R\) fixing the identity. On evaluation of regular functions it acts by pullback, which commutes with taking the two parts of \(\delta\). Its differential is \(\operatorname{Ad}(g)\). Multiplication by a real scalar commutes with both parts, so uniqueness of the corresponding real tangents gives the last assertion. \(\square\)

**Proposition.** Retain the original smooth affine real group \(\mathbf G\), its closed split torus \(\mathbf T\), and the automorphism \(s_n\) of \(\mathbf T\) induced by a complex normalizer element \(n\). Let \(\Phi\) be the set of nontrivial algebraic characters of \(\mathbf T\) occurring in the adjoint representation on the real tangent Lie algebra of \(\mathbf G\). The map \(\chi\mapsto\chi\circ s_n^{-1}\) is a permutation of \(\Phi\). If the zero weight space is the tangent algebra of \(\mathbf T\) and the radical of the real tangent Lie algebra is central, conjugation by \(n\) sends the complex scalar extension of each real root line to the complex scalar extension of the transported real root line.

**Proof.** Let \(\chi\in\Phi\), choose a nonzero real tangent vector \(X\) of weight \(\chi\), and extend \(X\) to the complex dual numbers. The conjugated tangent vector \(Q=\operatorname{Ad}(n)X\) is nonzero. Put \(\chi'=\chi\circ s_n^{-1}\). For every \(t\in\mathbf T(\mathbb R)\), conjugation by \(t\) sends \(Q\) to \(\chi'(t)Q\). Indeed, \(n^{-1}tn=s_n^{-1}(t)\), and conjugation commutes with multiplication of the infinitesimal coefficient by a scalar. The number \(\chi'(t)\) is real. The real and imaginary tangent vectors of \(Q\) therefore have real adjoint weight \(\chi'\). At least one is nonzero, and \(\chi'\) is nontrivial because \(s_n\) is an automorphism. Thus \(\chi'\in\Phi\), and the argument for \(n^{-1}\) gives the inverse permutation.

Under the additional hypotheses, differentiation identifies the real \(\chi'\)-weight space with the corresponding one-dimensional real Lie root space. If \(Y\) is any nonzero real vector of weight \(\chi'\), write the real and imaginary parts of \(Q\) as \(rY\) and \(uY\), respectively, with \(r,u\in\mathbb R\). The dual-number coordinates give \(Q=(r+iu)Y\), and \(r+iu\ne0\) because \(Q\ne0\). This proves the assertion about root lines. \(\square\)

**Lemma.** Let \(\Phi\) be a finite reduced crystallographic root system in a real vector space spanned by its roots. Fix a base \(\Delta\) and its set of positive roots \(\Phi^+\). Let \(W_\Delta\) be the group generated by the reflections in the roots of \(\Delta\). For every real linear functional \(f\) nonzero on \(\Phi\), there is \(w\in W_\Delta\) such that
\[
\alpha\in\Phi^+ \quad\Longleftrightarrow\quad f(w\alpha)>0
\qquad(\alpha\in\Phi).
\]

**Proof.** The action on the finite set \(\Phi\) is faithful because \(\Phi\) spans the root space. Choose \(w\in W_\Delta\) maximizing \(\sum_{\alpha\in\Phi^+}f(w\alpha)\). For \(\beta\in\Delta\), the reflection \(s_\beta\) permutes \(\Phi^+\setminus\{\beta\}\) and sends \(\beta\) to \(-\beta\). Comparing the values at \(w\) and \(ws_\beta\) gives \(2f(w\beta)\geq 0\), hence \(f(w\beta)>0\). Every positive root is a nonzero sum of simple roots with nonnegative integral coefficients, so \(f\circ w\) is positive on \(\Phi^+\). It is negative on the negatives of those roots. \(\square\)

**Corollary.** Let \(D\) be a group acting by automorphisms of the root system in the lemma. Suppose every simple reflection is the action of a specified \(r_\beta\in D\), with \(\beta\in\Delta\). Let \(T\) be a normal subgroup of \(D\) containing every element preserving \(\Phi^+\). Then \(D/T\) is generated by the classes of the elements \(r_\beta\).

**Proof.** Let \(d\in D\). Take the linear functional \(\ell\) that is \(1\) on each simple root and apply the lemma to the composite of \(\ell\) with the action of \(d\). Lift the resulting \(w\) to a product \(v\) of the specified elements and their inverses. The action of \(dv\) preserves \(\Phi^+\), so \(dv\in T\). Thus the class of \(d\) is the inverse of the class of \(v\). \(\square\)

**Proposition.** Let \(\mathbf G\) be a smooth integral affine algebraic group over \(\mathbb R\). A regular function on \(\mathbf G\) vanishing on a nonempty open subset of \(\mathbf G(\mathbb R)\) is zero, where openness is for the topology induced by the evaluations of regular functions. Consequently a morphism \(f:X\to\mathbf G\) of affine real schemes is dominant if \(f(X(\mathbb R))\) contains a nonempty open set. If \(\mathbf G\) is smooth and geometrically connected, its integrality follows and \(f_k\) is dominant for every field extension \(k/\mathbb R\).

**Proof.** Fix a point of the given open set. On an affine neighborhood of that point, smoothness gives a standard étale presentation over a polynomial ring \(B=\mathbb R[x_1,\ldots,x_n]\). Thus the coordinate algebra on the neighborhood is a localization of \(B[y]/(F)\), with \(F\) monic in \(y\), in which the derivative of \(F\) with respect to \(y\) is invertible. The implicit function theorem gives a local chart by projection onto the \(x_i\). Restrict the chart to the given open set.

Write the restriction of the regular function as \(a\). Multiplication by a power of the nonvanishing localization denominator gives an element \(a'\) integral over \(B\). If \(a\ne0\), then \(a'\ne0\) by integrality of the coordinate ring. An algebraic equation for \(a'\) over the fraction field of \(B\) with nonzero constant term gives, after clearing denominators, a nonzero element of \(B\) divisible by \(a'\) in the localized coordinate algebra. This element of \(B\) vanishes on the image of the restricted chart. A polynomial vanishing on a nonempty Euclidean open subset of \(\mathbb R^n\) is zero, a contradiction. The original function is therefore zero by injectivity of localization in a domain.

For the dominance assertion, any regular function in the kernel of \(f^*\) vanishes on the specified open set, so \(f^*\) is injective. This gives dominance. When \(\mathbf G\) is smooth and geometrically connected, its complexification is integral, so its real coordinate algebra is a domain by faithful scalar extension. Tensoring the injection \(f^*\) with any field extension \(k/\mathbb R\) preserves injectivity by flatness. Thus \(f_k\) is dominant. \(\square\)

**Proposition.** Let \(\mathbf G\) be an affine algebraic group over \(\mathbb R\) with a faithful closed algebraic representation \(j:\mathbf G\hookrightarrow\operatorname{GL}(V)\). Give \(G=\mathbf G(\mathbb R)\) its regular-function topology and a compatible finite-dimensional real Lie group structure. If \(h,e\in\operatorname{Lie}(G)\) satisfy \([h,e]=c e\) for some nonzero \(c\in\mathbb R\), there is an algebraic morphism \(u:\mathbb A_{\mathbb R}^1\to\mathbf G\) such that
\[
u_{\mathbb R}(t)=\exp_G(t e)\qquad(t\in\mathbb R).
\]
For every commutative real algebra \(B\) and every \(t\in B\), the matrix \(j_B(u_B(t))\) is the finite exponential of \(t(dj_1(e)\otimes 1)\). Every algebraic morphism with the displayed real values has this formula.

**Proof.** Put \(D=dj_1(e)\) and \(H=dj_1(h)\). Since \([H,D]=cD\), the derivation property of \(A\mapsto[H,A]\) gives
\[
[H,D^k]=k c D^k \qquad(k\geq 0).
\]
Whenever \(D^k\ne0\), the number \(kc\) is an eigenvalue of that endomorphism of \(\operatorname{End}_{\mathbb R}(V)\). The numbers \(kc\) are distinct, so finite dimensionality implies \(D^m=0\) for some \(m\). Hence \(\sum_{k=0}^{m-1}(tD)^k/k!\) is a polynomial matrix with polynomial inverse obtained by replacing \(t\) with \(-t\). It defines a morphism from the affine line to \(\operatorname{GL}(V)\).

On the real points of the line, naturality of the Lie group exponential identifies this morphism with \(t\mapsto j_{\mathbb R}(\exp_G(t e))\). Every function in the defining ideal of the closed subgroup therefore pulls back to a polynomial vanishing at all real parameters. Such a polynomial is zero, so the morphism factors through \(j\). Its real values are the asserted exponentials by injectivity of \(j_{\mathbb R}\). Evaluation of the same polynomial matrix in \(B\) gives the asserted formula. Two morphisms to \(\mathbf G\) with the displayed real values have identical pullbacks of regular functions, since polynomials in one real variable are determined by their values at real parameters. \(\square\)

**Corollary.** Let \(u,v:\mathbb A_{\mathbb R}^1\to\mathbf G\) be algebraic morphisms whose real values are \(u_{\mathbb R}(s)=\exp_G(s e)\) and \(v_{\mathbb R}(s)=\exp_G(s e')\), respectively, for all \(s\in\mathbb R\). Let \(g\in G\) and \(c\in\mathbb R\) satisfy \(\operatorname{Ad}(g)e=c e'\). Then
\[
g\,u_{\mathbb C}(t)\,g^{-1}=v_{\mathbb C}(ct)\qquad(t\in\mathbb C),
\]
where \(g\) denotes its scalar extension on the left.

**Proof.** Naturality of the exponential gives the equality for real parameters. Conjugation by \(g\) and multiplication of the parameter by \(c\) are algebraic morphisms over \(\mathbb R\). Pullback of any regular function along either side gives a polynomial. The two polynomials agree at every real parameter, hence agree identically. Since \(\mathbf G\) is affine, this proves equality of the two morphisms. Taking complex points gives the formula. \(\square\)

**Proposition.** Let \(\mathbf G\) be a smooth affine real group, let \(\mathbf T\) be its closed split torus, and assume the real Cartan and root-space comparisons above. For each nontrivial algebraic adjoint character \(\chi\), choose a nonzero real root vector \(e_\chi\) and an algebraic curve \(u_\chi\) with real values \(u_\chi(t)=\exp(t e_\chi)\). For every \(n\in N_{\mathbf G(\mathbb C)}(\mathbf T(\mathbb C))\), put \(\chi'=\chi\circ s_n^{-1}\). There is \(c\in\mathbb C^\times\) such that
\[
n u_\chi(t)n^{-1}=u_{\chi'}(ct)\qquad(t\in\mathbb C).
\]

**Proof.** Let \(\epsilon^2=0\). For a regular function \(a\) on \(\mathbf G\), evaluation on \(u_\chi(c\epsilon)\) gives \(a(1)+c\epsilon\,d a_1(e_\chi)\). Indeed, the pullback of \(a\) is a polynomial and its first derivative at zero is \(d a_1(e_\chi)\) by the derivative of the exponential. Thus \(u_\chi(c\epsilon)\) is the tangent point for \(c e_\chi\). The root-line comparison supplies \(c\ne0\) with \(n u_\chi(\epsilon)n^{-1}=u_{\chi'}(c\epsilon)\).

Choose a faithful closed matrix representation \(j\), and put \(D_\chi=dj_1(e_\chi)\). The differentials of nontrivial split-torus characters are nonzero, so each \(D_\chi\) is nilpotent by the bracket argument above. The finite exponential formula at a square-zero parameter is \(j(u_\chi(\epsilon))=1+\epsilon D_\chi\). Comparison of infinitesimal coefficients in the conjugation equality gives
\[
j(n)D_\chi j(n)^{-1}=cD_{\chi'}.
\]
Conjugation commutes with the finite exponential. The formula for all complex parameters follows by faithfulness of \(j\). \(\square\)

**Corollary.** Let \(u:\mathbb A^1_{\mathbb R}\to\mathbf G\) be one of the root curves above. For every commutative real algebra \(B\) and \(t\in B\), one has \(u_B(-t)=u_B(t)^{-1}\).

**Proof.** Negation of the parameter and inversion in \(\mathbf G\) give two morphisms from \(\mathbb A^1_{\mathbb R}\) to \(\mathbf G\). The exponential identity at every real parameter makes their values equal on real points. Pullback of any regular function gives two polynomials agreeing at every real parameter. Thus the morphisms agree, and evaluation at any \(B\)-point gives the stated equality. \(\square\)

**Proposition.** Let \(\mathbf G\) be a smooth geometrically connected affine algebraic group over \(\mathbb R\) with reductive real Lie algebra \(\mathfrak g\). Let \(j:\mathbf T\hookrightarrow\mathbf G\) be a split torus whose real tangent image \(\mathfrak a\) is a splitting Cartan subalgebra of \(\mathfrak g\). Write \(\Phi\) for the set of nonzero roots of \(\mathfrak a\) in \(\mathfrak g\), and fix a partition \(\Phi=\Phi^-\sqcup\Phi^+\) with an ordering of each part. For each \(\alpha\in\Phi\), choose a nonzero root vector \(e_\alpha\) and let \(u_\alpha:\mathbb A^1_{\mathbb R}\to\mathbf G\) be the morphism whose real values are \(s\mapsto\exp_{\mathbf G(\mathbb R)}(s e_\alpha)\). Then the complexification of
\[
\begin{aligned}
F:\mathbb A_{\mathbb R}^{\Phi}\times_{\mathbb R}\mathbf T&\longrightarrow\mathbf G,\\
((s_\alpha)_{\alpha\in\Phi},a)&\longmapsto
\Bigl(\prod_{\alpha\in\Phi^-}u_\alpha(s_\alpha)\Bigr)\,
j(a)\,
\Bigl(\prod_{\alpha\in\Phi^+}u_\alpha(s_\alpha)\Bigr)
\end{aligned}
\]
is dominant. The formula for \(F\) holds on points over every commutative \(\mathbb R\)-algebra.

**Proof.** The existence and uniqueness of the morphisms \(u_\alpha\) follow from the preceding results on root curves. The coordinate projections on \(\mathbb A_{\mathbb R}^{\Phi}\), the morphism \(j\), and multiplication in \(\mathbf G\) define \(F\). Functoriality of points gives the displayed formula.

Choose a basis \(H_1,\ldots,H_r\) of the real Lie algebra of \(\mathbf T(\mathbb R)\). In the formula for \(F_{\mathbb R}\), substitute \(a=\prod_{i=1}^r\exp_{\mathbf T(\mathbb R)}(t_i H_i)\). The resulting smooth map sends the origin to the identity and has differential
\[
((s_\alpha)_{\alpha\in\Phi},(t_i)_{1\le i\le r})\longmapsto
\sum_{\alpha\in\Phi}s_\alpha e_\alpha+\sum_{i=1}^r t_i\,dj_1(H_i).
\]
This follows by the chain rule, since the differential of multiplication at the pair of identities is addition. The zero root space is \(\mathfrak a\), and each nonzero root space is one-dimensional. Thus the differential is surjective. The submersion theorem gives a neighborhood of the identity contained in the image of \(F_{\mathbb R}\). The preceding dominance criterion gives dominance of \(F_{\mathbb C}\). \(\square\)

**Lemma.** In the preceding proposition, assume that \(\mathbf T_{\mathbb C}\) is split. The source and target of \(F_{\mathbb C}\) are irreducible, and its source is locally of finite type over \(\mathbb C\).

**Proof.** A split torus is the spectrum of the group algebra of its character lattice. This group algebra is a Laurent polynomial ring, so it is integral. The projection from the source of \(F_{\mathbb C}\) to \(\mathbf T_{\mathbb C}\) is the affine space over that torus with coordinates indexed by \(\Phi\). The source is therefore irreducible. The torus and the finite-dimensional parameter space are of finite type over \(\mathbb C\), hence so is their product. The target \(\mathbf G_{\mathbb C}\) is a connected algebraic group over \(\mathbb C\), and a connected algebraic group over an algebraically closed field is irreducible. \(\square\)

**Corollary.** In the preceding setting, put \(T=\mathbf T(\mathbb C)\) and \(S^\pm=\bigcup_{\alpha\in\Phi^\pm}u_\alpha(\mathbb C)\). Suppose a faithful matrix representation of \(\mathbf G(\mathbb C)\) makes \(T\) diagonal and separates the unequal weights \(w_i,w_j\) as in the matrix criterion. Assume the matrices of \(S^+\) agree with the identity in entries with \(w_i\le w_j\), and the matrices of \(S^-\) agree with the identity in entries with \(w_j\le w_i\). If \(n\in\mathbf G(\mathbb C)\) normalizes \(T\) and \(nS^+n^{-1}=S^+\), then \(n\in T\).

**Proof.** The inverse formula for the root curves makes each \(S^\pm\) closed under inversion. Let \(U^\pm\) be the subgroup generated by the \(T\)-conjugates of \(S^\pm\). The preceding matrix argument proves that \(T\) normalizes both subgroups and that they have the same respective entry conditions. It also proves that \(n\) normalizes \(U^+\). Under the natural bijection of complex points with points of the scalar extension, the ordered product has image contained in \(U^-TU^+=TU^-U^+\). Apply the dominant-product criterion with \(B=TU^-\) and \(U=U^+\). \(\square\)

**Corollary.** In the setting of the ordered root product, let \(H\in\mathfrak a\) satisfy \(\alpha(H)>0\) on \(\Phi^+\) and \(\alpha(H)<0\) on \(\Phi^-\). If \(n\in\mathbf G(\mathbb C)\) normalizes \(\mathbf T(\mathbb C)\) and preserves \(S^+\) under conjugation, then \(n\in\mathbf T(\mathbb C)\).

**Proof.** Choose a faithful algebraic matrix representation \(\rho\) in which the split torus is diagonal over \(\mathbb R\) and \(\mathbb C\), as in the preceding construction. Let \(D=d\rho_1(H)\). The exponential line of \(H\) lies in \(\mathbf T(\mathbb R)\), and differentiation at zero in the chosen basis gives \(D=\operatorname{diag}(w_1,\ldots,w_d)\) for real \(w_i\). The image of \(\exp(H)\) has entries \(\exp(w_i)\) on the diagonal. Thus this single torus point separates every pair of unequal weights.

For each root \(\alpha\), put \(D_\alpha=d\rho_1(e_\alpha)\). The root bracket gives
\[
[D,D_\alpha]=\alpha(H)D_\alpha .
\]
Since \(\alpha(H)\ne0\), the matrix \(D_\alpha\) is nilpotent. In the chosen representation the complex points of \(u_\alpha\) are the finite exponentials of the multiples of \(D_\alpha\). The sign of \(\alpha(H)\) gives the respective matrix entry condition for these exponentials by the preceding commutator lemma. All hypotheses of the preceding corollary are therefore satisfied. \(\square\)

**Corollary.** In the setting of the preceding chamber criterion, label the Lie roots by the corresponding nontrivial algebraic adjoint characters. If a complex normalizer element preserves the positive roots under this action, it belongs to \(\mathbf T(\mathbb C)\).

**Proof.** For each positive root, conjugation transports its curve to the curve for the transported character. Multiplication by the nonzero parameter scalar is bijective on \(\mathbb C\). Since the root action permutes the positive system, conjugation preserves the union \(S^+\) of the positive curves. The preceding chamber criterion applies. \(\square\)

## The action on the span of the differentiated roots

**Proposition.** Let \(V=\operatorname{Lie}(\mathbf T(\mathbb R))\). The action of the full complex normalizer quotient on \(\mathbf T\) induces the linear action
\[
f\longmapsto f\circ (d s_n)^{-1}\qquad (f\in V^*).
\]
For an algebraic character \(\chi\), write \(d\chi\) for the differential of its real scalar value at the identity. Then \(d\chi\) is sent to \(d(\chi\circ s_n^{-1})\). In particular, the span of the differentiated roots is invariant.

**Proof.** The differential of an algebraic automorphism on the original real points is invertible, with inverse the differential of the inverse automorphism. The chain rule makes differentiation compatible with composition. Taking the pullback by the inverse gives the action on \(V^*\), and the chain rule for the scalar value of \(\chi\) gives the character identity. The differentiated roots are permuted, so their span is invariant. \(\square\)

**Corollary.** Identify \(V\) with the original Cartan \(\mathfrak a\) by the inclusion differential \(e\). Suppose that a real representative acts on \(\mathfrak a\) by \(x\mapsto x-\alpha(x)H_\alpha\), where \(\alpha\in\mathfrak a^*\) and \(\alpha(H_\alpha)=2\). Its complex class acts on \(f\in V^*\) by
\[
f\longmapsto f-f(e^{-1}H_\alpha)(\alpha\circ e).
\]

**Proof.** The normalized reflection on \(\mathfrak a\) is an involution and is the differential of the conjugation automorphism of the original torus under \(e\). Pullback by its inverse yields the formula. \(\square\)

**Proposition.** Let \(\mathbf G\) and its split torus \(\mathbf T\) satisfy the real Cartan, root, and coroot comparisons above. Fix a positive system and let \(K\subseteq\mathbf G(\mathbb R)\) contain a representative for each simple root whose adjoint action on the Cartan is the normalized reflection. The classes of these representatives generate
\[
\frac{K\cap N_{\mathbf G(\mathbb R)}(\mathbf T(\mathbb R))}
     {K\cap \mathbf T(\mathbb R)}.
\]
Scalar extension identifies this group with \(N_{\mathbf G(\mathbb C)}(\mathbf T(\mathbb C))/\mathbf T(\mathbb C)\).

**Proof.** Identify the real torus tangent space with the original Cartan subalgebra \(\mathfrak a\) by the inclusion differential \(e\). A real representative associated with \(\alpha\) acts on \(\mathfrak a\) by \(x\mapsto x-\alpha(x)H_\alpha\), where \(H_\alpha\) is the corresponding coroot and \(\alpha(H_\alpha)=2\). Its restriction to the real algebraic torus has this differential under \(e\). The differential is an involution. The induced action on a functional \(f\) is therefore
\[
f\longmapsto f-f(e^{-1}H_\alpha)(\alpha\circ e).
\]
By the root and coroot comparisons this restricts to the simple reflection on the span of the differentiated roots.

The linear action of the complex normalizer permutes the roots. The chamber argument expresses every class in the complex quotient as a word in the classes of the given simple representatives, since the stabilizer of the positive system lies in the torus. Each generator has a real representative in \(K\), so scalar extension is surjective. Its injectivity then gives generation by the same classes in the compact normalizer quotient. \(\square\)

The [[node:unitary_shimura.ambient_cartan_root_normalization|derived Cartan comparison]] gives the pairing on the span of the differentiated roots. Choose a base of this root system. The sum of the simple-root coordinates extends root height to a linear functional. Since the root space is a subspace of the finite-dimensional torus dual, this functional is evaluation at a vector of the original real Cartan. It determines the positive and negative roots and gives a nonzero eigenvalue on every root line. The algebraic root curves exist by the exponential formula for a nilpotent root vector in a faithful matrix realization. These choices yield the hypotheses of the quotient comparison.

The normalized quarter rotations satisfy the adjoint reflection identity with these canonical coroots. Their inverses also generate the compact quotient. The inverse lifts preserve the isomorphism class of every genuine pseudospherical representation, and the covering quotient is identified with the original compact quotient. Thus the entire covering normalizer preserves each such class.

## Cartan parity and monodromy

**Proposition.** Let \(\Phi\) be a finite reduced irreducible crystallographic root system. For each \(\alpha\in\Phi\), let \(m_\alpha\) be an element of a group, and let \(z\) be an element with \(z^2=1\). Suppose \(m_\alpha^2\in\{1,z\}\) and
\[
m_\beta m_\alpha m_\beta^{-1}=
\begin{cases}
m_\alpha & \text{if }\langle\alpha,\beta^\vee\rangle\text{ is even},\\
m_\alpha^{-1} & \text{if }\langle\alpha,\beta^\vee\rangle\text{ is odd}.
\end{cases}
\]
If \(\Phi\) is outside type \(G_2\), every short root has \(m_\alpha^2=1\). If \(\Phi\) is of type \(G_2\), the square \(m_\alpha^2\) is independent of \(\alpha\).

**Proof.** If the pairing \(\langle\beta,\alpha^\vee\rangle\) is even, then \(m_\alpha\) commutes with \(m_\beta\). If \(\langle\alpha,\beta^\vee\rangle\) is odd, the reverse conjugation also inverts \(m_\alpha\). Thus \(m_\alpha=m_\alpha^{-1}\). For a short root outside type \(G_2\), the Weyl orbit of any long root spans the root space by irreducibility. Some long root in that orbit is therefore nonorthogonal to the given short root. The two nonzero Cartan integers for this pair have absolute values \(1\) and \(2\), respectively, with the odd integer evaluating the short root on the long coroot. This proves the short-root assertion.

If both pairings are odd, the two commutators in opposite orders are the respective endpoint squares, since their inverses equal themselves. The commutators are inverses of each other, so the endpoint squares agree. In type \(G_2\), with short simple root \(s\) and long simple root \(\ell\), the two simple roots pair oddly in both orders. Each of \(s+\ell\), \(2s+\ell\), \(3s+\ell\), and \(3s+2\ell\) pairs oddly with at least one of \(s^\vee\) and \(\ell^\vee\). The reverse of every odd pairing in this type is odd because the squared root lengths are equal or have ratio \(3\). Negation preserves parity. Hence each endpoint square equals the square for \(\ell\). \(\square\)

For the original endpoints, the character evaluation at the algebraic coroot gives the parity in the displayed formula. The square equals the nonidentity covering involution precisely when the rank-one map is metaplectic.

**Proposition.** In the preceding root-system setting, suppose that \(m_{s_\beta\alpha}^2=m_\alpha^2\) for every pair \(\alpha,\beta\in\Phi\), where \(s_\beta\) denotes the reflection in \(\beta\). Then roots of equal length have equal endpoint squares. If \(\Phi\) is outside type \(G_2\) and some endpoint has square different from \(1\), then \(m_\alpha^2=z\) holds precisely for the roots of maximal length.

**Proof.** The endpoint square is constant along each Weyl orbit by the reflection hypothesis. Let \(\alpha\) and \(\beta\) have equal length. The orbit of \(\beta\) spans the root space, so it contains a root \(\gamma\) nonorthogonal to \(\alpha\). If \(\gamma=\alpha\) or \(\gamma=-\alpha\), then \(m_\gamma^2=m_\alpha^2\) by the reflection hypothesis. Otherwise the two nonzero Cartan integers for \(\alpha,\gamma\) are equal, and their product is less than \(4\) because the roots are linearly independent. Thus both integers are odd. The preceding commutator argument gives \(m_\alpha^2=m_\gamma^2\), which equals \(m_\beta^2\). Outside type \(G_2\), every root with square different from \(1\) has maximal length by the short-root assertion. The equality for roots of the same length then gives the claimed criterion. \(\square\)

For the prescribed rotations, a compact element transporting one root to another carries the first rotation to the second, possibly with the parameter reversed. Conjugation fixes the two elements of the covering kernel, and inversion fixes each of them as well. Consequently the two prescribed endpoint squares agree.

**Proposition.** In a central double cover with path-connected total space, the monodromy of a projected path from the covering identity is trivial on the identity fiber precisely when the path returns to the covering identity. If the projections of a family of full one-parameter rotations generate the fundamental group, then at least one lifted half-rotation has square equal to the nonidentity covering involution.

**Proof.** The monodromy carries the covering identity to the endpoint of the path. A permutation of a two-element fiber is the identity precisely when it fixes one element. A path from the covering identity to the other kernel element projects to a loop with nontrivial monodromy, so the monodromy homomorphism is nontrivial. At least one projected full rotation must therefore act nontrivially. The value at the end of its lift is the square of the half-rotation by the one-parameter subgroup law. \(\square\)

**Proposition.** Let \(p:\widetilde G\to G\) be a central double cover with path-connected total space, and let \(q:\widetilde{\mathrm{SL}}_2(\mathbb R)\to\mathrm{SL}_2(\mathbb R)\) be a central double cover. Suppose \(\phi:\mathrm{SL}_2(\mathbb R)\to G\) is a continuous homomorphism that induces a surjection on fundamental groups. If a homomorphism \(\widetilde\phi:\widetilde{\mathrm{SL}}_2(\mathbb R)\to\widetilde G\) satisfies \(p\circ\widetilde\phi=\phi\circ q\), then \(\widetilde\phi\) is metaplectic, in the sense that it admits no smooth factor through \(q\).

**Proof.** Suppose \(\widetilde\phi=\psi\circ q\) for a smooth homomorphism \(\psi:\mathrm{SL}_2(\mathbb R)\to\widetilde G\). Surjectivity of \(q\) gives \(p\circ\psi=\phi\). Every based loop \(\gamma\) in \(\mathrm{SL}_2(\mathbb R)\) then gives a lift \(\psi\circ\gamma\) of \(\phi\circ\gamma\) which starts and ends at the covering identity. The monodromy of \(\phi\circ\gamma\) is therefore trivial. Surjectivity of \(\phi_*\) implies that the monodromy of every based loop in \(G\) is trivial. This contradicts the preceding proposition. \(\square\)

For a long root of the original group, surjectivity of the map on fundamental groups induced by the normalized rank-one inclusion suffices. [Adams, Theorem 1.5](https://www.math.umd.edu/~jda/preprints/groupswithcovers.pdf#page=3)

**Proposition.** The matrix rotation through \(2\pi\) generates the fundamental group of \(\operatorname{SL}_2(\mathbb R)\) at the identity.

**Proof.** The rank-one universal cover in Iwasawa coordinates is contractible. Its kernel consists of the lifted rotations through \(2\pi n\), with \(n\in\mathbb Z\). The isomorphism from the fundamental group to the opposite of the kernel sends the matrix rotation loop to the endpoint of its lifted path, namely the lifted rotation through \(2\pi\). This endpoint generates the kernel. \(\square\)

## Half-rotations in a compact flag quotient

**Proposition.** Let \(p:\widetilde G\to G\) be a central double cover with kernel \(\{1,\epsilon\}\). Let \(M\subseteq K\) be subgroups such that \(M\) is finite and \(\widetilde K=p^{-1}(K)\) is compact and connected. Put \(\widetilde M=p^{-1}(M)\). Suppose that \(\widetilde K/\widetilde M\) has a finite-dimensional CW decomposition with a single vertex at the identity coset. Assume that each one-cell has a characteristic map given by projecting one of \(r\) prescribed half-rotation paths from \(1\) to an endpoint \(\widetilde m_i\in\widetilde M\). Suppose that \(|M|=2^r\), each projected endpoint squares to \(1\), and conjugation by any \(\widetilde m_j\) sends \(\widetilde m_i\) to \(\widetilde m_i\) or \(\widetilde m_i^{-1}\). Then \(\widetilde m_i^2=\epsilon\) for at least one \(i\).

**Proof.** Let \(H=\langle\widetilde m_i\rangle\). The projection from \(\widetilde K/H\) to \(\widetilde K/\widetilde M\) is a covering. Indeed, both quotient maps from \(\widetilde K\) are local homeomorphisms, so the induced map is a local homeomorphism. Its source is compact and Hausdorff, and its target is Hausdorff.

Each one-cell lifts to \(\widetilde K/H\) with both endpoints at the identity coset. These lifts define a section over the one-skeleton. To extend the section over a higher-dimensional cell, lift its characteristic disk from a point of the boundary. Uniqueness of covering lifts on the connected boundary sphere identifies the boundary restriction with the given section. The weak topology of the CW complex gives continuity on the next skeleton. Induction gives a section over the entire base. Since \(\widetilde K/H\) is connected, uniqueness of lifts applied to the identity and the section composed with the projection shows that the projection is bijective. Thus \(H=\widetilde M\).

If every \(\widetilde m_i\) has square one, the signed conjugation identities make the generators commute. Their cyclic subgroups have order at most two. The product of these cyclic groups surjects onto \(H=\widetilde M\), which would give \(|\widetilde M|\le 2^r\). The restricted double cover gives \(|\widetilde M|=2|M|=2^{r+1}\), a contradiction. Since each endpoint square lies in the kernel, the claim follows. \(\square\)

Projection induces a homeomorphism from the compact flag quotient of the cover to the original compact flag quotient $K/M$. The section argument applies directly to a cell structure on the latter quotient. If $B$ is a closed subgroup such that $KB$ contains a neighborhood of $1$ in the connected group $G$, the product $KB$ is open by translation and closed by compactness of $K$. Hence $KB=G$, and inclusion induces a homeomorphism $K/(K\cap B)\simeq G/B$.

For $\operatorname{SL}_2(\mathbb R)$ with $B$ the upper triangular subgroup, the complement of the identity coset has coordinate $g_{00}/g_{10}$. The unipotent orbit of the nonidentity Weyl coset gives the inverse parametrization. In this coordinate the normalized rotation is $-\cot t=\tan(t-\pi/2)$ on $0<t<\pi$, and both endpoint cosets are the identity coset. The comparison with the characteristic maps on the full flag manifold requires the real Bruhat decomposition. [Harring and Köhl, §3, Lemma 3.10 and Definition 3.11](https://arxiv.org/pdf/1905.13444#page=9)

The inverse image of the original compact subgroup in a connected double cover is connected in a faithful algebraic matrix realization of the Cartan involution. The positive square and fourth roots of $g^*g$ belong to the original real algebraic group. To see this, diagonalize $g^*g$ and use the integer powers to obtain the entire diagonal exponential line. The positive fourth root varies continuously and is the identity on $K$. Since the two lifts of a base point have the same square, squaring this fourth root in the cover gives a continuous lift of the positive polar factor. Dividing by that factor defines a retraction onto the covering compact subgroup.

## Generation by simple root endpoints

Let $\chi_\alpha$ and $c_\beta$ denote the original algebraic root and coroot, and write $m_\alpha$ for the prescribed lifted half-rotation at $\alpha$. The differential of $\chi_\alpha\circ c_\beta$ at $1$ is the Lie Cartan integer $\langle\alpha,\beta^\vee\rangle$ by the Cartan and coroot comparisons. Since every algebraic endomorphism of $\mathbb G_m$ is an integral power of the identity, its exponent is this integer. The rank-one diagonal comparison identifies the projection of $m_\beta$ with $c_\beta(-1)$. The adjoint weight of the original root then gives the sign $(-1)^{\langle\alpha,\beta^\vee\rangle}$ in the conjugation of $m_\alpha$ by $m_\beta$. This argument applies in every root-system type.

**Proposition.** Fix a base $\Delta$ of the root system. For each root $\alpha$, let $m_\alpha$ and $s_\alpha$ denote the prescribed lifted half-rotation and quarter rotation, and write $r_\alpha$ for the reflection in $\alpha$. Suppose $s_\alpha^2=m_\alpha$. Assume that conjugation by $m_\alpha$ fixes or inverts $s_\beta$, and that conjugation by $s_\beta$ carries $m_\alpha$ to $m_{r_\beta\alpha}$ or its inverse. Then all $m_\alpha$ belong to the subgroup generated by the $m_\beta$ for $\beta\in\Delta$.

**Proof.** If $m_\alpha$ commutes with $s_\beta$, then $s_\beta m_\alpha s_\beta^{-1}=m_\alpha$. Otherwise the inversion identity gives $s_\beta m_\alpha s_\beta=m_\alpha$, so $s_\beta m_\alpha s_\beta^{-1}=m_\alpha m_\beta^{-1}$. If $\beta$ is simple and the subgroup contains $m_\alpha$, it therefore contains the endpoint for the reflected root. The quarter rotation for $\alpha$ commutes with its own square, so the same-root reflection identifies the endpoint for $-\alpha$ with $m_\alpha$ up to inversion. Induction on roots by simple reflections proves the assertion. $\square$

**Lemma.** Let $\mathbf T$ be a split real torus, let $\mathfrak t$ be the
Lie algebra of $\mathbf T(\mathbb R)$, and let $x\in\mathbf T(\mathbb R)$.
The differentials of the algebraic characters trivial at $x$ form an
additive subgroup $U_x\subseteq\mathfrak t^*$. For every algebraic
character $\chi$, one has $d\chi_1\in U_x$ if and only if $\chi(x)=1$.

**Proof.** Evaluation at $x$ is multiplicative, and the differential of
a product of characters is the sum of their differentials, since each
character takes the value $1$ at the identity. The character differential
is injective on the lattice of characters of a split torus. The claim
follows by taking the image of the kernel of evaluation at $x$. $\square$

If $x^2=1$, then $\chi(x)\in\{1,-1\}$. When the image of $x$ is fixed
by the Cartan involution, its adjoint action commutes with the
differential of that involution. Consequently the sum of an upper root
vector and its Cartan transform has the same eigenvalue $\chi(x)$
as the upper root vector. The lemma identifies the roots with eigenvalue
$1$ by their membership in $U_x$.

**Lemma.** If the character lattice of $\mathbf T$ admits a basis of
cardinality $r$, then $\dim_{\mathbb R}\mathfrak t\leq r$.

**Proof.** Differentiate the regular monomials corresponding to the
basis characters. Suppose their differentials agree on two tangent
vectors. The associated points over $\mathbb R[\varepsilon]/(\varepsilon^2)$
have the same evaluations on these monomials, since the constant terms
are $1$ and the linear terms are the specified differentials. A point
of a split torus over the dual numbers corresponds to a homomorphism
from the character lattice to the units of the dual numbers. Its
values on the basis determine it. Thus the two points, and hence the two
tangent vectors, agree. The linear map to $\mathbb R^r$ given by the
monomial differentials is injective. $\square$

**Proposition.** Consider a normalized root family for a connected cover
of a split real group, with a closed embedding of the split torus. Assume
the algebraic roots are identified with the roots of the split Lie Cartan
by differentiation. Let $\beta$ be a root whose Lie coroot pairs evenly
with every root. If the corresponding algebraic cocharacter pairs oddly
with some character of the torus, the projection of the prescribed
endpoint for $\beta$ is a nonidentity central element.

**Proof.** The projected endpoint equals the value of the algebraic
coroot at $-1$. The differential comparison identifies the pairing of
that coroot with each algebraic adjoint root with the corresponding
Lie root–coroot pairing. Apply the criterion for
[[node:unitary_shimura.algebraic_cartan_lie_comparison|centrality of a torus point]]
and use the odd pairing to distinguish the projected endpoint from the
identity. $\square$

**Proposition.** Let $\widetilde M$ be the covering Cartan of a
normalized split root family. Assume that the split Cartan is abelian
and that the differential of the Cartan involution negates its Lie
algebra. An element $x\in\widetilde M$ commutes with the prescribed
endpoint $\widetilde m_\alpha$ if and only if
$\widetilde m_\alpha^2=1$ or $\operatorname{Ad}(p(x))$ fixes the
normalized compact generator $Z_\alpha$. If the endpoints generate
$\widetilde M$, the center consists precisely of the elements whose
projected adjoint actions fix $Z_\alpha$ for every root with
$\widetilde m_\alpha^2\ne1$.

**Proof.** The adjoint action of $p(x)$ sends $Z_\alpha$ to
$Z_\alpha$ or to $-Z_\alpha$. In the first case $x$ fixes the
rotation and hence the endpoint under conjugation. In the second
case it inverts the rotation and hence fixes the endpoint exactly
when the endpoint equals its inverse. Commutation with a generating
set is equivalent to centrality. $\square$

**Corollary.** Put $n_\alpha=\gamma_\alpha(\pi/2)$. A central element
of $\widetilde M$ commutes with the whole rotation $\gamma_\alpha$
when $\widetilde m_\alpha^2\ne 1$. If the projected adjoint action of
$x\in\widetilde M$ negates $Z_\alpha$, then
$n_\alpha x n_\alpha^{-1}=\widetilde m_\alpha x$.

**Proof.** In the first case the preceding proposition forces the
positive sign in conjugation of the rotation. In the second case
$x n_\alpha^{-1}x^{-1}=n_\alpha$. Multiplication by $n_\alpha$ on
the left gives the formula, since $n_\alpha^2=\widetilde m_\alpha$.
$\square$

**Corollary.** The adjoint action of the projected endpoint of $\beta$
on $Z_\alpha$ is multiplication by
$(-1)^{\langle\alpha,\beta^\vee\rangle}$.

**Proof.** The projected endpoint is the algebraic coroot evaluated at
$-1$. Its eigenvalue on the upper root vector is the evaluation of
the algebraic root character. The differential comparison identifies
the algebraic character–cocharacter pairing with the Lie root–coroot
pairing. The compact generator has the same eigenvalue as the upper
root vector. $\square$

**Lemma.** Let a group act faithfully on the weight space of a root system.
Suppose the group is generated by elements indexed by the roots, with each
element acting by the corresponding root reflection. Then there is an
isomorphism from this group to the Weyl group carrying each given element
to its root reflection.

**Proof.** The two faithful actions have the same image in the general
linear group, namely the subgroup generated by the root reflections.
Compose the identification with the common image for the first group
with the inverse identification for the Weyl group. $\square$

**Proposition.** Let $A$ be the real points of a split maximal torus of a
geometrically connected affine algebraic group, and put $M=K\cap A$.
Suppose that the differentials of the algebraic roots give the roots of the
split Lie Cartan $\mathfrak a$, and that the specified representatives in
$K$ realize the derived coroot reflections. There is an isomorphism
$N_K(A)/M\simeq W(\mathfrak a)$ taking every specified representative to
its corresponding reflection.

**Proof.** Conjugation gives an action on the real dual of the Lie algebra
of $A$. An element in the kernel fixes the differentials of all algebraic
roots. Injectivity of differentiation for characters of a split torus
implies that it fixes each root character. The stabilizer of a positive
system in the complex torus normalizer is the torus. Thus the kernel on
$N_K(A)$ is $M$. The derived coroot reflections generate the quotient, and
their differential actions are the reflections of $\mathfrak a$. The
preceding lemma gives the asserted isomorphism. $\square$

**Lemma.** A family of elements generates a group if its images generate
a quotient and the subgroup generated by the family contains the kernel
of the quotient map.

**Proof.** Given an element of the group, choose an element of the
generated subgroup with the same image in the quotient. The quotient of
the two elements belongs to the kernel and hence to the generated
subgroup. $\square$
