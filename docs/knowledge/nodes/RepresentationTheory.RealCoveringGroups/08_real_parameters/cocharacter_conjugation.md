---
id: unitary_shimura.cocharacter_conjugation
title: Cocharacter Conjugation on the Weight Filtration
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.root_endpoint_and_weyl_comparisons
  - unitary_shimura.compact_rotation_generation
  - tori.cocharacter_real_points
  - tori.general_linear_weight_cocharacter
  - affine_group_schemes.closed_normal_subgroups
  - affine_group_schemes.comodule_definition
  - reductive_groups.unipotent_radical_definition
  - unitary_shimura.algebraic_imaginary_centralizer
  - unitary_shimura.imaginary_parameter_centralizer
  - unitary_shimura.imaginary_levi_cartan
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterConjugation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraPoints
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationScheme
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterPolynomialPowers
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationSubgroup
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernel
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationCoordinateAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernelGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationExponential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationSolvability
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GradedBialgebraFixedVectors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentPolynomialPowers
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterSpecialization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMorphisms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterPositiveRoots
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalCartanWeights
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalSpecializationLieAlgebra
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationProduct
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationDominance
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalCartanCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanExponentialCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RegularCartanFiltration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRootSubgroups
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanExponentialDeterminant
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GlobalCoordinateHaar
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentRealExponential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitExtensionModular
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviModular
  declarations:
    - Langlands.RealCoveringGroups.modularCharacter_eq_mul_of_split
    - Langlands.RealCoveringGroups.continuous_mulEquivHaarChar_of_family
    - Langlands.RealCoveringGroups.modularCharacter_eq_haarChar_mul_of_split
    - Langlands.RealCoveringGroups.modularCharacter_eq_haarChar_of_inner
    - Langlands.RealCoveringGroups.continuous_modularCharacter
    - Langlands.RealCoveringGroups.modularCharacter_eq_one_of_conjugate_inv
    - Langlands.RealCoveringGroups.modularCharacter_eq_one_of_commutes_near_one
    - Langlands.RealCoveringGroups.exists_corootExp_inversion_in_imaginaryParameterLevi
    - Langlands.RealCoveringGroups.imaginaryParameterLevi_modularCharacter_eq_one_of_mem_centerCartan
    - Langlands.RealCoveringGroups.imaginaryParameterLevi_modularCharacter_eq_one_of_cartanExp
    - Langlands.RealCoveringGroups.exists_imaginaryParameterLevi_modularCharacter_eq_exp
    - Langlands.RealCoveringGroups.exists_specializationKernel_realPointsHomeomorph
    - Langlands.RealCoveringGroups.exists_conjugation_restriction_of_normal
    - Langlands.RealCoveringGroups.exists_smooth_conjugation_realPoints_of_normal
    - Langlands.RealCoveringGroups.exists_mulEquivHaarChar_conjugation_eq_exp_sum_roots
    - Langlands.RealCoveringGroups.exists_cartanExp_lift_of_imaginaryParameterCentralizer
    - Langlands.RealCoveringGroups.exists_imaginaryParameterLevi_conjugation_haarChar
    - Langlands.RealCoveringGroups.exists_imaginaryParameterLevi_modularCharacter
    - Langlands.RealCoveringGroups.adjoint_mem_range_realPointDifferential_of_normal
    - Langlands.RealCoveringGroups.imaginaryParameterSpecialization_differential_eq_zero
    - Langlands.RealCoveringGroups.tangentPoint_eq_one_of_zero_realDifferential
    - Langlands.RealCoveringGroups.unipotent_morphism_eq_zero_of_zero_realDifferential
    - Langlands.RealCoveringGroups.imaginaryParameterSpecialization_isUnipotentRadical
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_imaginaryParameterRadical
    - Langlands.RealCoveringGroups.root_imaginaryParameterElement_pos_iff
    - Langlands.RealCoveringGroups.strictWeightRaising_eq_iSup_positiveRootSpace
    - Langlands.RealCoveringGroups.matrix_weight_sub_eq_of_mem_rootSpace
    - Langlands.RealCoveringGroups.strictWeightRaising_eq_iSup_positiveRootSpace_of_diagonal
    - Langlands.RealCoveringGroups.specializationKernel_realDifferential_range_eq_positiveRootSpaces_of_diagonal
    - Langlands.RealCoveringGroups.filtration_realDifferential_range_eq_cartan_sup_positiveRootSpaces
    - Langlands.RealCoveringGroups.det_eq_prod_of_rootSpace_scalars
    - Langlands.RealCoveringGroups.mem_specializationKernel_realDifferential_range_iff
    - Langlands.RealCoveringGroups.specializationKernel_realDifferential_range_eq_iSup_positiveRootSpace
    - Langlands.RealCoveringGroups.mem_equalizer_realDifferential_range_iff
    - Langlands.RealCoveringGroups.algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer
    - Langlands.RealCoveringGroups.specialization_realDifferential_range_eq_sup
    - Langlands.RealCoveringGroups.imaginaryParameterFiltration_realDifferential_range_eq_nonnegRoots
    - Langlands.RealCoveringGroups.imaginaryParameter_coroot_nonneg_iff_positive_or_vanishing_span
    - Langlands.RealCoveringGroups.subgroupScheme_le_of_realDifferential_range_le
    - Langlands.RealCoveringGroups.subgroupScheme_eq_of_realDifferential_range_eq
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_smooth_of_diagonal
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_exp_smooth_of_splitTorus
    - Langlands.RealCoveringGroups.algebraicCentralizer_imaginaryParameter_smooth
    - Langlands.RealCoveringGroups.specialization_smooth
    - Langlands.RealCoveringGroups.cocharacterFiltration_smooth_of_exponentialCentralizerSplitting
    - Langlands.RealCoveringGroups.specialization_smooth_and_geometricallyConnected
    - Langlands.RealCoveringGroups.disjoint_oppositeSpecializationKernel_filtration_points
    - Langlands.RealCoveringGroups.universallyInjective_subgroupMultiplication_of_disjoint
    - Langlands.RealCoveringGroups.universallyInjective_oppositeSpecializationKernel_mul_filtration
    - Langlands.RealCoveringGroups.irreducibleSpace_of_dominant_injective_subgroup_multiplication
    - Langlands.RealCoveringGroups.isDominant_scalarExtension_subgroupMultiplication_of_differential_sup_eq_top
    - Langlands.RealCoveringGroups.isDominant_scalarExtension_oppositeSpecializationProduct
    - Langlands.RealCoveringGroups.irreducibleSpace_scalarExtension_of_dominant_universallyInjective_subgroupProduct
    - Langlands.RealCoveringGroups.geometricallyConnected_of_connected_algClosed_scalarExtension
    - Langlands.RealCoveringGroups.algebraicCentralizer_imaginaryParameter_geometricallyConnected
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular
    - Langlands.RealCoveringGroups.lie_eq_smul_of_mem_rootSpace_of_diagonal
    - Langlands.RealCoveringGroups.ker_toEnd_eq_cartan_of_regular_of_diagonal
    - Langlands.RealCoveringGroups.algebraicCentralizer_exp_realDifferential_range_eq_ker_toEnd
    - Langlands.RealCoveringGroups.isDominant_scalarExtension_oppositeSpecializationProduct_of_diagonal
    - Langlands.RealCoveringGroups.algebraicCentralizer_exp_geometricallyConnected_of_splitCartan
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
    - Langlands.RealCoveringGroups.centralizer_splitCartan_exponentials_eq_splitTorus
    - Langlands.RealCoveringGroups.centralizer_exponentialSubgroup_eq_comap_original_splitTorus
    - Langlands.RealCoveringGroups.exists_regularCartan_filtration_splitTorus_projection
    - Langlands.RealCoveringGroups.isSolvable_cocharacterFiltration_points_of_splitTorus_specialization
    - Langlands.RealCoveringGroups.subgroupScheme_le_of_open_realPoints_subset
    - Langlands.RealCoveringGroups.subgroupScheme_le_of_spanning_exponentialLines
    - Langlands.RealCoveringGroups.IsRootGeneratedSubgroup
    - Langlands.RealCoveringGroups.isRootGeneratedSubgroup_of_rootSpace_differential_range
    - Langlands.RealCoveringGroups.exists_imaginaryParameter_standardRootSubgroups
    - Langlands.RealCoveringGroups.lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul
    - Langlands.RealCoveringGroups.exists_det_adjoint_cartanExp_eq_exp_sum_roots
    - Langlands.RealCoveringGroups.generalLinear_realPoint_powerCurve_eq_exp
    - Langlands.RealCoveringGroups.exists_smooth_logarithm_of_unipotent
    - Langlands.RealCoveringGroups.simplyConnectedSpace_realPoints_of_unipotent
    - Langlands.RealCoveringGroups.exists_haar_with_linearized_automorphism_scaling
    - Langlands.RealCoveringGroups.exists_haar_unipotent_automorphism_scaling
    - Langlands.RealCoveringGroups.unipotent_mulEquivHaarChar_eq_abs_det
    - Langlands.RealCoveringGroups.cocharacterConjugationPolynomial
    - Langlands.RealCoveringGroups.cocharacterMatrixStabilizer
    - Langlands.RealCoveringGroups.cocharacterConjugationFamily
    - Langlands.RealCoveringGroups.cocharacterConjugationFamily_eval_unit
    - Langlands.RealCoveringGroups.cocharacterConjugationFamily_eval_zero
    - Langlands.RealCoveringGroups.cocharacterFiltrationStabilizer
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationConjugationCurve
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationRetraction
    - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraPoints
    - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraPointsMap
    - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraRetraction_natural
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationAlgebraAction
    - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraAction_natural
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationAlgebraConjugationCurve
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationAlgebraConjugationCurve_with_matrix
    - Langlands.RealCoveringGroups.mem_cocharacterFiltrationAlgebraPoints_iff_exists_extension
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationAlgebraRetraction
    - Langlands.RealCoveringGroups.exists_closedSubgroup_cocharacterFiltration
    - Langlands.RealCoveringGroups.cocharacterFiltrationScheme_eq_of_same_cocharacter
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationSchemeRetraction
    - Langlands.RealCoveringGroups.cocharacterFiltrationScheme_specializationKernel
    - Langlands.RealCoveringGroups.exists_specializationKernel_conjugationCurve
    - Langlands.RealCoveringGroups.exists_specializationKernel_algebraAction
    - Langlands.RealCoveringGroups.specializationKernel_algebraAction_natural
    - Langlands.RealCoveringGroups.exists_specializationKernel_coordinateAction
    - Langlands.RealCoveringGroups.exists_fixed_of_homogeneousBasis
    - Langlands.RealCoveringGroups.specializationKernel_isUnipotentAlgebraicGroup
    - Langlands.RealCoveringGroups.specializationKernel_geometricallyConnected
    - Langlands.RealCoveringGroups.isNilpotent_matrix_sub_one_of_weight_le
    - Langlands.RealCoveringGroups.exists_unipotentPolynomialPowers
    - Langlands.RealCoveringGroups.unipotentMatrixLog
    - Langlands.RealCoveringGroups.exists_unipotentPolynomialPowers_with_logarithm
    - Langlands.RealCoveringGroups.matrixPolynomial_derivative_of_eps_add
    - Langlands.RealCoveringGroups.exists_matrixPolynomial_exp_of_derivative
    - Langlands.RealCoveringGroups.polynomial_eq_zero_of_aeval_squareZeroSums
    - Langlands.RealCoveringGroups.exists_affineFactor_of_polynomial_squareZeroPoints
    - Langlands.RealCoveringGroups.exists_matrixPolynomial_exp
    - Langlands.RealCoveringGroups.matrixPolynomial_exp_derivative
    - Langlands.RealCoveringGroups.matrixPolynomial_eval_add_squareZero
    - Langlands.RealCoveringGroups.exists_polynomialExp_of_nilpotentTangent
    - Langlands.RealCoveringGroups.exists_specializationKernel_tangentExponential
    - Langlands.RealCoveringGroups.polynomial_aeval_eps_eq_coeff
    - Langlands.RealCoveringGroups.matrixPolynomial_eq_of_derivative
    - Langlands.RealCoveringGroups.matrixPolynomial_eval_add
    - Langlands.RealCoveringGroups.existsUnique_point_of_nilpotentTangent
    - Langlands.RealCoveringGroups.existsUnique_specializationKernel_point_of_tangent
    - Langlands.RealCoveringGroups.specializationKernel_smooth
    - Langlands.RealCoveringGroups.specializationKernel_isSmoothConnectedNormalUnipotentSubgroup
    - Langlands.RealCoveringGroups.exists_polynomialPowerCurve_matrixExp
    - Langlands.RealCoveringGroups.exists_polynomialPowers_of_unipotentPoint
    - Langlands.RealCoveringGroups.exists_polynomialPowers_of_unipotentPoint_with_logarithm
    - Langlands.RealCoveringGroups.affinePolynomialCurve_ext_of_natPoints
    - Langlands.RealCoveringGroups.polynomialPowers_eval_add
    - Langlands.RealCoveringGroups.polynomialPowers_eval_add_after_baseChange
    - Langlands.RealCoveringGroups.exists_specializationKernel_polynomialPowers
    - Langlands.RealCoveringGroups.exists_specializationKernel_productIso
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationCentralizerSplitting
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_exponentialCentralizerSplitting
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_exponentialCentralizerProduct
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_rootCurve_iff
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_specializationKernel_rootCurve_iff
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, standard parabolic preceding equation (8.2)
---

# Cocharacter Conjugation on the Weight Filtration

Let \(B\) be a commutative ring, let \(I\) be a finite set, and fix integers
\(m_i\) for \(i\in I\). The weight filtration of \(B^I\) consists of the
submodules spanned by the basis vectors of weight at least \(r\), for
\(r\in\mathbb Z\). Its stabilizer in \(\mathrm{GL}_I(B)\) consists of the
invertible matrices \(M\) satisfying \(M_{ij}=0\) whenever \(m_i<m_j\).
Write \(D(u)=\operatorname{diag}(u^{m_i})\) for \(u\in B^\times\).

**Proposition.** For every matrix \(M\) in the stabilizer there is a
polynomial family \(\mathcal C_M\in\mathrm{GL}_I(B[T])\) such that
\[
\mathcal C_M(u)=D(u)MD(u)^{-1}\qquad (u\in B^\times).
\]
The assignment \(M\mapsto\mathcal C_M\) is a group homomorphism.
The \((i,j)\)-entry of \(\mathcal C_M(0)\) is \(M_{ij}\) if \(m_i=m_j\)
and is zero otherwise.

**Proof.** Define the \((i,j)\)-entry of \(\mathcal C_M\) to be
\(M_{ij}T^{\max(m_i-m_j,0)}\). If \(M\) and \(N\) preserve the
filtration, a summand \(M_{ik}N_{kj}\) in their product can be nonzero
only if \(m_i\ge m_k\ge m_j\). For such an index \(k\), the two
exponents in the product add to \(m_i-m_j\). The polynomial assignment
is therefore multiplicative and preserves the identity. An invertible
block triangular matrix has block triangular inverse. Hence the family
of the inverse matrix is an inverse over \(B[T]\). The assertions about
specialization follow from the entry formula.
\(\square\)

**Proposition.** Let \(G\) be a real algebraic group with a closed
immersion \(f\colon G\to\mathrm{GL}_{I,\mathbb R}\), and let
\(c\colon\mathbb G_m\to G\) be a cocharacter for which
\(f(c(u))=D(u)\) at every real unit. Let \(P_f\) be the subgroup of
\(G(\mathbb R)\) whose image preserves the weight filtration. For each
\(g\in P_f\), there is a morphism \(\gamma_g\colon\mathbb A^1_{\mathbb R}\to G\)
whose value at every real unit \(u\) is \(c(u)gc(u)^{-1}\). Specialization
at zero gives a group homomorphism \(P_f\to G(\mathbb R)\) whose image
under \(f\) is obtained by retaining the equal-weight blocks. Its image
is the subgroup of \(G(\mathbb R)\) whose matrices are block diagonal for
the weight decomposition.

**Proof.** Apply the preceding construction to \(f(g)\). The resulting
polynomial curve in the general linear group factors through \(G\) at
every nonzero real parameter. For any regular function in the defining
ideal of \(G\), its pullback along the curve is a polynomial that
vanishes at infinitely many real parameters. The pullback is therefore
zero, so the entire curve factors through \(G\). Evaluation at zero
is multiplicative in the faithful matrix realization and hence in
\(G(\mathbb R)\). The resulting matrices are block diagonal, and every
block-diagonal point belongs to \(P_f\) and is fixed by specialization.
\(\square\)

**Proposition.** Retain the hypotheses on \(G\), \(f\), and \(c\), and let
\(B\) be any commutative real algebra. Denote by \(P_f(B)\) the subgroup
of \(G(B)\) whose matrices preserve the weight filtration. For each
\(g\in P_f(B)\), the polynomial conjugation family factors through
\(G\). At a nonzero real scalar in \(B\) it equals conjugation by the
corresponding real cocharacter value after base change. Evaluation at
zero maps \(P_f(B)\) onto the block-diagonal subgroup of \(G(B)\) and
fixes that subgroup. This specialization commutes with every
homomorphism of commutative real algebras.

**Proof.** Apply the first proposition over \(B\). At each positive
real scalar, the resulting point belongs to \(G(B)\) by base change of
the prescribed real cocharacter. The pullback of a function in the
defining ideal of \(G\) is consequently a polynomial in \(B[T]\) which
vanishes at all positive real scalars. For each real-linear functional
\(\ell\colon B\to\mathbb R\), applying \(\ell\) to its coefficients gives
a real polynomial with the same vanishing property. This scalar
polynomial is zero. Real-linear functionals separate points of the
real vector space \(B\), so each original coefficient is zero. Thus
the polynomial curve factors through \(G\).

The matrix of the specialization is the equal-weight block
projection by the first proposition. This gives multiplicativity,
identifies the image, and shows that block-diagonal points are fixed.
Applying a homomorphism of real algebras entrywise commutes with
retaining the equal-weight blocks. Injectivity of the faithful
representation on points over the target algebra then gives the
asserted compatibility in the original group.
\(\square\)

**Proposition.** Let \(G\) be an affine real algebraic group and let
\(c\colon\mathbb G_{m,\mathbb R}\to G\) be a cocharacter. Suppose that
the closed immersion \(f\colon G\hookrightarrow\mathrm{GL}_{I,\mathbb R}\)
sends \(c(u)\) to \(\operatorname{diag}(u^{m_i})\) for every real unit
\(u\), where the \(m_i\) are integers. Let \(B\) be a commutative real
algebra. For \(g\in G(B)\), the conjugation morphism
\[
\mathbb G_{m,B}\longrightarrow G_B,\qquad
t\longmapsto c_B(t)\,g\,c_B(t)^{-1}
\]
extends to \(\mathbb A^1_B\) if and only if \(g\) preserves the weight
filtration in \(f\).

**Proof.** The \((i,j)\)-entry of the matrix of the conjugation
morphism is \(f(g)_{ij}T^{m_i-m_j}\) in \(B[T,T^{-1}]\).
Indeed, the formula holds after evaluation at every positive real
scalar. Such evaluations distinguish Laurent polynomials over \(B\).
To see this, multiply a Laurent polynomial vanishing at all those
scalars by a sufficiently large power of \(T\). The resulting
polynomial also vanishes at all positive real scalars and is zero by
the real-linear-functional argument above. Since \(T\) is a unit in
\(B[T,T^{-1}]\), the original Laurent polynomial is zero.

If a morphism extending conjugation exists, its matrix entries belong
to \(B[T]\). For \(m_i<m_j\), comparison of the coefficient of
\(T^{m_i-m_j}\) shows \(f(g)_{ij}=0\). This is precisely the condition
that \(g\) preserve the filtration. Conversely, if \(g\) preserves the
filtration, the polynomial family in the preceding proposition is a
morphism \(\mathbb A^1_B\to G_B\). Its restriction and the conjugation
morphism have the same matrices at every positive real scalar, hence
the same Laurent matrix entries by the argument just given. The
closed immersion \(f_B\) implies equality of the two restrictions
as morphisms into \(G_B\).
\(\square\)

**Proposition.** Let \(G\) be an affine real algebraic group, let
\(f\colon G\to\mathrm{GL}_{I,\mathbb R}\) be a homomorphism, and fix the
integer weights \(m_i\). The assignment sending a commutative real
algebra \(B\) to the subgroup of \(G(B)\) preserving the weight filtration
in the representation \(f\) is represented by a closed subgroup scheme
of \(G\).

**Proof.** In the coordinate ring of \(G\), take the ideal generated by
the entries of the universal matrix with row weight strictly smaller
than column weight. A morphism from a test scheme factors through the
corresponding closed subscheme if and only if its pullback kills that
ideal. In the general linear group on the test scheme, these equations
are exactly the block triangular conditions on the matrix over its
global sections. The points satisfying them are a subgroup, and
pullback preserves that subgroup. The closed subscheme thus represents
a presheaf of groups and inherits the corresponding group structure.
The inclusion is a group homomorphism, and on an affine test scheme
the global-sections description gives exactly the original
algebra-valued point subgroup.
\(\square\)

**Corollary.** For a fixed cocharacter \(c\colon\mathbb G_{m,\mathbb R}\to G\),
the closed weight-filtration subgroup scheme of \(G\) is independent of the
choice of closed linear realization in which \(c\) acts diagonally.

**Proof.** For every commutative real algebra \(B\), the two closed
subgroup schemes have the same \(B\)-points by the extension criterion,
which depends only on \(c\). Both subgroup schemes are affine. Applying
the criterion to the universal point over the coordinate ring of each
subgroup gives the two inclusions over \(G\).
\(\square\)

**Proposition.** Suppose that \(f\) is a closed immersion and that a
cocharacter \(c\) has the diagonal real-point formula above. Let \(P\)
be the closed subgroup scheme representing the weight-filtration
stabilizer. Specialization at zero is induced by an idempotent
endomorphism of group schemes \(r\colon P\to P\). For every commutative
real algebra \(B\) its effect on the matrix of a \(B\)-point of \(P\)
is to retain the equal-weight blocks.

**Proof.** The subgroup \(P\) is affine because it is closed in \(G\).
Apply the algebra-valued specialization to the universal point over
the coordinate ring of \(P\). Its block-diagonal matrix satisfies
the filtration equations, so this point defines a morphism of schemes
\(r\colon P\to P\). Pulling back the entries of the universal matrix
shows that, on every test scheme, the effect of \(r\) is the equal-weight
block projection over its ring of global sections. This projection
preserves multiplication and the identity. Since the closed immersion
\(f\) is injective on test-scheme points, the morphism \(r\) is a group
homomorphism. The projection leaves every equal-weight block unchanged
and kills the other entries, so applying it twice gives the same
morphism.
\(\square\)

**Proposition.** Let \(U=\ker(r)\) be the equalizer of \(r\) and the
trivial homomorphism of \(P\). Then \(U\) is a closed subgroup scheme
of \(P\), and its points form a normal subgroup on every real test
scheme. For every commutative real algebra \(B\), a point \(g\in P(B)\)
belongs to \(U(B)\) if and only if \(f(g)_{ij}=\delta_{ij}\) whenever
\(m_i\leq m_j\), where \(\delta_{ij}\) is the corresponding entry of
the identity matrix.

**Proof.** Since \(P\) is affine, it is separated, so the equalizer
is closed. On any test scheme the equalizer is the kernel of the
induced group homomorphism, hence normal. When \(m_i<m_j\), the
required equality follows from the filtration equations. For
\(m_i=m_j\), it is exactly the condition that the corresponding entry
of the specialization be an entry of the identity matrix. The other
entries of the specialization vanish by its matrix formula. The
closed immersion \(f\) is injective on \(B\)-points, so these matrix
equalities are equivalent to \(r(g)=1\).
\(\square\)

**Corollary.** For every commutative real algebra \(B\) and every
\(g\in U(B)\), the matrix \(f(g)-1\) is nilpotent.

**Proof.** Order the blocks by the integral weights. By the preceding
proposition, \(f(g)-1\) is block triangular with zero diagonal blocks.
Its characteristic polynomial is the product of the characteristic
polynomials of the diagonal blocks, so it is a power of the
indeterminate. The Cayley–Hamilton theorem over \(B\) now gives the
assertion.
\(\square\)

**Proposition.** For every commutative real algebra \(B\) and every
\(g\in U(B)\), there exists a unique morphism
\(p_g\colon\mathbb A^1_B\to U_B\) such that \(p_g(q)=g^q\) for every
nonnegative integer \(q\). For every commutative \(B\)-algebra \(D\),
the induced map \(D\to U(D)\) is a homomorphism from the additive group.

**Proof.** Put \(N=f(g)-1\) and choose \(d\geq1\) with \(N^d=0\). For
\(j\geq1\), define
\[
\binom{T}{j}=\frac{T(T-1)\cdots(T-j+1)}{j!},\qquad
\binom{T}{0}=1.
\]
The matrix \(M(T)=\sum_{j=0}^{d-1}\binom{T}{j}N^j\) is invertible over
\(B[T]\). In fact, \(M(T)-1\) is a sum of commuting nilpotent matrices
and is therefore nilpotent. For each nonnegative integer \(q\), the
binomial theorem gives \(M(q)=f(g)^q\), since all powers of \(N\) of degree
at least \(d\) vanish. In particular, each of these evaluations lies in
the closed subgroup \(f(U)\).

The pullback of each equation defining \(f(U)\) is a polynomial in
\(B[T]\) vanishing at all nonnegative integers. Such a polynomial is
zero. Indeed, any nonzero coefficient is detected by some real linear
functional on \(B\). Applying this functional coefficientwise would
give a nonzero real polynomial vanishing at infinitely many points.
Thus the morphism with matrix \(M(T)\) factors through \(U_B\), and the
closed immersion into the general linear group identifies each value
at \(q\) with \(g^q\).

Since \(U\) is affine, two curves into \(U_B\) that agree at every
nonnegative integer are equal. Indeed, the difference of their pullbacks
of any regular function is zero by the same polynomial separation argument.
For a nonnegative integer \(q\), the curves \(T\mapsto p_g(T+q)\) and
\(T\mapsto p_g(T)g^q\) agree at every nonnegative integer, by the power
law, and are therefore equal. Fix \(s\in B\). By this identity, the curves
\(T\mapsto p_g(s+T)\) and \(T\mapsto p_g(s)p_g(T)\) also agree at every
nonnegative integer. They are equal, so \(p_g(s+t)=p_g(s)p_g(t)\) for every
\(t\in B\). Evaluation at zero gives the identity. After extension of
scalars to \(D\), the curve still interpolates all nonnegative integral
powers of the image of \(g\). Applying the same argument over \(D\) gives
the stated homomorphism. \(\square\)

**Corollary.** Let \(B\) be a commutative real algebra, let \(g\in U(B)\),
and put \(N=f(g)-1\). For every integer \(d\geq0\) satisfying \(N^d=0\),
define the truncated logarithm by
\[
\log(1+N)=\sum_{j=0}^{d-1}\frac{(-1)^j}{j+1}N^{j+1}.
\]
Write \(B[\epsilon]=B[T]/(T^2)\), where \(\epsilon\) is the class of
\(T\). The point \(p_g(\epsilon)\in U(B[\epsilon])\) reduces to the
identity under \(\epsilon\mapsto0\), and its matrix is
\(1+\epsilon\log(1+N)\). Thus \(\log(1+N)\) represents a tangent vector
of \(U_B\) at the identity in the faithful matrix representation.

**Proof.** The reduction is \(p_g(0)=1\). For each \(j\geq0\), in
\(B[\epsilon]\) one has
\[
\binom{\epsilon}{j+1}
=\frac{\epsilon(\epsilon-1)\cdots(\epsilon-j)}{(j+1)!}
=\epsilon\frac{(-1)^j}{j+1}.
\]
Substitution in the polynomial matrix of \(p_g\) gives the stated formula.
The terms omitted from the sum vanish by \(N^d=0\). \(\square\)

**Proposition.** Let \(L=\log(f(g))\) be the matrix in the preceding
corollary. Then \(L\) is nilpotent, and the matrix \(M(T)\) of the unique
power curve is the finite exponential
\[
M(T)=\exp(TL)=\sum_{j\geq0}\frac{T^jL^j}{j!}.
\]

**Proof.** Extend the coefficient algebra to \(B[T,\epsilon]/(\epsilon^2)\)
and apply the addition law at \(T\) and \(\epsilon\). The logarithm
formula gives
\[
M(T+\epsilon)=M(T)(1+\epsilon L).
\]
The coefficient of \(\epsilon\) on the left is \(M'(T)\), with the
derivative taken entrywise. Thus \(M'(T)=M(T)L\). Write
\(M(T)=\sum_{j\geq0}M_jT^j\), with coefficients zero beyond its degree.
Evaluation at zero gives \(M_0=1\), and comparison of coefficients gives
\((j+1)M_{j+1}=M_jL\). Induction yields \(j!M_j=L^j\). Since \(M(T)\) is
polynomial, a sufficiently large \(j\) has \(M_j=0\), which gives
\(L^j=0\) and the asserted finite formula. \(\square\)

**Lemma.** Let \(B\) be a commutative real algebra and \(p\in B[T]\).
Suppose that for every commutative \(B\)-algebra \(D\) and every finite
sum \(s\) of elements of \(D\) whose squares are zero, one has
\(p(s)=0\). Then \(p=0\).

**Proof.** In \(D[\varepsilon]/(\varepsilon^2)\), the parameter
\(s+\varepsilon\) is again such a sum. The identity
\(p(s+\varepsilon)=p(s)+\varepsilon p'(s)\) shows that \(p'\) satisfies
the same vanishing condition. If \(p\) has positive degree, induction on
degree gives \(p'=0\). Every positive integer is invertible in \(B\), so
\(p'=0\) implies that \(p\) is constant. Evaluation at the empty sum
gives \(p(0)=0\). \(\square\)

**Corollary.** Let \(B\) be a commutative real algebra, let \(Y\) be a
closed subscheme of an affine real scheme \(Z\), and let
\(v:\operatorname{Spec}B[T]\to Z\) be a morphism over \(\mathbb R\).
Suppose that for every commutative \(B\)-algebra \(D\) and every finite
sum \(s\) of elements of \(D\) whose squares are zero, the specialization
of \(v\) at \(T=s\) factors through \(Y\). Then \(v\) factors through \(Y\).

**Proof.** The pullback of each element of the defining ideal of \(Y\)
vanishes at every indicated specialization. By the lemma, its pullback
in \(B[T]\) is zero. Thus the homomorphism on coordinate algebras factors
through the quotient defining \(Y\). \(\square\)

**Proposition.** Let \(H\subseteq\operatorname{GL}_n\) be a closed real
subgroup scheme, let \(B\) be a commutative real algebra, and suppose
\(1+\varepsilon L\in H(B[\varepsilon]/(\varepsilon^2))\) for a nilpotent
matrix \(L\in\operatorname{Mat}_n(B)\). Then the finite exponential
\(M(T)=\sum_{j\geq0}T^jL^j/j!\) belongs to \(H(B[T])\).

**Proof.** The difference \(M(T)-1\) is nilpotent, since it is a polynomial
in \(L\) with zero constant term. Thus \(M(T)\) is invertible. Its
coefficients give \(M'=ML\) and \(M(0)=1\). Let \(D\) be a commutative
\(B\)-algebra, and extend the entries of \(L\) to \(D\). For any
\(t\in D\) with \(t^2=0\), the homomorphism sending \(\varepsilon\) to \(t\)
gives \(1+tL\in H(D)\). The polynomial Taylor identity gives
\(M(s+t)=M(s)+tM'(s)=M(s)(1+tL)\) for every \(s\in D\). Induction on the
number of summands therefore gives \(M(s)\in H(D)\) for every finite sum
\(s\) of square-zero elements. Apply the preceding corollary to the closed
immersion \(H\subseteq\operatorname{GL}_n\). \(\square\)

**Corollary.** Let \(U\) be the specialization kernel and let \(B\) be a
commutative real algebra. For every tangent point of \(U\) at the identity
over \(B\), write \(1+\varepsilon L\) for its matrix in the chosen faithful
representation. Then the finite exponential of \(TL\) belongs to \(U(B[T])\).

**Proof.** The kernel equations over the dual numbers force \(L_{ik}=0\)
whenever the row weight is at most the column weight. The matrix \(L\) is
therefore nilpotent. The preceding proposition applies to the closed
immersion of \(U\) into the general linear group. \(\square\)

**Proposition.** Let \(B\) be a commutative real algebra, and let \(U\) be
the specialization kernel. Evaluation of polynomial power curves at the
dual-number parameter gives a bijection from \(U(B)\) to
\[
\ker\bigl(U(B[\varepsilon]/(\varepsilon^2))\longrightarrow U(B)\bigr).
\]
For a tangent point whose matrix is \(1+\varepsilon L\), the inverse
sends that point to the value at \(T=1\) of the finite exponential curve
\(\exp(TL)\) in \(U\).

**Proof.** For each point of \(U(B)\), the polynomial power curve exists,
is unique, and takes the value \(1\) at zero. Its value at the dual-number
parameter therefore reduces to \(1\).

For a tangent point with matrix \(1+\varepsilon L\), let \(u\) be its finite
exponential curve in \(U\), with matrix \(M(T)\). For a polynomial matrix
satisfying \(M'=ML\), comparison of coefficients gives
\(j!M_j=M(0)L^j\) for every \(j\geq0\). Hence the initial value determines
the solution. For any \(s\in B\), the matrices \(M(T+s)\) and \(M(s)M(T)\)
satisfy the same equation with the same value \(M(s)\) at \(T=0\).
Thus \(M(s+t)=M(s)M(t)\) for every \(s,t\in B\). The faithful
representation gives \(u(q)=u(1)^q\) for every integer \(q\geq0\).
The constant and linear coefficients of \(M\) are \(1\) and \(L\), so
\(u(\varepsilon)\) is the original tangent point.

If a polynomial power curve has that tangent point as its value at
\(\varepsilon\), its matrix satisfies the same equation \(M'=ML\) and the
same initial condition. The matrices coincide, and faithfulness implies
that the curves coincide. Evaluation at one gives uniqueness of the
corresponding point of \(U(B)\). \(\square\)

**Proposition.** Suppose that the ambient affine real algebraic group is of
finite type. Then the specialization kernel \(U\) is smooth over
\(\mathbb R\). It is a smooth geometrically connected closed normal
unipotent subgroup of the cocharacter filtration group.

**Proof.** Write \(A=\mathcal O(U)\), and let \(e:A\to\mathbb R\) be
evaluation at the identity. Let \(a:D\to B\) be a surjection of
commutative real algebras, and choose an \(\mathbb R\)-linear section
\(s:B\to D\) of \(a\). A tangent point at the identity over \(B\) has
coordinate evaluation \(b\mapsto e(b)+\varepsilon\delta(b)\), where
\(\delta:A\to B\) is \(\mathbb R\)-linear and satisfies
\[\delta(bb')=e(b)\delta(b')+e(b')\delta(b)\qquad(b,b'\in A).\]
Since \(e(b)\) and \(e(b')\) are real scalars, the same rule holds for
\(s\circ\delta\). The evaluation \(b\mapsto e(b)+\varepsilon s(\delta(b))\)
is a tangent point over \(D\) lifting the original one.

Given \(x\in U(B)\), lift its tangent point obtained by evaluating its
power curve at \(\varepsilon\). The preceding bijection gives a point
\(w\in U(D)\) with the lifted tangent point. Applying \(a\) to the
coefficients of the power curve of \(w\) gives a power curve for its image
in \(U(B)\). Its value at \(\varepsilon\) is the original tangent point.
The uniqueness in the preceding proposition gives \(a(w)=x\).

This lifting property implies that \(A\) is formally smooth over
\(\mathbb R\). The closed immersion into the ambient finite-type group
implies that \(A\) is of finite type, hence of finite presentation over
\(\mathbb R\). Thus \(U\) is smooth. Closedness, geometric connectedness,
normality, and unipotence are the properties proved above for the same
subgroup. \(\square\)

**Proposition.** For every commutative real algebra \(B\) and every
\(g\in U(B)\), conjugation of \(g\) by the cocharacter extends to an
algebraic morphism \(\mathbb A^1_B\to U_B\). Its values at \(0\) and
\(1\) are \(1\) and \(g\), respectively.

**Proof.** The polynomial extension in \(G_B\) has \((i,j)\)-entry
\(f(g)_{ij}T^{\max(m_i-m_j,0)}\). When \(m_i\leq m_j\), the exponent
is zero and the entry is \(\delta_{ij}\). The extension therefore
satisfies the equations of \(U\) over \(B[T]\). At \(0\) its matrix
is the identity by the formula for specialization, and at \(1\)
conjugation is by the identity. Injectivity of the faithful
representation gives the asserted endpoints.
\(\square\)

**Proposition.** For each commutative real algebra \(B\), write
\(d_t\colon P(B)\to P(B)\) for evaluation at \(t\in B\) of polynomial
cocharacter conjugation. Each \(d_t\) is a group endomorphism, and
\(d_1=1_{P(B)}\) and \(d_t\circ d_s=d_{ts}\) for all \(s,t\in B\).
Each \(d_t\) restricts to a group endomorphism of \(U(B)\), and
\(d_0\) sends every point of \(U(B)\) to the identity. For every
homomorphism \(a\colon B\to D\) of real algebras, base change sends
\(d_t(g)\) to \(d_{a(t)}(g_D)\), where \(g_D\) denotes the base change
of \(g\). These identities give an action of the multiplicative
monoid of \(B\) on \(U(B)\) by group endomorphisms.

**Proof.** The polynomial matrix family is multiplicative, so its
evaluation at \(t\) preserves products and the identity. Every
forbidden entry of \(f(g)\) remains zero after multiplication by
\(t^{\max(m_i-m_j,0)}\). Thus the evaluation preserves \(P(B)\).
For each pair of indices, successive evaluations at \(s\) and \(t\)
multiply the entry by \(s^{\max(m_i-m_j,0)}t^{\max(m_i-m_j,0)}\).
This factor equals \((ts)^{\max(m_i-m_j,0)}\). Evaluation at \(1\)
fixes every entry, so faithfulness gives the action identities.

For a point of \(U(B)\), the entries at \(m_i\leq m_j\) are fixed by
every \(d_t\), since the exponent is zero. Thus \(d_t\) preserves
\(U(B)\). At \(t=0\) the entries at strictly greater row weights
vanish, so the entire matrix is the identity. Finally a homomorphism
of coefficient algebras preserves multiplication and powers, giving
the base-change identity entry by entry. Faithfulness gives the
equality in the original group.
\(\square\)

**Proposition.** Let \(A=\mathcal O(U)\) be the coordinate algebra of
the specialization kernel. There exists an \(\mathbb R\)-algebra
homomorphism \(\delta\colon A\to A[T]\) with the following property.
For every commutative real algebra \(B\), let \(a\colon A\to B\)
correspond to \(g\in U(B)\). For every \(t\in B\), the point
\(d_t(g)\) corresponds to \(\operatorname{ev}_{a,t}\circ\delta\),
where \(\operatorname{ev}_{a,t}\colon A[T]\to B\) extends \(a\)
and sends \(T\) to \(t\).
For \(j\geq 0\), define \(A_j=\{b\in A:\delta(b)=bT^j\}\).
Then \(A=\bigoplus_{j\geq 0}A_j\) is a graded real algebra, and
\(A_0\) is the image of \(\mathbb R\) in \(A\).

**Proof.** Let \(u\in U(A)\) correspond to the identity of \(A\), and
write \(u_{A[T]}\) for its image under extension of scalars along
\(A\to A[T]\). Define \(\delta\) to be the homomorphism corresponding
to \(d_T(u_{A[T]})\in U(A[T])\). By the base-change identity, the image
of this point under \(\operatorname{ev}_{a,t}\) is \(d_t(g)\), because
\(\operatorname{ev}_{a,t}\) restricts to \(a\) on \(A\).

For \(b\in A\), write \(\delta(b)=\sum_j b_jT^j\). Over \(A[S,T]\),
evaluate the action first at \(S\) and then at \(T\) on the universal
point extended from \(A\). The first evaluation replaces the coefficient
map by \(\delta\) with variable \(S\). Since the successive evaluations
equal evaluation at \(ST\), one has
\[
\sum_j \delta(b_j)(S)T^j=\sum_j b_j S^jT^j.
\]
Comparing coefficients of \(T^j\) gives \(b_j\in A_j\). Evaluation at
\(T=1\) gives \(b=\sum_j b_j\). If a finite sum of elements of distinct
degrees is zero, applying \(\delta\) and comparing coefficients shows
that each summand is zero. Multiplicativity of \(\delta\) gives
\(A_iA_j\subseteq A_{i+j}\). Finally, evaluation at \(T=0\) gives
\(b_0=b(1_U)\) as a constant function. Every real constant lies in
\(A_0\) because \(\delta\) is a real algebra homomorphism. \(\square\)

**Proposition.** For every \(s\in\mathbb R\), evaluation of \(\delta\)
at \(T=s\) is the pullback of a real group scheme endomorphism of
\(U\). In every realization of \(U\) as the spectrum of a commutative
real Hopf algebra, the corresponding pullback preserves the coproduct
and the counit.

**Proof.** Let \(v_s\colon U\to U\) be the morphism associated with
evaluation of \(\delta\) at \(s\). By the formula for evaluation after
change of coefficients, postcomposition with \(v_s\) on \(U(B)\) is
\(d_{s\cdot 1_B}\) for every commutative real algebra \(B\). Taking
\(B=\mathbb R\) and the identity point shows that \(v_s\) preserves the
identity. The product \(U\times_{\mathbb R}U\) is affine. Take \(B\)
to be its coordinate algebra and take the two projections as points of
\(U(B)\). Preservation of their product gives the equality
\(v_s\circ\mu=\mu\circ(v_s\times v_s)\), where \(\mu\) is the group
multiplication. Thus \(v_s\) is a group scheme endomorphism. Under the
contravariant correspondence between affine group schemes and
commutative Hopf algebras, its pullback is a Hopf algebra
endomorphism. \(\square\)

**Proposition.** In every coordinate Hopf algebra realization \(D\) of
\(U\), each nonzero finite-dimensional right \(D\)-comodule contains a
nonzero fixed vector. For a coaction \(\rho\colon V\to V\otimes D\), a
fixed vector is a vector \(v\) satisfying \(\rho(v)=v\otimes1\).

**Proof.** Transport the grading of \(\mathcal O(U)\) to \(D\) by the
coordinate algebra isomorphism. Choose a basis \((a_i)_i\) of homogeneous
elements, write \(w_i\) for the degree of \(a_i\), and let \(\ell_i\) be
the corresponding coordinate functionals. The scalar endomorphism
\(\phi\) at \(2\) satisfies \(\phi(a_i)=2^{w_i}a_i\), and hence
\(\ell_j\circ\phi=2^{w_j}\ell_j\) for every \(j\).

Let \(\Delta\) and \(\epsilon\) denote the coproduct and counit of \(D\).
If \(w_i\leq w_j\), set
\(y=(\operatorname{id}_D\otimes\ell_j)\Delta(a_i)\), with
\(D\otimes_{\mathbb R}\mathbb R\) identified with \(D\). Coproduct compatibility
gives \(2^{w_j}\phi(y)=2^{w_i}y\). Each nonzero homogeneous component
of \(y\) therefore has degree \(k\) with \(w_j+k=w_i\), so \(y\) is
constant. The counit identity gives \(\epsilon(y)=\ell_j(a_i)\), whence
\(y=\ell_j(a_i)1\).

Choose a basis \((v_b)_b\) of \(V\), and write
\(\rho(v_b)=\sum_i v_{b,i}\otimes a_i\) with finitely many nonzero terms.
By the counit identity of the comodule, at least one coefficient is
nonzero. Choose \(b,j\) with \(v_{b,j}\ne0\) and \(w_j\) maximal among
all such coefficients. Contract the last factor of the coassociativity
identity for \(\rho(v_b)\) by \(\ell_j\). The preceding formula gives
\[
\rho(v_{b,j})=\sum_i v_{b,i}\otimes \ell_j(a_i)1
=v_{b,j}\otimes1.
\]
Thus \(v_{b,j}\) is a nonzero fixed vector. \(\square\)

**Corollary.** If \(G\) is locally of finite type over \(\mathbb R\), the
specialization kernel \(U\) is a unipotent algebraic group.

**Proof.** The inclusions \(U\subseteq P\subseteq G\) are closed
immersions. Their composite makes \(U\) an affine group scheme locally
of finite type over \(\mathbb R\). By the
[[node:reductive_groups.unipotent_radical_definition|coordinate Hopf criterion]],
the preceding proposition applied to the canonical coordinate Hopf
algebra of \(U\) gives unipotence. \(\square\)

**Corollary.** The real group scheme \(U\) is geometrically connected.

**Proof.** Let \(F/\mathbb R\) be a field extension and let \(x\) be a
point of the underlying space of \(U_F\). Its residue-field morphism
\(\operatorname{Spec}\kappa(x)\to U_F\) gives a point over the
commutative real algebra \(\kappa(x)\). Applying the proposition
and using the induced \(F\)-algebra structure on \(\kappa(x)\)
gives a morphism
\(\mathbb A^1_{\kappa(x)}\to U_F\). The images of its points at
\(0\) and \(1\) are the identity point of \(U_F\) and \(x\).
The source is irreducible, so its image is preconnected. It follows
that every \(x\) belongs to the connected component of the identity,
and hence \(U_F\) is connected.
\(\square\)

**Proposition.** Retain the hypotheses of the preceding proposition. For
each \(u\in\mathbb R^\times\) with \(u>1\), set \(L=Z_G(c(u))\), the
algebraic centralizer of the real point \(c(u)\). The inclusion of \(L\)
in \(G\) factors through \(s\colon L\to P\), and specialization factors as
\(r=s\circ p\) for a homomorphism \(p\colon P\to L\). These morphisms
satisfy \(p\circ s=1_L\). For every real group scheme \(K\) and every
homomorphism \(x\colon K\to P\), one has \(r\circ x=x\) if and only if
there exists a unique homomorphism \(y\colon K\to L\) with \(s\circ y=x\).

**Proof.** Since \(u>1\), the equality \(u^{m_i}=u^{m_j}\) holds if and
only if \(m_i=m_j\). By the diagonal centralizer criterion in
[[node:unitary_shimura.algebraic_imaginary_centralizer]], the matrices of
the \(B\)-points of \(L\), for every commutative real algebra \(B\), vanish
at every pair of indices of unequal weight. They therefore satisfy the
equations of \(P\). Conversely the specialization of a \(B\)-point of
\(P\) satisfies the equations of \(L\), and specialization fixes all
\(B\)-points of \(L\).

Apply these assertions to the universal points over the coordinate
rings of the affine schemes \(L\) and \(P\). The first two assertions
give the morphisms \(s\) and \(p\), which are group homomorphisms by
cancellation of their respective subgroup inclusions into \(G\).
The third assertion gives \(p\circ s=1_L\). If \(r\circ x=x\), the required
factorization is \(y=p\circ x\), and any factorization must have this
form since \(p\circ s=1_L\). Conversely \(r\circ s=s\), so every such
factorization gives \(r\circ x=x\).
\(\square\)

**Proposition.** In the preceding setting, let \(U=\ker(r)\).
Multiplication by the centralizer section defines an isomorphism of real
schemes
\[
U\times_{\mathbb R} L\xrightarrow{\ \sim\ }P,\qquad
(u,\ell)\longmapsto u\,s(\ell).
\]
Its inverse has second projection \(p\colon P\to L\).

**Proof.** Since \(p\circ s=1_L\) and \(r=s\circ p\), the kernels of
\(r\) and \(p\) agree. For any real test scheme \(T\) and \(g\in P(T)\),
the element \(g\,s(p(g))^{-1}\) belongs to \(U(T)\). Multiplication and
inversion define this expression as a morphism from \(P\) to \(P\).
Its composite with \(p\) is the trivial morphism, so the equalizer
property gives a morphism from \(P\) to \(U\). Together with \(p\) it
defines
\[
P\longrightarrow U\times_{\mathbb R} L,\qquad
g\longmapsto \bigl(g\,s(p(g))^{-1},p(g)\bigr).
\]
Multiplying the two coordinates recovers \(g\). Conversely,
\(p(u\,s(\ell))=\ell\), and \(u\,s(\ell)s(\ell)^{-1}=u\). These
identities hold on every test scheme, so the two morphisms are
inverse.
\(\square\)

**Proposition.** Let \(G\) be a smooth affine real algebraic group
whose Lie algebra \(\mathfrak g\) is semisimple, and let
\(\mathfrak a\subseteq\mathfrak g\) be a split Cartan subalgebra.
Let \(\nu\colon\mathfrak a\to\mathbb C\) be real linear, and write
\(H_\nu\in\mathfrak a\) for the Killing-form dual of
\(\operatorname{Im}\nu\). Let \(L\subseteq G\) be a closed subgroup
whose real points centralize the exponential line of \(H_\nu\), with
\[
L(\mathbb R)=Z_{G(\mathbb R)}\bigl(\{\exp(tH_\nu):t\in\mathbb R\}\bigr).
\]
Suppose that \(p\colon P\to L\) and \(s\colon L\to P\) are algebraic
group homomorphisms with \(p\circ s=1_L\). If \(N\) is a smooth affine
normal unipotent subgroup of \(P\), then the differential of
\(N\hookrightarrow P\xrightarrow{p}L\hookrightarrow G\) on real
points is zero.

**Proof.** Denote the composite on real points by \(q\), and let
\(V=\operatorname{im}(dq_1)\subseteq\mathfrak g\). By the tangent
description of the exponential-line centralizer, \(V\) is contained
in \(\mathfrak l=Z_{\mathfrak g}(H_\nu)\).

For \(X\in\mathfrak l\) and \(t\in\mathbb R\), the element
\(g_t=\exp(tX)\) belongs to \(L(\mathbb R)\) because \([X,H_\nu]=0\).
Normality of \(N\) implies that conjugation by \(s(g_t)\) restricts
to an algebraic group homomorphism \(c_t\colon N\to N\). Indeed,
normality applied to the universal point of \(N\) gives the
factorization of conjugation through the inclusion of \(N\), and
cancellation of that inclusion shows that the factorization preserves
multiplication and identity. On real points,
\(q\circ c_t=\operatorname{Int}(g_t)\circ q\), where
\(\operatorname{Int}(g_t)\) is conjugation by \(g_t\). Differentiation
at the identity gives \(\operatorname{Ad}(g_t)V\subseteq V\).
For every \(Y\in V\), the curve \(t\mapsto\operatorname{Ad}(g_t)Y\)
lies in the closed subspace \(V\), so its derivative at zero,
\([X,Y]\), lies in \(V\). Hence \(V\) is an ideal of \(\mathfrak l\).

Every element of \(V\) has nilpotent adjoint action on \(\mathfrak g\)
by the differential criterion for a smooth unipotent source in
[[node:reductive_groups.unipotent_radical_definition]]. The vanishing
criterion for ideals of the imaginary-parameter Lie centralizer in
[[node:unitary_shimura.imaginary_levi_cartan]] gives \(V=0\).
\(\square\)

**Proposition.** Let \(H\) and \(G\) be smooth affine real algebraic
groups, and suppose that \(H\) is unipotent. If the differential at the
identity of a homomorphism \(f\colon H\to G\) on real points is zero,
then \(f\) is trivial.

**Proof.** Let \(B\) be a commutative real algebra. A point of \(H\)
over \(B[\varepsilon]/(\varepsilon^2)\) whose reduction modulo
\(\varepsilon\) is the identity is given by a coordinate homomorphism of
the form \(a\mapsto e(a)+\varepsilon d(a)\), where \(e\) is evaluation
at the real identity followed by \(\mathbb R\to B\). Thus
\[
d(ab)=e(a)d(b)+e(b)d(a).
\]
For any real linear functional \(\ell\colon B\to\mathbb R\), the map
\(a\mapsto e_{\mathbb R}(a)+\varepsilon\ell(d(a))\) defines a real
tangent point at the identity, since the identity evaluation
\(e_{\mathbb R}\) takes values in \(\mathbb R\). The differential
hypothesis implies that \(\ell(d(f^*c))=0\) for every regular
function \(c\) on \(G\). Linear functionals separate the elements
of \(B\), so the image under \(f\) of every such tangent point over
\(B\) is the identity.

Fix \(x\in H(B)\) and choose a closed matrix realization of \(H\).
By the [[node:reductive_groups.unipotent_radical_definition|nilpotence
of its matrix deviation from the identity]], the powers
of \(x\) are interpolated by a polynomial curve \(u\) in \(H\).
The composite \(f\circ u\) interpolates the powers of \(f(x)\) and
takes the identity value at the dual-number parameter
\(\varepsilon\), by the preceding argument. The constant identity
curve has the same infinitesimal matrix in a closed matrix realization
of \(G\). By uniqueness for polynomial power curves with a prescribed
infinitesimal matrix, \(f(x)=1\). This holds for all \(B\). In particular,
taking the universal point over \(\mathcal O(H)\) gives the triviality
of \(f\) as an algebraic group homomorphism.
\(\square\)

**Corollary.** In the setting of the cocharacter filtration attached
to an imaginary parameter of the split Cartan of a smooth affine real
algebraic group with semisimple Lie algebra, the kernel of
block-diagonal specialization is the unipotent radical of the
filtration subgroup scheme.

**Proof.** Write \(P\) for the filtration subgroup scheme, \(L\) for
the algebraic centralizer of the time-one point, \(p\colon P\to L\)
for the projection, and \(s\colon L\to P\) for its section. The
specialization is \(r=s\circ p\). Let \(N\) be a smooth geometrically
connected closed normal unipotent subgroup of \(P\). The composite
\(N\hookrightarrow P\xrightarrow{p}L\hookrightarrow G\) has zero
real Lie differential by the ideal calculation. The preceding
proposition implies that the composite is trivial. Since
\(L\hookrightarrow G\) is a monomorphism, the restriction of \(p\)
to \(N\) is trivial. Thus the inclusion of \(N\) factors through
\(\ker(r)\). The specialization kernel is itself a smooth
geometrically connected closed normal unipotent subgroup by the
preceding results. It is therefore the greatest such subgroup.
\(\square\)

**Definition.** Let \(\mathfrak g\) be a finite-dimensional real Lie
algebra with Cartan subalgebra \(\mathfrak a\). For a map
\(\chi:\mathfrak a\to\mathbb R\), put
\[
\mathfrak g_\chi=\{x\in\mathfrak g:
\text{ for every }h\in\mathfrak a\text{ there exists }k\in\mathbb N
\text{ such that }(\operatorname{ad}h-\chi(h)\operatorname{id})^k x=0\}.
\]
This is the generalized weight space of \(\chi\). Write
\(\Phi=\{\chi:\mathfrak a\to\mathbb R:
\chi\ne0,\ \mathfrak g_\chi\ne\{0\}\}\).

**Lemma (matrix entries of generalized weight vectors).** Let \(n\)
be a nonnegative integer, let \(H\in\mathfrak a\), let
\(D:\mathfrak g\to\mathfrak{gl}_n(\mathbb R)\) be a Lie algebra
homomorphism, and suppose that
\(D(H)=\operatorname{diag}(w_1,\ldots,w_n)\), where
\(w_1,\ldots,w_n\in\mathbb R\). If \(x\in\mathfrak g_\chi\)
and \(D(x)_{ij}\ne0\), then \(w_i-w_j=\chi(H)\).

**Proof.** Put \(A=\operatorname{ad}H-\chi(H)\operatorname{id}\).
The matrix commutator formula gives
\[
D(Ay)_{ij}=(w_i-w_j-\chi(H))D(y)_{ij}
\qquad(y\in\mathfrak g).
\]
Induction gives, for every \(k\in\mathbb N\),
\[
D(A^k x)_{ij}=(w_i-w_j-\chi(H))^kD(x)_{ij}.
\]
Choose \(k\) with \(A^k x=0\), as permitted by the definition of
\(\mathfrak g_\chi\). Since \(D(x)_{ij}\ne0\), the displayed
identity forces \((w_i-w_j-\chi(H))^k=0\), and hence
\(w_i-w_j=\chi(H)\). \(\square\)

**Proposition (positive generalized weight spaces).** Retain this
notation. Suppose that \(\operatorname{ad}h\) is triangularizable
over \(\mathbb R\) for every \(h\in\mathfrak a\), and that
\(D\) is injective. Define
\[
V_w=\{x\in\mathfrak g:D(x)_{ij}=0
\text{ whenever }w_i\leq w_j\}.
\]
Then
\[
V_w=\sum_{\substack{\chi\in\Phi\\\chi(H)>0}}\mathfrak g_\chi.
\]

**Proof.** The zero generalized weight space is \(\mathfrak a\).
Apply the lemma to each \(h\in\mathfrak a\), with generalized
weight zero. The matrix \(D(h)\) has entries only where
\(w_i=w_j\). Consequently left and right multiplication by
\(D(h)\) preserve the matrix condition defining \(V_w\).
Indeed, if \(w_i\leq w_j\), a nonzero factor \(D(h)_{ik}\)
requires \(w_k=w_i\leq w_j\), whereas a nonzero factor
\(D(h)_{kj}\) requires \(w_i\leq w_j=w_k\). In each case the
other factor vanishes for a vector of \(V_w\). Thus \(V_w\)
is stable under the adjoint action of \(\mathfrak a\).

The generalized weight decomposition for a triangularizable
representation of a nilpotent Lie algebra gives
\[
V_w=\sum_\chi(V_w\cap\mathfrak g_\chi).
\]
If \(\chi(H)>0\), the lemma gives
\(\mathfrak g_\chi\subseteq V_w\). If \(\chi(H)\leq0\) and
\(x\in V_w\cap\mathfrak g_\chi\), every nonzero entry of
\(D(x)\) would satisfy both \(w_i>w_j\) and
\(w_i-w_j=\chi(H)\leq0\), a contradiction. Hence \(D(x)=0\)
and \(x=0\), by injectivity. This proves the asserted sum.
\(\square\)

**Theorem (the specialization kernel at an arbitrary Cartan element).**
Let \(G\) be a smooth affine real algebraic group, put
\(\mathfrak g=\operatorname{Lie}(G(\mathbb R))\), and let
\(\mathfrak a\) be a Cartan subalgebra such that
\(\operatorname{ad}h\) is triangularizable over \(\mathbb R\)
for every \(h\in\mathfrak a\). Fix \(H\in\mathfrak a\).
Let \(n\) be a nonnegative integer and let
\(f:G\hookrightarrow\operatorname{GL}_n\) be a closed
algebraic embedding, and suppose that real numbers \(w_i\)
satisfy
\[
f(\exp(tH))=\operatorname{diag}(e^{tw_1},\ldots,e^{tw_n})
\qquad(t\in\mathbb R).
\]
Let \(m_i\in\mathbb Z\) satisfy
\(m_i<m_j\Longleftrightarrow w_i<w_j\) for all \(i,j\).
Let \(P\leq G\) be the closed weight-filtration subgroup defined
by \(f\) and the weights \(m_i\). Let \(r:P\to P\) be an
algebraic homomorphism whose matrix on every algebra-valued point
is obtained by retaining precisely the entries with equal weights.
Put \(U=\ker r\), and suppose that \(U\) is smooth. Then the
differential image of the original inclusion \(U\hookrightarrow G\)
is
\[
\sum_{\substack{\chi\in\Phi\\\chi(H)>0}}\mathfrak g_\chi.
\]

**Proof.** Let \(D=df_1\). Naturality of the exponential and the
given formula, differentiated at \(t=0\), give
\(D(H)=\operatorname{diag}(w_1,\ldots,w_n)\). The homomorphism
\(D\) is injective because \(f\) is a closed embedding. The
dual-number criterion for the original specialization kernel gives
\[
x\in\operatorname{im}\bigl(\operatorname{Lie}(U(\mathbb R))
\to\mathfrak g\bigr)
\quad\Longleftrightarrow\quad
D(x)_{ij}=0\text{ whenever }m_i\leq m_j.
\]
The order equivalence identifies these inequalities with
\(w_i\leq w_j\). Apply the preceding proposition. \(\square\)

**Corollary (the filtration differential image).** Retain the
hypotheses of the theorem and suppose also that \(P\) is smooth.
Let \(T\) be a smooth affine real algebraic group. Suppose that
algebraic homomorphisms \(s:T\to P\) and \(p:P\to T\) satisfy
\[
p\circ s=\operatorname{id}_T,\qquad r=s\circ p.
\]
Let \(j:T\to G\) be the composite of \(s\) with the original
inclusion of \(P\), and suppose that
\(\operatorname{im}(dj_1)=\mathfrak a\). Then the differential
image of the original inclusion \(P\hookrightarrow G\) is
\[
\mathfrak a+
\sum_{\substack{\chi\in\Phi\\\chi(H)>0}}\mathfrak g_\chi.
\]

**Proof.** Differentiating \(p\circ s=\operatorname{id}_T\)
gives \(dp_1\,ds_1=\operatorname{id}\). Every
\(v\in\operatorname{Lie}(P(\mathbb R))\) has the decomposition
\[
v=(v-ds_1dp_1v)+ds_1dp_1v.
\]
The first summand belongs to \(\ker(dr_1)\), which is the
differential image of \(\operatorname{Lie}(U(\mathbb R))\)
because \(U\) is the smooth algebraic kernel. The second summand
belongs to the image of \(ds_1\). The chain rule for the original
inclusions therefore expresses the differential image of \(P\)
as the sum of the differential images of \(U\) and \(T\).
Apply the theorem and the prescribed equality
\(\operatorname{im}(dj_1)=\mathfrak a\). \(\square\)

**Lemma (the diagonal Cartan action).** Let \(\mathfrak g\) be a
real Lie algebra with Cartan subalgebra \(\mathfrak a\), and let
\(H\in\mathfrak a\). Suppose that an injective Lie homomorphism
\(D:\mathfrak g\to\mathfrak{gl}_n(\mathbb R)\) satisfies
\(D(H)=\operatorname{diag}(w_1,\ldots,w_n)\). For every
generalized weight \(\chi:\mathfrak a\to\mathbb R\) and every
\(x\in\mathfrak g_\chi\), one has
\[
[H,x]=\chi(H)x.
\]

**Proof.** The preceding matrix weight calculation gives
\(w_i-w_j=\chi(H)\) whenever \(D(x)_{ij}\ne0\). At a zero
entry both sides of
\[
[D(H),D(x)]_{ij}=(w_i-w_j)D(x)_{ij}
=\chi(H)D(x)_{ij}
\]
are zero. Hence \(D([H,x])=D(\chi(H)x)\), and injectivity
of \(D\) gives the assertion. \(\square\)

**Corollary (the regular Lie centralizer).** Retain the notation of
the lemma. Suppose that \(\mathfrak g\) is finite-dimensional,
that \(\operatorname{ad}h\) is triangularizable over
\(\mathbb R\) for every \(h\in\mathfrak a\), and that
\(\alpha(H)\ne0\) for every nonzero root \(\alpha\).
Then \(\ker(\operatorname{ad}H)=\mathfrak a\).

**Proof.** The zero generalized weight space is \(\mathfrak a\).
The lemma therefore gives \([H,\mathfrak a]=0\). The kernel
\(W=\ker(\operatorname{ad}H)\) is stable under
\(\mathfrak a\): for \(h\in\mathfrak a\) and \(x\in W\),
the Jacobi identity gives
\[
[H,[h,x]]=[[H,h],x]+[h,[H,x]]=0.
\]
The generalized weight decomposition thus gives
\(W=\sum_\chi(W\cap\mathfrak g_\chi)\). If \(\chi\ne0\),
the lemma and regularity imply that
\(0=[H,x]=\chi(H)x\) only when \(x=0\). The zero-weight
summand is \(\mathfrak a\), which proves the equality.
\(\square\)

**Lemma (the exponential centralizer differential).** Let \(G\) be
a smooth affine real algebraic group, let \(j:A\to G\) be an
algebraic homomorphism from a split real torus, and let
\(H\in\operatorname{im}(dj_1)\). Put
\(L=Z_G(\exp H)\). Under the differential of the original
inclusion \(L\hookrightarrow G\), the image of
\(\operatorname{Lie}(L(\mathbb R))\) is
\(\ker(\operatorname{ad}H)\).

**Proof.** The algebraic centralizer \(L\) is smooth by the
split-torus exponential smoothness theorem. Its real points are the
centralizer of the entire line \(\exp(\mathbb R H)\), by the
[[node:unitary_shimura.algebraic_imaginary_centralizer|split-torus centralizer comparison]].
Differentiation of curves in this group centralizer puts the
inclusion differential image in \(\ker(\operatorname{ad}H)\).
For this assertion one may pass through a faithful smooth matrix
representation: differentiating commutation with every
\(\exp(tH)\) gives precisely \([H,X]=0\).

Conversely, suppose that \([H,X]=0\). In a faithful smooth
matrix representation, the commuting tangent matrices have
commuting exponentials. Hence \(\exp H\) commutes with
\(\exp(tX)\) for every \(t\in\mathbb R\). Differentiating
at zero gives \(\operatorname{Ad}(\exp H)X=X\). The smooth
algebraic centralizer is the equalizer of conjugation by
\(\exp H\) and the identity. The differential equalizer
criterion therefore puts \(X\) in its inclusion differential
image. This proves the reverse inclusion. \(\square\)

**Proposition.** Let \(G\) be a smooth affine real algebraic group with
semisimple Lie algebra \(\mathfrak g\), and let \(\mathfrak a\) be a
split Cartan subalgebra of \(\mathfrak g\). Let \(\nu\colon
\mathfrak a\to\mathbb C\) be real linear. In the ordered diagonal
realization of the filtration attached to the Killing-form dual
\(H_\nu\) of \(\operatorname{Im}\nu\), let \(U\) be the kernel of
block-diagonal specialization. Write \(\mathfrak g_\alpha\) for the root
space of \(\alpha\) and \(\Phi_\nu^+\) for the set of roots \(\alpha\)
such that \(\operatorname{Im}\nu(\alpha^\vee)>0\). Under the differential
of the inclusion \(U\hookrightarrow G\), the image of the Lie algebra of
\(U(\mathbb R)\) is
\[
\bigoplus_{\alpha\in\Phi_\nu^+}\mathfrak g_\alpha.
\]

**Proof.** Let \(D\) be the differential of the faithful matrix
representation, and write \(D(H_\nu)=\operatorname{diag}(w_1,\ldots,w_n)\).
The order of the cocharacter weights agrees with the order of the real
numbers \(w_i\). A tangent vector \(X\in\mathfrak g\) is represented by a
point at the identity over the real dual numbers whose matrix is
\(1+\varepsilon D(X)\). The equations of the filtration and its
specialization show that this point factors through \(U\) precisely when
\(D(X)_{ij}=0\) whenever \(w_i\leq w_j\). A factorization over the dual
numbers reduces to the identity in \(U(\mathbb R)\), since the inclusion
of \(U\) is a monomorphism. Naturality of the tangent comparison for
smooth real algebraic groups therefore identifies this condition with
membership in the differential image.

Denote that image by \(V\). For \(Y\in\mathfrak a\), the commutation
relation \([H_\nu,Y]=0\) implies \(D(Y)_{ij}=0\) unless \(w_i=w_j\).
Thus both multiplication by \(D(Y)\) on the left and multiplication by
\(D(Y)\) on the right preserve the strict weight-raising condition.
Consequently \(V\) is stable under \(\mathfrak a\) and decomposes into
its intersections with the Cartan weight spaces. For a vector \(X\)
of weight \(\alpha\), one has
\[
(w_i-w_j)D(X)_{ij}=\alpha(H_\nu)D(X)_{ij}.
\]
If \(\alpha(H_\nu)>0\), every such vector satisfies the strict
weight-raising condition. If \(\alpha(H_\nu)\leq 0\) and \(X\in V\),
the displayed identity forces every entry of \(D(X)\) to vanish. The
injectivity of \(D\) gives \(X=0\). Finally, the positivity criterion
for the Killing-form dual identifies \(\alpha(H_\nu)>0\) with
\(\operatorname{Im}\nu(\alpha^\vee)>0\).
\(\square\)

**Lemma.** Let \(f,g\colon K\to G\) be homomorphisms of smooth affine real
algebraic groups. Suppose the equalizer \(E\) of \(f\) and \(g\) is
smooth. The differential image of \(E(\mathbb R)\) in the Lie algebra
of \(K(\mathbb R)\) is the kernel of \(df_1-dg_1\).

**Proof.** A tangent vector at the identity of \(K\) determines a point
over the real dual numbers that reduces to the identity. This point
factors through \(E\) if and only if its images under \(f\) and \(g\)
coincide. Naturality of the tangent-point correspondence identifies
these images with the tangent points of \(df_1(X)\) and \(dg_1(X)\).
The correspondence is injective. Moreover, a factorization through \(E\)
reduces to the identity of \(E\) because the inclusion is a monomorphism.
The factor is therefore a tangent point of \(E\).
\(\square\)

**Proposition.** Retain the hypotheses on \(G\), \(\mathfrak a\), and
\(\nu\) of the root-space formula for \(U\). Let \(P\) be the filtration
subgroup and \(L\) the algebraic centralizer of \(\exp H_\nu\), with
projection \(p\colon P\to L\) and section \(s\colon L\to P\).
Suppose \(P\) and \(L\) are smooth. Write \(\mathfrak l\) and
\(\mathfrak p\) for the differential images of their real Lie algebras
in \(\mathfrak g\). Then
\[
\begin{aligned}
\mathfrak l &= \mathfrak a\oplus
  \bigoplus_{\operatorname{Im}\nu(\alpha^\vee)=0}\mathfrak g_\alpha,\\
\mathfrak p &= \mathfrak a\oplus
  \bigoplus_{\operatorname{Im}\nu(\alpha^\vee)\geq0}\mathfrak g_\alpha .
\end{aligned}
\]

**Proof.** The real points of \(L\) centralize the exponential line of
\(H_\nu\). Differentiation therefore gives
\(\mathfrak l\subseteq\ker(\operatorname{ad}H_\nu)\). Conversely, if
\([H_\nu,X]=0\), then \(\exp H_\nu\) commutes with \(\exp(tX)\) for every
\(t\in\mathbb R\). Differentiating in \(t\) at zero gives
\(\operatorname{Ad}(\exp H_\nu)X=X\). The equalizer lemma applied to
conjugation by \(\exp H_\nu\) and the identity gives \(X\in\mathfrak l\).
The root-space decomposition of this Lie centralizer gives the first
formula.

For \(X\in\operatorname{Lie}(P(\mathbb R))\), put
\(X_L=ds_1(dp_1(X))\). Since \(p\circ s\) is the identity,
\(dp_1(X-X_L)=0\). Thus \(X-X_L\) lies in the kernel of the differential
of specialization. The equalizer lemma for specialization and the trivial
homomorphism identifies this kernel with the differential image of
\(\operatorname{Lie}(U(\mathbb R))\) in \(\operatorname{Lie}(P(\mathbb R))\).
It follows that \(\mathfrak p\) is the sum of \(\mathfrak l\) and the
previously computed strict positive root spaces. These two summands have
zero intersection by the root-space decomposition.
\(\square\)

**Corollary.** Retain the hypotheses of the preceding proposition. Fix a
base \(\Pi\) of the root system and suppose that
\(\operatorname{Im}\nu(\beta^\vee)\geq0\) for every \(\beta\in\Pi\).
Let \(\Pi_0=\{\beta\in\Pi:\operatorname{Im}\nu(\beta^\vee)=0\}\).
The root spaces of \(\mathfrak l\) are those whose coroots lie in
\(\operatorname{span}_{\mathbb R}\{\beta^\vee:\beta\in\Pi_0\}\).
The root spaces of \(\mathfrak p\) are those of the positive roots
together with those of \(\mathfrak l\).

**Proof.** Dominance gives \(\beta(H_\nu)\geq0\) for every simple root
\(\beta\). Every positive root is a sum of simple roots with nonnegative
integer coefficients, so it has nonnegative value on \(H_\nu\). A negative
root has nonnegative value only when its value is zero. For any root,
the imaginary part of \(\nu\) vanishes on its coroot if and only if the
coroot belongs to the span of the vanishing simple coroots. Indeed,
a coroot or its negative is a nonnegative integral sum of simple
coroots, and a sum of nonnegative values can vanish only when every
contributing term vanishes. Apply these observations to the two
differential images in the proposition.
\(\square\)

**Proposition.** Let \(G\) be a smooth affine real algebraic group, and
let \(P\) and \(Q\) be smooth affine subgroups of \(G\).
Suppose \(P\) is geometrically connected and \(Q\) is closed. If the differential image of
\(P(\mathbb R)\) in \(\operatorname{Lie}(G(\mathbb R))\) is contained in
the corresponding image of \(Q(\mathbb R)\), then \(P\subseteq Q\) as
algebraic subgroups. If both subgroups are closed and geometrically connected,
equality of the differential images implies \(P=Q\).

**Proof.** The exponential of \(P(\mathbb R)\) maps a neighbourhood
of zero onto an open identity neighbourhood. By naturality of the
exponential and the inclusion of differential images, each point of
this neighbourhood has image in \(Q(\mathbb R)\). Let \(f\) be a global
regular function on \(G\) vanishing on \(Q\). Its pullback to \(P\)
vanishes on that identity neighbourhood. The coordinate algebra of a
smooth geometrically connected affine real algebraic group is integral.
A regular function on such a group that vanishes on a nonempty open
subset of its real points vanishes identically. The pullback of \(f\)
to \(P\) is therefore zero. The closed immersion \(Q\hookrightarrow G\)
gives a factorization of \(P\hookrightarrow G\) through \(Q\). The
factorization respects multiplication and the identity by cancellation
of the monomorphism \(Q\hookrightarrow G\). If both groups satisfy the
geometric connectedness hypothesis, the argument applies in both
directions.
\(\square\)

**Proposition.** Let \(G\) be a smooth affine real algebraic group, and
let \(s\in G(\mathbb R)\) have image \(\operatorname{diag}(w_1,\ldots,w_n)\)
under a closed immersion \(G\hookrightarrow\operatorname{GL}_n\), where
\(w_i\in\mathbb R^\times\) for every \(i\). The algebraic centralizer
\(Z_G(s)\) is smooth over \(\mathbb R\).

**Proof.** Put \(A=\mathcal O(G)\), and let \(\sigma\) be the
endomorphism of \(A\) induced by conjugation by \(s\). For each pair
\((i,j)\), let \(a_{ij}\in A\) be the corresponding matrix entry.
Then \(\sigma(a_{ij})=(w_i/w_j)a_{ij}\). Over any commutative real
algebra, a point lies in the centralizer if and only if its coordinate
homomorphism vanishes on every \(a_{ij}\) for which \(w_i\ne w_j\).

Let \(B\) be a commutative real algebra, let \(I\subseteq B\) satisfy
\(I^2=0\), and let \(x_0\in Z_G(s)(B/I)\). By smoothness of \(G\),
the coordinate homomorphism of \(x_0\) on \(A\) has a lift
\(\phi\colon A\to B\). The homomorphisms \(\phi\circ\sigma\) and
\(\phi\) agree modulo \(I\). Write \(d=\phi\circ\sigma-\phi\).
Since \(d(A)\subseteq I\), one has \(d(x)d(y)=0\) for all
\(x,y\in A\) and
\[
d(xy)=\phi(x)d(y)+d(x)\phi(y).
\]
Hence \(\phi+cd\) is an algebra homomorphism lifting the same point
for every \(c\in\mathbb R\). If \(w_i\ne w_j\), choose
\(c=(1-w_i/w_j)^{-1}\). The resulting lift vanishes on \(a_{ij}\)
and preserves vanishing on every matrix entry that was already zero,
since each matrix entry is an eigenvector of \(\sigma\).
After finitely many such corrections, the lift vanishes on all the
required entries and thus belongs to \(Z_G(s)(B)\). Its reduction
equals \(x_0\) because the centralizer is a closed subgroup of \(G\).
This proves formal smoothness. The centralizer is of finite presentation
over \(\mathbb R\) because it is closed in the affine group \(G\) of
finite type. It is therefore smooth.
\(\square\)

**Corollary.** In the specialization splitting for an imaginary
parameter from the original split Cartan, the algebraic centralizer
\(L=Z_G(\exp H_\nu)\) and the filtration group \(P\) are smooth.

**Proof.** The split torus admits a diagonal realization in a faithful
representation of \(G\). The exponential \(\exp H_\nu\) is in the
image of its real points, so the proposition applies. The specialization
kernel \(U\) is smooth by the preceding result on the radical.
Since \(P\simeq U\times_{\mathbb R} L\) as a scheme over \(\mathbb R\),
smoothness follows from stability under products.
\(\square\)

**Corollary.** For the specialization splitting, suppose the kernel
\(U\) and the Levi \(L\) are smooth and geometrically connected. Then
the filtration subgroup \(P\) is smooth and geometrically connected.

**Proof.** The first projection from \(U\times_{\mathbb R} L\) is the
base change of the structure morphism of \(L\), so it is smooth and
geometrically connected. Composing it with the structure morphism of
\(U\) preserves smoothness and geometric connectedness. For geometric
connectedness, both morphisms are universally open by smoothness.
Transport these properties through the specialization product
isomorphism.
\(\square\)

**Proposition.** Let \(P_+\) and \(P_-\) be the two closed
filtration subgroups for opposite weights \((m_i)\) and \((-m_i)\)
in a closed matrix realization of \(G\). Let \(U_-\) be the kernel
of specialization on \(P_-\). The multiplication morphism
\[
U_-\times_{\mathbb R}P_+\longrightarrow G
\]
is universally injective.

**Proof.** Let \(B\) be a commutative real algebra. For a point of
\(U_-(B)\), the \((i,j)\)-entry of its matrix agrees with the
identity matrix if \(m_j\leq m_i\). For a point of \(P_+(B)\),
that entry is zero if \(m_i<m_j\). The two conditions cover all
entries and force any point of the intersection to have identity
matrix. The closed immersion into the matrix group therefore gives
\(U_-(B)\cap P_+(B)=\{1\}\).

If \(u_1p_1=u_2p_2\), then \(u_2^{-1}u_1=p_2p_1^{-1}\) lies in
this intersection. Thus \(u_1=u_2\) and \(p_1=p_2\). In particular,
multiplication is injective on points over every field extension of
\(\mathbb R\). The field-valued point criterion for universal
injectivity gives the assertion.
\(\square\)

**Proposition.** Let \(k\) be an algebraically closed field, let
\(G\) be an irreducible algebraic group over \(k\), and let
\(U,P\subseteq G\) be algebraic subgroups. Suppose that multiplication
\(f\colon U\times_k P\to G\) is dominant and is injective on the
underlying scheme points. Then \(U\times_k P\) is irreducible.

**Proof.** Write \(D=U\times_k P\). The closures of the images
of the finitely many irreducible components of \(D\) cover \(G\),
since \(f\) is dominant. By irreducibility of \(G\), one of these
components, say \(C\), has dense image. If \(\xi\) is the generic
point of \(C\), then \(f(\xi)\) is the generic point of \(G\).

Fix a closed point \(x\) of \(C\), and let \(y\) be an arbitrary
closed point of \(D\). Both are \(k\)-rational. There exist
\(u_0\in U(k)\) and \(p_0\in P(k)\) such that
\(a(u,p)=(u_0u,pp_0)\) carries \(x\) to \(y\).
The automorphism \(b(g)=u_0gp_0\) of \(G\) satisfies
\(f\circ a=b\circ f\). Since \(b\) fixes the generic point of
\(G\), injectivity of \(f\) implies \(a(\xi)=\xi\).
Consequently \(a\) preserves \(C=\overline{\{\xi\}}\), and
\(y=a(x)\) belongs to \(C\). The closed points are dense in \(D\),
so \(C=D\).
\(\square\)

**Proposition (opposite multiplication for a split Cartan element).**
Let \(G\) be a smooth geometrically connected affine real algebraic
group. Let \(j:A\hookrightarrow G\) be a closed split torus whose
inclusion differential has image a Cartan subalgebra
\(\mathfrak a\subseteq\mathfrak g=\operatorname{Lie}(G(\mathbb R))\),
and suppose that \(\operatorname{ad}h\) is triangularizable over
\(\mathbb R\) for every \(h\in\mathfrak a\). Fix
\(H\in\mathfrak a\), and choose a faithful diagonal realization
and an ordered cocharacter of \(A\) as in the
[[node:unitary_shimura.algebraic_imaginary_centralizer|ordered cocharacter theorem]].
Let \(P_+\) and \(P_-\) be the filtration subgroups for the
integral weights and their negatives, respectively. Let \(U_+\)
and \(U_-\) be their specialization kernels, and put
\(L=Z_G(\exp H)\). Then multiplication
\[
\mu\colon U_-\times_{\mathbb R}P_+\longrightarrow G
\]
is dominant after every field extension of \(\mathbb R\).

**Proof.** The opposite weights are obtained by composing the
cocharacter with inversion on \(\mathbb G_m\); the real
exponential weights change sign under \(H\mapsto-H\). The
specialization kernels are smooth, and their differential images are
\[
\operatorname{im}(dU_-)=\sum_{\alpha(H)<0}\mathfrak g_\alpha,
\qquad
\operatorname{im}(dU_+)=\sum_{\alpha(H)>0}\mathfrak g_\alpha.
\]
The algebraic specialization is split by \(L\). Its differential
therefore gives
\[
\operatorname{im}(dP_+)=
\operatorname{im}(dU_+)+\operatorname{im}(dL)
=\sum_{\alpha(H)>0}\mathfrak g_\alpha+
\ker(\operatorname{ad}H).
\]
Here every differential is that of the original inclusion into
\(G\), and the last equality is the exponential centralizer
differential lemma. The diagonal Cartan action lemma puts every
generalized weight space of value zero on \(H\) in this kernel.
Every weight of negative value occurs in \(\operatorname{im}(dU_-)\),
and every weight of positive value occurs in
\(\operatorname{im}(dU_+)\). The generalized weight decomposition
thus gives
\[
\operatorname{im}(dU_-)+\operatorname{im}(dP_+)=\mathfrak g.
\]

The map on the product of the two real Lie algebras obtained by
exponentiating and multiplying has differential at zero equal to the
sum of the two inclusion differentials. It is surjective, so the
submersion theorem gives an open identity neighbourhood in the real
image of \(\mu\). Since \(G\) is smooth and geometrically connected,
a regular function vanishing on such a neighbourhood is zero.
Consequently the homomorphism of affine coordinate algebras induced by
\(\mu\) is injective. Tensoring with a field extension of \(\mathbb R\)
preserves this injection and hence preserves dominance.
\(\square\)

**Corollary (geometric connectedness).** The algebraic centralizer
\(L=Z_G(\exp H)\) is
geometrically connected under the hypotheses of the preceding
proposition.

**Proof.** Let \(k\) be any algebraically closed extension of
\(\mathbb R\). The group \(G_k\) is irreducible. The preceding
propositions show that \(\mu_k\) is dominant and injective on scheme
points. Hence \((U_-)_k\times_k(P_+)_k\) is irreducible. The
projection to \((P_+)_k\) is surjective, with section obtained from the
identity of \((U_-)_k\). The specialization projection
\((P_+)_k\to L_k\) is also surjective by its section. It follows that
\(L_k\) is irreducible and in particular connected.

For an arbitrary field extension \(B/\mathbb R\), the morphism
\(L_{\overline B}\to L_B\) is surjective. Connectedness therefore
descends from \(L_{\overline B}\) to \(L_B\), proving geometric
connectedness.
\(\square\)

**Corollary (the original regular torus).** Retain the hypotheses on
\(G\), \(A\), and \(\mathfrak a\) in the preceding proposition.
Let \(\Phi\) be the set of nonzero roots of \(\mathfrak a\).
If \(H\in\mathfrak a\) satisfies \(\alpha(H)\ne0\) for every
\(\alpha\in\Phi\), then
\[
Z_G(\exp H)=A
\]
as closed subgroup schemes of the original \(G\). No nondegeneracy
of the Killing form of \(\mathfrak g\) is assumed.

**Proof.** The ordered diagonal realization differentiates to an
injective matrix Lie homomorphism carrying \(H\) to a real diagonal
matrix. The regular Lie centralizer corollary gives
\(\ker(\operatorname{ad}H)=\mathfrak a\). The exponential
centralizer differential lemma therefore identifies the differential
image of \(Z_G(\exp H)\) with \(\mathfrak a\).

The algebraic centralizer is smooth by the split-torus exponential
smoothness theorem and geometrically connected by the preceding
corollary. Algebraic subgroup inclusion from differential inclusion
gives \(Z_G(\exp H)\subseteq A\). The original torus inclusion
factors through \(Z_G(\exp H)\) by the split-torus exponential
comparison. Thus \(A\subseteq Z_G(\exp H)\), proving equality.
\(\square\)

**Corollary.** Retain the split Cartan hypotheses of the preceding
corollary. The centralizer in the real-point group of the
exponentials of all elements of the split Cartan is the group of
real points of the original split torus.

**Proof.** A finite union of proper real root hyperplanes cannot
contain the Cartan. Choose a Cartan element outside their union.
The preceding corollary applied to that element bounds the centralizer
by the real points of the torus. Conversely, each Cartan element comes
from the tangent space of the split torus, and naturality of
exponentiation puts its exponential in that torus. The torus
is abelian, so its real points centralize every such exponential.
$\square$

**Corollary (filtration over the original torus).** Retain the
hypotheses on \(G\), \(A\), and \(\mathfrak a\) in the opposite
multiplication proposition, and suppose that
\(\alpha(H)\ne0\) for every nonzero root \(\alpha\).
There exist an ordered cocharacter of the original \(A\), a
faithful diagonal realization, and its closed filtration subgroup
\(P\subseteq G\), together with algebraic homomorphisms
\(s:A\to P\) and \(p:P\to A\), such that
\[
j_P\circ s=j_A,\qquad p\circ s=\operatorname{id}_A,
\]
and \(s\circ p\) is the original block-diagonal specialization.
Here \(j_A\) and \(j_P\) denote the original inclusions into
\(G\). The group \(P\) is smooth and geometrically connected.
For every commutative real algebra \(R\), the group \(P(R)\)
is solvable.

**Proof.** Choose the ordered diagonal cocharacter from the original
split torus. For every real unit \(u>1\), its centralizer is
\(Z_G(\exp H)=A\), by the regular centralizer corollary.
The algebraic specialization splitting therefore gives precisely
the asserted section and projection onto the original torus.
The specialization kernel is smooth. The isomorphism of schemes
\(U\times_{\mathbb R}A\simeq P\) proves smoothness of \(P\).
Dominance and universal injectivity of opposite multiplication imply
that \(P\) is geometrically irreducible, by the argument in the
geometric connectedness corollary. In particular, \(P\) is
geometrically connected.

On \(R\)-valued points, the kernel consists of matrices equal to
the identity outside entries with strictly positive weight difference.
Commutators successively raise the lower bound on those differences.
Since the finite set of weights is bounded, the derived series of
the kernel terminates. The quotient embeds in the abelian group
\(A(R)\), so \(P(R)\) is solvable. \(\square\)

**Corollary.** Suppose specialization of a cocharacter filtration
subgroup \(P\) factors as \(P\to A\to P\), where \(A\) is a
split torus. For every commutative real algebra \(D\), the group
\(P(D)\) is solvable.

**Proof.** Write \(U\) for the kernel of specialization. In the
faithful matrix representation defining the filtration, every
\(x\in U(D)\) is the identity plus a matrix supported on the pairs
with positive weight difference. For each integer \(r\geq1\), let
\(U_r(D)\) consist of the elements whose difference from the identity
has all its nonzero entries at weight differences at least \(r\).
Multiplication of matrices adds their lower bounds on weight
differences. The identity \(x^{-1}-1=-(x-1)x^{-1}\) and the
nonnegative weight bound for \(x^{-1}\) show that \(U_r(D)\) is
closed under inversion. The identity
\((xy-1)=(x-1)y+(y-1)\) gives closure under multiplication.

For \(x,y\in U_r(D)\), one has
\[
xyx^{-1}y^{-1}-1
=\bigl((x-1)(y-1)-(y-1)(x-1)\bigr)x^{-1}y^{-1}.
\]
Thus \([U_r(D),U_r(D)]\subseteq U_{r+1}(D)\), since
\(2r\geq r+1\). There are finitely many weights, so the derived
series of \(U(D)\) terminates. The kernel of \(P(D)\to A(D)\) lies
in \(U(D)\), and \(A(D)\) is abelian. Solvability of \(P(D)\)
follows. \(\square\)

**Definition.** Let \(G\) be a split real algebraic group with
split Cartan torus \(A\). For each root \(\alpha\), choose a nonzero
root vector \(X_\alpha\) and an algebraic curve
\(u_\alpha\colon\mathbb A^1_{\mathbb R}\to G\) with real values
\(u_\alpha(t)=\exp(tX_\alpha)\). For a set of roots \(R\), the
closed subgroup generated by \(A\) and the curves indexed by \(R\)
is the least closed subgroup scheme of \(G\) through which the
inclusion of \(A\) and all \(u_\alpha\) for \(\alpha\in R\) factor.

**Proposition.** Suppose \(K\subseteq G\) is a smooth geometrically
connected closed subgroup through which \(A\) factors. If the
differential of the inclusion of \(K\) has image
\[
\mathfrak a\oplus\bigoplus_{\alpha\in R}\mathfrak g_\alpha,
\]
then \(K\) is the closed subgroup generated by \(A\) and the curves
indexed by \(R\).

**Proof.** For \(\alpha\in R\), choose a tangent vector of \(K\)
mapping to \(X_\alpha\). Naturality of the exponential shows that
every real value of \(u_\alpha\) belongs to \(K(\mathbb R)\).
Each regular equation of \(K\) pulls back along \(u_\alpha\) to a
polynomial vanishing on \(\mathbb R\). Hence \(u_\alpha\) factors
through \(K\) as an algebraic morphism.

Let \(Q\subseteq G\) be any closed subgroup through which \(A\) and
the selected root curves factor. Lift the Cartan and the selected root
spaces to the Lie algebra of \(K(\mathbb R)\) by the inclusion
differential. This differential is injective, so the lifts span the
Lie algebra of \(K(\mathbb R)\). Each lift of a Cartan vector has
exponential line mapping into \(Q(\mathbb R)\), by naturality for the
torus inclusion. Each lift of a selected root vector has the same
property because its root space is one-dimensional and the prescribed
curve factors through \(Q\). Choose a finite spanning family of lifts.
The product of their exponential lines contains an open identity
neighbourhood in \(K(\mathbb R)\) by the submersion theorem. Each
regular equation of \(Q\) therefore vanishes on a nonempty open set of
\(K(\mathbb R)\) and hence on \(K\). The inclusion of \(K\) factors
through \(Q\), proving leastness.
\(\square\)

**Corollary.** Suppose the imaginary part of \(\nu\) is dominant.
Let \(I\) consist of the simple roots \(\beta\) for which
\(\operatorname{Im}\nu(\beta^\vee)=0\), and put
\[
R_I=\{\alpha:\alpha^\vee\in
\operatorname{span}_{\mathbb R}\{\beta^\vee:\beta\in I\}\}.
\]
The algebraic centralizer \(Z_G(\exp H_\nu)\) is generated by the
original split torus and the root groups indexed by \(R_I\). The
cocharacter filtration subgroup for the matched diagonal weights is
generated by the same torus and the root groups indexed by
\(\Phi^+\cup R_I\). These are the standard Levi and parabolic
descriptions by generators. Both identifications hold for every
choice of nonzero root vectors and their algebraic exponential curves.

**Proof.** The centralizer and the filtration subgroup are smooth and
geometrically connected. Their differential images are the Cartan
together with the root spaces of zero and nonnegative imaginary
coroot value, respectively. Dominance identifies the two root sets
with \(R_I\) and \(\Phi^+\cup R_I\). Apply the proposition to each
subgroup.
\(\square\)

**Corollary.** Let \(S\) be a set of distinct roots of a split
semisimple Lie algebra over \(\mathbb R\), and let
\(T\) be an endomorphism of \(V=\bigoplus_{\alpha\in S}\mathfrak g_\alpha\).
Suppose that for each \(\alpha\in S\), the restriction of \(T\) to
\(\mathfrak g_\alpha\) is multiplication by \(c_\alpha\in\mathbb R\).
Then
\[
\det(T)=\prod_{\alpha\in S}c_\alpha.
\]

**Proof.** The root spaces are independent, and each is one-dimensional.
Choose a nonzero vector in each root space. These vectors form a basis
of \(V\), and the matrix of \(T\) in that basis is diagonal with entries
\(c_\alpha\). The determinant formula follows.
\(\square\)

**Corollary.** Retain the hypotheses and notation of the preceding
proposition. For \(Y\in\mathfrak a\), the adjoint action of
\(\exp Y\) preserves the image of \(\operatorname{Lie}(U(\mathbb R))\).
Its determinant on that image is
\[
\det\!\left(\left.\operatorname{Ad}(\exp Y)\right|_{
  \bigoplus_{\alpha\in\Phi_\nu^+}\mathfrak g_\alpha}\right)
  = \exp\!\left(\sum_{\alpha\in\Phi_\nu^+}\alpha(Y)\right).
\]
In particular, its absolute determinant has the same value.

**Proof.** If \(X\in\mathfrak g_\alpha\), then
\([Y,X]=\alpha(Y)X\). Under the faithful matrix differential \(D\),
this gives
\[
D(Y)D(X)=D(X)\bigl(D(Y)+\alpha(Y)1\bigr).
\]
Exponentiating the intertwining identity and using commutation of
\(D(Y)\) with \(\alpha(Y)1\) gives
\[
e^{D(Y)}D(X)e^{-D(Y)}=e^{\alpha(Y)}D(X).
\]
The matrix realization takes \(\exp Y\) to \(e^{D(Y)}\) and
intertwines the adjoint actions. Since \(D\) is
injective, \(\operatorname{Ad}(\exp Y)\) acts on
\(\mathfrak g_\alpha\) by \(e^{\alpha(Y)}\). Applying the determinant
formula for the direct sum of root spaces gives the result.
\(\square\)

**Proposition.** Let \(U\) be a smooth unipotent real algebraic
group. The Lie exponential gives a diffeomorphism
\[
\exp\colon\operatorname{Lie}(U(\mathbb R))\longrightarrow U(\mathbb R).
\]
In particular, \(U(\mathbb R)\) is simply connected.

**Proof.** Choose a closed immersion \(U\hookrightarrow\mathrm{GL}_n\)
and denote its differential by \(D\). For \(u\in U(\mathbb R)\), the
matrix of \(u\) differs from the identity by a nilpotent matrix \(N\)
with \(N^n=0\). The polynomial curve interpolating the nonnegative
integral powers of \(u\) has, at the dual-number parameter, infinitesimal
matrix
\[
\log(1+N)=\sum_{j=1}^{n}\frac{(-1)^{j-1}}{j}N^j.
\]
The real tangent comparison gives a unique Lie vector \(X\) with
this infinitesimal matrix. Evaluating the power curve at one gives
\(u\), and the matrix of that value is \(e^{D(X)}\) by the polynomial
exponential formula. The matrix representation takes \(\exp X\)
to the same matrix, hence \(\exp X=u\).

For injectivity, let \(X\) and \(Y\) be Lie vectors with
\(\exp X=\exp Y\). Their infinitesimal matrices are nilpotent.
Each corresponding dual-number point is therefore the infinitesimal
value of a polynomial power curve. Evaluating at one identifies the
points interpolated by these curves with \(\exp X\) and \(\exp Y\).
The curves agree at all nonnegative integers and hence coincide.
Their values at the dual-number parameter coincide, so \(X=Y\).
The inverse exponential is smooth because its composite with \(D\)
is the displayed polynomial logarithm, and the injective linear map
\(D\) admits a linear left inverse. The Lie algebra is a real vector
space, and hence the diffeomorphism makes \(U(\mathbb R)\) simply connected.
\(\square\)

**Proposition.** Let \(U\) be a smooth unipotent real algebraic
group, and let \(a\) be a smooth automorphism of \(U(\mathbb R)\)
with smooth inverse. For every regular left Haar measure \(\mu\)
and every measurable set \(S\subseteq U(\mathbb R)\),
\[
\mu(a(S))=|\det(da_1)|\,\mu(S).
\]

**Proof.** Put \(E=\operatorname{Lie}(U(\mathbb R))\), and write
\(L_x\) for left translation by \(\exp x\) in exponential coordinates.
Let \(J(x)=D_0L_x\). Each \(L_x\) is a diffeomorphism, so
\(\det J(x)\ne 0\). Transport the measure with density
\(w(x)=|\det J(x)|^{-1}\) with respect to an additive Haar
measure on \(E\) to \(U(\mathbb R)\). The density is positive and
continuous. The resulting measure is finite on compact sets and positive
on nonempty open sets. The chain rule for left translations gives
\[
J(L_x y)=(D_yL_x)J(y).
\]
Thus \(w(L_x y)|\det D_yL_x|=w(y)\), and the change-of-variables
formula proves left invariance. The constructed measure is therefore
a left Haar measure.

In exponential coordinates \(a\) acts by the linear map \(T=da_1\).
The identity \(T\circ L_x=L_{Tx}\circ T\) yields
\(T J(x)=J(Tx)T\), hence \(w(Tx)=w(x)\). The change-of-variables formula
now gives the displayed scale factor for the constructed measure.
Apply the defining preimage formula for the Haar character to the
image of a compact identity neighbourhood. The measure of the
neighbourhood is finite and nonzero, so cancellation identifies the
Haar character with \(|\det(da_1)|\). The defining formula then gives
the same scale factor for every regular left Haar measure.
\(\square\)

**Proposition.** Let \(N\) be a smooth affine closed normal subgroup of
a real group scheme \(K\). Let \(f\colon K\to G\) be a homomorphism into
a smooth affine real algebraic group, let \(p\in K(\mathbb R)\), and write
\(q=f|_N\). Conjugation by \(p\) induces a smooth automorphism \(c_p\) of
\(N(\mathbb R)\) with smooth inverse. Its differential satisfies
\[
dq_1\circ d(c_p)_1=\operatorname{Ad}(f(p))\circ dq_1.
\]

**Proof.** Normality gives restrictions of conjugation by \(p\) and
by \(p^{-1}\) to algebraic endomorphisms of \(N\). Their composites are
the identity, since the inclusion of \(N\) into \(K\) is a monomorphism.
Their maps on real points are therefore smooth inverse automorphisms.
The equality \(q(c_p(x))=f(p)q(x)f(p)^{-1}\) holds for every
\(x\in N(\mathbb R)\). Differentiate at the identity and apply the
chain rule.
\(\square\)

**Corollary.** Retain the hypotheses and notation of the preceding
proposition. Suppose that \(N\) is unipotent, that \(q\) is a closed
immersion, and that \(\operatorname{Lie}(G(\mathbb R))\) is semisimple with
split Cartan subalgebra \(\mathfrak a\). Let \(S\) be a set of roots for
\(\mathfrak a\), and suppose that the image of \(dq_1\) is the sum of the
root spaces for \(S\). If \(Y\in\mathfrak a\) and \(f(p)=\exp Y\), then
conjugation by \(p\) scales every regular left Haar measure \(\mu\) on
\(N(\mathbb R)\) by
\[
\mu(c_p(E))=\exp\!\left(\sum_{\alpha\in S}\alpha(Y)\right)\mu(E)
\]
for every measurable subset \(E\) of \(N(\mathbb R)\).

**Proof.** The differential \(dq_1\) is injective because \(q\) is a closed
immersion between smooth groups. The preceding proposition identifies
\(d(c_p)_1\), through \(dq_1\), with the restriction of
\(\operatorname{Ad}(\exp Y)\) to the sum of the root spaces for \(S\).
The determinant on that sum is \(\exp(\sum_{\alpha\in S}\alpha(Y))\).
This scalar is positive, so the absolute-determinant formula for Haar
measure gives the assertion.
\(\square\)

**Corollary.** Retain the hypotheses on \(G\) and \(\mathfrak a\) of
the preceding corollary. Let \(\nu\colon\mathfrak a\to\mathbb C\) be a
real-linear functional, and let \(P\) be the weight-filtration subgroup with
specialization kernel \(U\) and Levi subgroup \(L=Z_G(\exp H_\nu)\),
where \(H_\nu\) is the Killing-form dual of the imaginary part of
\(\nu\). Suppose that the Lie algebra of \(U(\mathbb R)\) maps onto the
sum of the root spaces for which \(\operatorname{Im}\nu(\alpha^\vee)>0\).
For every \(Y\in\mathfrak a\), there is a point of \(L(\mathbb R)\) with
image \(\exp Y\) in \(G(\mathbb R)\). Its conjugation action on
\(U(\mathbb R)\) has Haar factor
\[
\exp\!\left(\sum_{\operatorname{Im}\nu(\alpha^\vee)>0}\alpha(Y)\right).
\]

**Proof.** The elements \(Y\) and \(H_\nu\) belong to the abelian Cartan
subalgebra. Thus \(\exp Y\) commutes with \(\exp(tH_\nu)\) for every
\(t\in\mathbb R\). By the real-point description of \(L\), it has a
preimage in \(L(\mathbb R)\), and the Levi inclusion gives its image in
\(P(\mathbb R)\). Apply the preceding corollary with \(N=U\) and the
specified set of positive roots.
\(\square\)

**Proposition.** Let \(U,L,P\) be locally compact Hausdorff topological
groups, with \(U\) and \(L\) second countable. Let
\(i\colon U\to P\) and \(s\colon L\to P\) be homomorphisms such that
\((u,\ell)\mapsto i(u)s(\ell)\) is a homeomorphism from \(U\times L\)
onto \(P\), and suppose that \(i(U)\) is normal in \(P\). For
\(\ell\in L\), let \(a_\ell\) denote the automorphism of \(U\) induced by
conjugation by \(s(\ell)\), and define \(\delta(\ell)>0\) by
\(\mu_U(a_\ell(E))=\delta(\ell)\mu_U(E)\) for every Borel subset \(E\) of
\(U\), where \(\mu_U\) is a left Haar measure. For any locally compact
group \(H\), let \(\Delta_H(h)\) denote the factor by which the
pushforward under right translation by \(h\) scales left Haar measure.
Then
\[
\Delta_P(s(\ell))=\delta(\ell)\Delta_L(\ell)
\qquad(\ell\in L).
\]

**Proof.** The multiplication coordinates give joint continuity of
\((\ell,u)\mapsto a_\ell(u)\), and \(a_\ell^{-1}=a_{\ell^{-1}}\). The
function \(\delta\) is multiplicative by composition of automorphisms.
For a nonnegative continuous function \(f\) of compact support on \(U\)
with positive Haar integral, one has
\[
\delta(\ell)=
\frac{\int_U f(a_\ell^{-1}(u))\,d\mu_U(u)}
     {\int_U f(u)\,d\mu_U(u)}.
\]
On any compact neighbourhood of a point of \(L\), the supports in the
numerator lie in the compact image of that neighbourhood times the
support of \(f\) under evaluation of \(a_\ell\). Continuity of the
parametric integral gives continuity of \(\delta\).

Let \(\mu_L\) be a left Haar measure on \(L\). In the multiplication
coordinates put \(d\eta(u,\ell)=\delta(\ell)^{-1}\,d\mu_U(u)\,d\mu_L(\ell)\).
The density is positive and continuous, so \(\eta\) is positive on
nonempty open sets and finite on compact sets. Left translation by
\(i(u_0)\) preserves the measure in the \(U\) coordinate. Left translation
by \(s(\ell_0)\) acts by \(a_{\ell_0}\) in the \(U\) coordinate and by
left translation by \(\ell_0\) in the \(L\) coordinate. The pushforward
factors are \(\delta(\ell_0)^{-1}\) in the first coordinate and
\(\delta(\ell_0)\) in the second. Hence \(\eta\) is a left Haar measure.
Right translation by \(s(\ell_0)\) fixes the \(U\) coordinate and sends
\(\ell\) to \(\ell\ell_0\). Its pushforward on \(\mu_L\) contributes
\(\Delta_L(\ell_0)\), and the transformed density contributes
\(\delta(\ell_0)\). The displayed formula follows.
\(\square\)

**Corollary.** For the specialization splitting above, multiplication
is a homeomorphism \(U(\mathbb R)\times L(\mathbb R)\to P(\mathbb R)\)
in the regular-function topologies.

**Proof.** The scheme product isomorphism gives the stated bijection on
real points. Multiplication and the subgroup morphisms are continuous.
Each component of the inverse is obtained by evaluating a scheme
morphism on real points. Such evaluation is continuous because pulling
back a global regular function commutes with its evaluation.
\(\square\)

**Corollary.** Retain the hypotheses on the imaginary-parameter
specialization and the radical's Lie algebra in the Cartan conjugation
formula. Suppose that the real points of the radical and Levi are
second countable and locally compact, and that the real points of \(P\)
are locally compact. Let \(\ell_Y\in L(\mathbb R)\) be the Levi point
over \(\exp Y\), and write \(s\) for the Levi inclusion. Then
\[
\Delta_{P(\mathbb R)}(s(\ell_Y))=
\exp\!\left(\sum_{\operatorname{Im}\nu(\alpha^\vee)>0}\alpha(Y)\right)
\Delta_{L(\mathbb R)}(\ell_Y).
\]

**Proof.** Normality gives conjugation automorphisms of the radical for
every point of the Levi. Use the specialization homeomorphism in the
split-extension formula. The Cartan conjugation formula supplies the
Haar factor for \(\ell_Y\).
\(\square\)

**Proposition.** Retain the hypotheses and notation of the preceding
corollary. For every \(Y\in\mathfrak a\), the point
\(\ell_Y\in L(\mathbb R)\) above \(\exp Y\) satisfies
\(\Delta_{L(\mathbb R)}(\ell_Y)=1\).

**Proof.** If \(Y\) belongs to the central Cartan subspace of the
imaginary-parameter Lie centralizer, then \(Y\) commutes with the
differential image of \(\operatorname{Lie}(L(\mathbb R))\). The
inclusion intertwines the exponentials. Hence \(\ell_Y\) commutes with
the exponentials of Levi Lie algebra vectors. The Levi exponential
maps an open neighbourhood of zero homeomorphically onto an open
identity neighbourhood. Inner conjugation by \(\ell_Y\) fixes a compact
identity neighbourhood contained in this open set. The Haar measure of
the compact neighbourhood is positive and finite, so its conjugation
Haar factor is one. This factor is the modular character of
\(\ell_Y\), since the inverse of inner conjugation is left translation
by \(\ell_Y^{-1}\) followed by right translation by \(\ell_Y\).

Now let \(\alpha\) be a root with
\(\operatorname{Im}\nu(\alpha^\vee)=0\). The positive and negative
\(\alpha\)-root vectors of a rank-one triple commute with \(H_\nu\).
The quarter rotation of the integrated rank-one homomorphism therefore
centralizes \(\exp(\mathbb R H_\nu)\) and lies in \(L(\mathbb R)\).
Its adjoint action sends \(\alpha^\vee\) to \(-\alpha^\vee\).
Consequently it conjugates the point above \(\exp(t\alpha^\vee)\)
to its inverse for every \(t\in\mathbb R\). The modular character is
a positive conjugation-invariant multiplicative character, so its
value at each such point is one.

Exponentiation is additive into the group on the abelian Cartan, and
its lift to the Levi is unique because the Levi inclusion is injective.
The modular character is thus one on the exponentials of the span of
the selected coroots. This span and the central Cartan subspace are
complementary, which proves the assertion for every \(Y\).
\(\square\)

**Corollary.** With the same notation, put
\[
\rho_U=\frac12\sum_{\operatorname{Im}\nu(\alpha^\vee)>0}\alpha.
\]
For every \(Y\in\mathfrak a\), the modular character of \(P(\mathbb R)\)
at \(s(\ell_Y)\) is \(\exp(2\rho_U(Y))\). Its positive square root,
which gives the normalization on these Cartan exponentials, is
\(\exp(\rho_U(Y))\).

**Proof.** Substitute the Levi modular value in the split-extension
formula. The square-root identity follows from the positivity of the
real exponential.
\(\square\)

**Corollary.** Let \(G\) be a smooth affine real algebraic group, let
\(A\hookrightarrow G\) be a closed split torus, and let \(H\) belong to
the image of its differential. There exist a faithful algebraic
representation of \(G\) and a cocharacter of \(A\) whose
weight-filtration stabilizer has \(Z_G(\exp H)\) as the equalizer of
specialization at zero and the identity. This equalizer admits the
retraction of the preceding propositions. Multiplication induces an
isomorphism of schemes \(U\times_{\mathbb R} Z_G(\exp H)\simeq P\), where
\(P\) is the filtration stabilizer and \(U\) is the kernel of its
specialization.

**Proof.** Choose the diagonal realization and integral cocharacter
given in [[node:unitary_shimura.algebraic_imaginary_centralizer]]. For
every \(u>1\), the centralizer of the image of \(c(u)\) in \(G\) equals
\(Z_G(\exp H)\) as a closed subgroup scheme. The splitting and
multiplication propositions apply to this representation and cocharacter.
\(\square\)

**Proposition.** Let \(G\) be a smooth affine real algebraic group and
let \(A\hookrightarrow G\) be a closed split torus whose differential
identifies \(\operatorname{Lie}(A(\mathbb R))\) with a split Cartan
subalgebra \(\mathfrak a\) of the semisimple real Lie algebra of \(G\).
Let \(\nu\colon\mathfrak a\to\mathbb C\) be real-linear, and let
\(H_\nu\in\mathfrak a\) be the dual of \(\operatorname{Im}\nu\) under the
restriction of the Killing form. There exist a cocharacter of \(A\)
and a faithful diagonal realization as in the preceding corollary
whose closed filtration stabilizer \(P\) contains \(A\) and
\(Z_G(\exp H_\nu)\). For every root \(\alpha\) of \(\mathfrak a\) and
every nonzero root vector \(X_\alpha\), let
\(u_\alpha\colon\mathbb A^1_{\mathbb R}\to G\) be the algebraic morphism
whose real values are \(\exp(tX_\alpha)\). Let \(U\) be the kernel of
specialization on \(P\). Then \(u_\alpha\) factors through \(P\) if and
only if
\[
\operatorname{Im}\nu(\alpha^\vee)\geq 0.
\]
The morphism \(u_\alpha\) factors through \(U\hookrightarrow P\hookrightarrow G\)
if and only if \(\operatorname{Im}\nu(\alpha^\vee)>0\).

**Proof.** Use the diagonal realization in
[[node:unitary_shimura.algebraic_imaginary_centralizer]]. Let \(w_i\) be
the real diagonal weights of the exponential line of \(H_\nu\), and
let \(m_i\) be the integral weights of the cocharacter. These weights
satisfy \(m_i<m_j\) if and only if \(w_i<w_j\). The preceding
corollary gives the inclusion of \(Z_G(\exp H_\nu)\) in \(P\), and
the original split torus factors through this centralizer.

Let \(D\) be the differential of the faithful matrix representation.
Differentiation along the exponential line gives
\(D(H_\nu)=\operatorname{diag}(w_i)\). The matrix of the bracket
\([H_\nu,X_\alpha]=\alpha(H_\nu)X_\alpha\) shows that a nonzero entry
of \(D(X_\alpha)\) at \((i,j)\) satisfies
\(w_i-w_j=\alpha(H_\nu)\). Since \(D(X_\alpha)\ne 0\), its entries with
\(m_i<m_j\) all vanish if and only if \(\alpha(H_\nu)\geq 0\).

If these entries vanish, the matrix exponential
\(\exp(tD(X_\alpha))\) preserves the weight filtration for every
real \(t\). The equations for \(P\), pulled back along \(u_\alpha\),
are polynomials that vanish for every real \(t\). Thus \(u_\alpha\)
factors through \(P\). Conversely, factorization implies that the
forbidden entries of \(\exp(tD(X_\alpha))\) vanish identically, and
differentiation at zero gives their vanishing in \(D(X_\alpha)\).
The sign comparison in
[[node:unitary_shimura.imaginary_parameter_centralizer]] identifies the
condition \(\alpha(H_\nu)\geq 0\) with the stated coroot inequality.

For \(U\) the entries with \(m_i\leq m_j\) must agree with the
identity matrix. If \(u_\alpha\) factors through \(U\), these entries
are constant along the matrix exponential, so differentiation at
zero gives their vanishing in \(D(X_\alpha)\). Since the differential
is nonzero, the matrix weight formula then gives
\(\alpha(H_\nu)>0\). Conversely, when \(\alpha(H_\nu)>0\),
\(D(X_\alpha)\) has entries only at strictly greater row weights.
Every positive power of \(D(X_\alpha)\) has the same vanishing
property, since a product of strictly weight-raising matrices is
strictly weight-raising. Such a matrix is nilpotent because there
are finitely many weights. Its exponential therefore differs from
the identity only at strictly greater row weights, so the real
values of \(u_\alpha\) belong to \(U(\mathbb R)\). Since \(U\) is closed
in \(G\), polynomial vanishing gives factorization of \(u_\alpha\)
through \(U\). The sign comparison and the vanishing criterion for
the coroot identify strict positivity on \(H_\nu\) with strict
positivity of \(\operatorname{Im}\nu(\alpha^\vee)\).
\(\square\)
