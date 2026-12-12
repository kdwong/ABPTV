---
id: unitary_shimura.linear_pseudospherical_criteria
title: Linear compact types and finite-index unitarity criteria
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - tori.split_torus_scheme
  - unitary_shimura.algebraic_cartan_lie_comparison
  - unitary_shimura.maximal_compact_rotation_subgroup
  - unitary_shimura.cocharacter_conjugation
  - unitary_shimura.borel_cartan_comparison
  - unitary_shimura.smooth_cover_product_factors
  - unitary_shimura.compact_type_level
  - unitary_shimura.normalized_root_homomorphisms
  - unitary_shimura.normalized_root_rotations
  - unitary_shimura.algebraic_root_homomorphisms
  - unitary_shimura.algebraic_coroot_differential
  - unitary_shimura.affine_rank_one_integration
  - unitary_shimura.cartan_fixed_lie_structure
  - unitary_shimura.normalized_root_rotation_existence
  - unitary_shimura.ambient_cartan_root_normalization
  - unitary_shimura.periodic_compact_spectrum
  - unitary_shimura.compact_rotation_generation
  - unitary_shimura.cartan_fixed_differential
  - unitary_shimura.invariant_hermitian_forms
  - unitary_shimura.joint_action_algebra
  - unitary_shimura.smooth_locally_finite_subrepresentations
  - unitary_shimura.distinguished_constituent_actions
  - unitary_shimura.distinguished_type_subquotient
  - unitary_shimura.distinguished_induced_constituent
  - unitary_shimura.smooth_compact_realization
  - unitary_shimura.normalized_principal_series
  - unitary_shimura.differentiated_induction
  - unitary_shimura.compact_adjoint_conjugacy
  - unitary_shimura.compact_cover_connectedness
  - unitary_shimura.root_endpoint_and_weyl_comparisons
  - unitary_shimura.self_centralizing_compact_root_span
  - unitary_shimura.compact_rotation_product_periods
  - unitary_shimura.simply_connected_subgroup_lift
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPseudosphericalTypes
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearCartanEndpointGeneration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearCartanEndpoints
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearPseudosphericalTypes
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexSemisimplicity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentPrincipalSeriesRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSubquotientEquivalence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusCartanFactors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusLogarithm
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanFactors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusFactorRetraction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanProductFactors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusProductFactors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelInducingFactors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelProductFactors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentSphericalMultiplicity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarPrincipalSeriesComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelSphericalConstituent
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterExtension
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarPrincipalSeriesRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionEquivalence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarDistinguishedRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelDistinguishedRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearPrincipalSeriesRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalComponentPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalPrincipalSeriesRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSubquotientReparametrization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalDistinguishedRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalComplementarySeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricBorelPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeriesPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCoinducedPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoinducedPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinducedPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedCoinducedPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringFiniteCartanProjection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.InducingKernelTopology
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingProjection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusKernelTopology
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiltrationKernelTopology
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanKernelTopology
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelKernelTopology
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalTypeModuleEquivalence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalTypeSemilinearEquivalence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalJointSurjectiveComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSurjectiveRealUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPrincipalSeriesGlobalFactors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelKernelProductFactors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedGraphCoverings
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPositiveCartanCoordinates
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanCoveringPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanCoveringSphericalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanCoveringComplementarySeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelSphericalPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCartanKernelTopology
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanOpenSubgroup
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralTraceSeparation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteScalarDeterminantSubgroup
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixDeterminantDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexOneParameterCharacter
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixDeterminantCharacter
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealTraceCharacterComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointStableRepresentationDecomposition
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCentralInfinitesimalScalars
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalInfinitesimalTrace
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealCentralTraceFactorization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCommonKernel
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitsAlgebraDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFiniteMatrixRepresentation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCentralSubrepresentationScalar
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSpanningOriginalSummands
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSummandFaithfulness
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanComplexRepresentation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIrreducibleMatrixFamily
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralOriginalRepresentations
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFinitePullbackDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FullCentreLieEquivalence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalHermitianPullback
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteConnectedGraphCoverings
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdentityComponentHermitian
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanFiniteCommonCover
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteComponentVectorCharacters
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalInducingNormalization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCompactConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanProductPositiveSpectrum
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveLieAutomorphismLogarithm
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanInvolutionConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalReductiveCartanConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalNormalizationComplementarySeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolutionTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleCartanLieEquivalence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleSplitCartan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCompactRetraction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoveringSubgroupComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverOriginalCompactSubgroup
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactReflectionPositiveTranslate
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringProperness
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverContractionComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixContractionCompactness
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMatrixContractionCriterion
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelContractionCriterion
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCorootTracePositivity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealLieSubalgebraNormalizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactPositiveTranslate
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedPositiveChamber
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSpaceTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSigns
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedPositiveSystems
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedBorelContraction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.IdentityComponentContraction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProperCommonContraction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteInducingComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothVectorCharacterUniqueness
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRegularDirection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatiblePositiveCartan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanLogarithmSection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRootCoordinates
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAmbientCoveringMaps
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonBorelOriginalLogarithms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteOriginalBorelPreimageComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelLogarithmDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiniteComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCartanNormalization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitTorusPositiveCartan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSphericalData
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleFiniteCommonCover
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarSphericalComplementarySeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonBorelBaseCartanLogarithms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.EqualSubgroupSphericalNormalization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonBorelOriginalProjections
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCommonBorelLogarithms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFixedCartanConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFixedReductiveCartanConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrescribedCartanCorrection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrescribedFiniteCommonCover
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelRootSigns
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleCyclicCoefficientUniqueness
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalJointActionFreeAlgebra
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSubquotientCoefficientComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCoefficientUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFiniteOrbitAveraging
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactInvariantFunctional
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalQuotientFunctional
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFunctionalNaturality
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalAmbientCoefficients
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientSphericalCoefficientUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesHaarCoefficients
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OddIntegralPolynomialIdentity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEvenSineKernels
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineActionPolynomialCoefficients
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCoefficientIntertwiner
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PolynomialSphericalReflection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactParameterDerivative
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCompactPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingManifoldDerivative
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactPrincipalSeriesAffine
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactConvolutionFiniteVectors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSineKernelReflection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRankOneIntegral
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRootConjugation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricCompactRootIntegrals
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdentityIntertwinerCriterion
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIntertwinerDifferentiation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelIntertwinerCriterion
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootRotationDifferentiation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelUpperRootLogarithm
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneKernelDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootBaseRegularDirection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleRootHalfSum
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootNilradical
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanRootKernelRotation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAdjointInvariantSubspace
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootRotationSubspace
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalOtherPositiveKernelDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesCompactKernel
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootParameterCoordinates
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAffineFamilyReflection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSimpleReflectionChambers
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleReflectionPermutations
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleQuarterRotationWord
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleReflectionWordInvariance
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedCartanParameterFactorization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FullSphericalCoveringComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.IdentityComponentSphericalCovering
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.IdentityComponentSphericalCoveringData
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricCompatibleCommonCover
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSphericalRootData
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FullSphericalCoveringCoordinates
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverFullSphericalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRootInducingDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootIntegralIntertwiner
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesSimpleReflection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSimpleReflection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricArbitraryCartanComplementarySeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricTorusMapComplementarySeries
  declarations:
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_half_iff_trivial_on_identityComponent
    - Langlands.RealCoveringGroups.exists_compactIdentity_lieAdjoint_mem_of_splitCartan
    - Langlands.RealCoveringGroups.exists_compactIdentity_mul_lieAdjoint_preserves_cartan
    - Langlands.RealCoveringGroups.exists_compactCartan_mem_connectedComponent_of_normalizer_generators
    - Langlands.RealCoveringGroups.exists_original_compactCartan_mem_connectedComponent
    - Langlands.RealCoveringGroups.exists_mul_identityComponent_of_meets_components
    - Langlands.RealCoveringGroups.exists_identityComponent_mul_preimage_of_coveringMap
    - Langlands.RealCoveringGroups.mem_linearRootEndpointSubgroup_of_cartan_sign
    - Langlands.RealCoveringGroups.original_compactCartan_connectedComponent_eq_coroot_endpoints
    - Langlands.RealCoveringGroups.original_linear_pseudospherical_types
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_half_iff_of_span
    - Langlands.RealCoveringGroups.existsUnique_character_comp_iff_trivial_on_generators
    - Langlands.RealCoveringGroups.existsUnique_character_comp_iff_no_neg_one
    - Langlands.RealCoveringGroups.existsUnique_componentCharacter_of_irreducible
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_half_iff_trivial_on_fixedCompactIdentityComponent
    - Langlands.RealCoveringGroups.isUnitarizable_of_finiteIndex_equivariant_map
    - Langlands.RealCoveringGroups.isUnitarizable_iff_of_finiteIndex_equivariant_summand
    - Langlands.RealCoveringGroups.isUnitarizable_comp_iff_of_surjective
    - Langlands.RealCoveringGroups.isUnitarizable_iff_comp_finiteIndex
    - Langlands.RealCoveringGroups.isUnitarizable_iff_of_finiteIndex_invariant_subspace
    - Langlands.RealCoveringGroups.isSemisimpleModule_of_finiteIndex_normalizing_action
    - Langlands.RealCoveringGroups.exists_finite_simple_decomposition_of_finiteIndex
    - Langlands.RealCoveringGroups.isSimpleModule_jointAction_of_normal_finiteIndex_of_finrank_invariants_eq_one
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_comp_of_trivial_cartan
    - Langlands.RealCoveringGroups.mem_kFiniteVectors_comp_subtype_iff
    - Langlands.RealCoveringGroups.finiteIndex_comap_openSubgroup
    - Langlands.RealCoveringGroups.bijective_homLieDifferential_openSubgroup
    - Langlands.RealCoveringGroups.exists_equiv_smoothFiniteCoinduced_openSubgroup
    - Langlands.RealCoveringGroups.exists_equiv_differentiatedInduction_openSubgroup
    - Langlands.RealCoveringGroups.exists_equiv_normalizedPrincipalSeries_openSubgroup
    - Langlands.RealCoveringGroups.exists_lieEquiv_complexified_openSubgroup
    - Langlands.RealCoveringGroups.exists_equiv_normalizedPrincipalSeries_commonLieAlgebra
    - Langlands.RealCoveringGroups.exists_equiv_normalizedPrincipalSeries_identityComponent_of_cartan_components
    - Langlands.RealCoveringGroups.HasNormalizedPrincipalSeriesIdentityComponentRestriction
    - Langlands.RealCoveringGroups.hasNormalizedPrincipalSeriesIdentityComponentRestriction_of_cartan_components
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_comp_of_sq_eq_one
    - Langlands.RealCoveringGroups.isSimpleModule_restriction_of_simpleSubquotient
    - Langlands.RealCoveringGroups.isUnitarizableJointAction_iff_comp_finiteIndex
    - Langlands.RealCoveringGroups.distinguished_subquotient_restriction
    - Langlands.RealCoveringGroups.hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    - Langlands.RealCoveringGroups.exists_equiv_spherical_subquotient_restriction
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_spherical_subquotient
    - Langlands.RealCoveringGroups.exists_equiv_spherical_subquotients_of_intertwining_equiv
    - Langlands.RealCoveringGroups.exists_equiv_spherical_subquotient_of_restriction_equiv
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_restriction_equiv
    - Langlands.RealCoveringGroups.exists_continuous_splitTorus_cartan_factors
    - Langlands.RealCoveringGroups.injective_splitTorus_lieGroupExp
    - Langlands.RealCoveringGroups.range_splitTorus_lieGroupExp
    - Langlands.RealCoveringGroups.exists_smooth_splitTorus_cartan_logarithm
    - Langlands.RealCoveringGroups.exists_original_splitCartan_logarithm
    - Langlands.RealCoveringGroups.cocharacterFiltration_specialization_mem_identityComponent_iff
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_retraction_identityComponent
    - Langlands.RealCoveringGroups.exists_original_filtration_inducing_factors
    - Langlands.RealCoveringGroups.retraction_of_splitTorus_factorization
    - Langlands.RealCoveringGroups.kernel_le_identityComponent_of_splitTorus_factorization
    - Langlands.RealCoveringGroups.exists_smooth_factors_of_discrete_cartan_retraction
    - Langlands.RealCoveringGroups.exists_smooth_factors_of_splitTorus_projection
    - Langlands.RealCoveringGroups.exists_geometricBorel_inducing_factors
    - Langlands.RealCoveringGroups.exists_geometricBorel_smooth_product_factors
    - Langlands.RealCoveringGroups.exists_geometricBorel_smooth_product_factors_with_cartan_retraction
    - Langlands.RealCoveringGroups.exists_geometricBorel_principalSeries_identityComponent_equiv
    - Langlands.RealCoveringGroups.exists_compactIntersection_mul_identityComponent_of_meets_components
    - Langlands.RealCoveringGroups.HasScalarPrincipalSeriesComponentProperties
    - Langlands.RealCoveringGroups.normalizedPrincipalSeries_component_character_properties
    - Langlands.RealCoveringGroups.hasScalarPrincipalSeriesComponentProperties_of_cartan_retraction
    - Langlands.RealCoveringGroups.exists_geometricBorel_component_principalSeries_properties
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_trivial_of_restriction_equiv
    - Langlands.RealCoveringGroups.exists_compactRepresentation_of_trivial_on_ambientIdentityComponent
    - Langlands.RealCoveringGroups.exists_normalizedPrincipalSeries_component_constituent_comparison
    - Langlands.RealCoveringGroups.HasDistinguishedSubquotientRestrictionEquivalences
    - Langlands.RealCoveringGroups.hasDistinguishedSubquotientRestrictionEquivalences_of_restriction_equiv
    - Langlands.RealCoveringGroups.HasSphericalDistinguishedPrincipalSeriesRestriction
    - Langlands.RealCoveringGroups.hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
    - Langlands.RealCoveringGroups.exists_geometricBorel_distinguished_principalSeries_restriction
    - Langlands.RealCoveringGroups.exists_original_linear_principalSeries_restriction
    - Langlands.RealCoveringGroups.exists_real_complex_lieEquiv_openSubgroup
    - Langlands.RealCoveringGroups.exists_equiv_canonicalComponentPrincipalSeries
    - Langlands.RealCoveringGroups.exists_canonicalPrincipalSeriesRestriction_of_distinguished
    - Langlands.RealCoveringGroups.exists_equiv_spherical_subquotients_of_surjective_intertwining_equiv
    - Langlands.RealCoveringGroups.exists_equiv_spherical_subquotient_of_surjective_restriction_equiv
    - Langlands.RealCoveringGroups.HasDistinguishedSubquotientRestrictionComparison
    - Langlands.RealCoveringGroups.hasDistinguishedSubquotientRestrictionComparison_of_surjective_restriction_equiv
    - Langlands.RealCoveringGroups.invariants_comp_eq_of_surjective
    - Langlands.RealCoveringGroups.hasDistinguishedJointTypeSubquotient_trivial_of_surjective_comp
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_surjective_real_restriction_comparison
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_real_restriction_comparison
    - Langlands.RealCoveringGroups.exists_canonicalDistinguishedRestriction_of_distinguished
    - Langlands.RealCoveringGroups.exists_canonicalComplementarySeries_eq_of_distinguished
    - Langlands.RealCoveringGroups.exists_original_splitLinear_root_data
    - Langlands.RealCoveringGroups.exists_original_splitLinear_principalSeries_restriction
    - Langlands.RealCoveringGroups.exists_original_geometricBorel_principalSeries_restriction
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_comp_eq_of_cartan_maps
    - Langlands.RealCoveringGroups.exists_equiv_normalizedPrincipalSeries_pullback_of_cartan_maps
    - Langlands.RealCoveringGroups.centralizer_comap_image_eq_of_finite_ker
    - Langlands.RealCoveringGroups.exists_equiv_coinduced_of_surjective
    - Langlands.RealCoveringGroups.exists_equiv_smoothCoinduced_of_surjective_localDiffeomorph
    - Langlands.RealCoveringGroups.mem_kFiniteVectors_coinducedPullback_iff
    - Langlands.RealCoveringGroups.exists_equiv_smoothFiniteCoinduced_of_surjective_localDiffeomorph
    - Langlands.RealCoveringGroups.exists_equiv_differentiatedInduction_of_surjective_localDiffeomorph
    - Langlands.RealCoveringGroups.exists_real_complex_lieEquiv_of_localDiffeomorph
    - Langlands.RealCoveringGroups.exists_covering_finiteCartan_projection
    - Langlands.RealCoveringGroups.isProperMap_of_covering_finite_ker
    - Langlands.RealCoveringGroups.compactSpace_comap_of_covering_finite_ker
    - Langlands.RealCoveringGroups.finite_comap_of_finite_ker
    - Langlands.RealCoveringGroups.exists_homeomorph_ker_comp_of_section
    - Langlands.RealCoveringGroups.simplyConnectedSpace_ker_comp_of_section
    - Langlands.RealCoveringGroups.locallyPathConnectedSpace_ker_comp_of_section
    - Langlands.RealCoveringGroups.exists_preimage_inducing_cartan_projection
    - Langlands.RealCoveringGroups.exists_homeomorph_splitTorus_projection_ker
    - Langlands.RealCoveringGroups.splitTorus_projection_ker_topology
    - Langlands.RealCoveringGroups.exists_original_splitCartan_logarithm_with_kernel_topology
    - Langlands.RealCoveringGroups.cocharacterFiltration_projection_ker_topology
    - Langlands.RealCoveringGroups.exists_original_filtration_inducing_factors_with_kernel_topology
    - Langlands.RealCoveringGroups.exists_geometricBorel_covering_inducing_factors
    - Langlands.RealCoveringGroups.exists_original_geometric_complementarySeries_prescribed_cartan_maps
    - Langlands.RealCoveringGroups.exists_original_geometric_complementarySeries_prescribed_torus_maps
    - Langlands.RealCoveringGroups.cartanFixedPreimages_eq_of_original_factors_and_intertwining
    - Langlands.RealCoveringGroups.cartanForm_posDef_of_lieEquiv_intertwining
    - Langlands.RealCoveringGroups.center_sup_derived_toSubmodule_eq_top_of_lieEquiv
    - Langlands.RealCoveringGroups.centralizer_identity_transport_of_cartan_map
    - Langlands.RealCoveringGroups.commonBorel_logarithms_eq_through_original_base_cartan
    - Langlands.RealCoveringGroups.commonBorel_original_logarithms_eq_in_cartan_coordinates
    - Langlands.RealCoveringGroups.commonBorel_original_projections_and_differential_image
    - Langlands.RealCoveringGroups.commonCartan_coordinate_transition_eq
    - Langlands.RealCoveringGroups.commonCartan_inverseImages_eq
    - Langlands.RealCoveringGroups.commonCartan_lifted_logarithms_eq
    - Langlands.RealCoveringGroups.commonCartan_positiveRoot_images_eq
    - Langlands.RealCoveringGroups.compact_intertwiner_differentiatedInduction_compact_differential
    - Langlands.RealCoveringGroups.connectedSpace_covering_compact_of_original_factors
    - Langlands.RealCoveringGroups.contDiff_matrix_det
    - Langlands.RealCoveringGroups.contMDiff_units_map_and_differential
    - Langlands.RealCoveringGroups.continuousLinearMap_exp_apply_mem_of_invariant
    - Langlands.RealCoveringGroups.continuous_deriv_rootRotation_scalar
    - Langlands.RealCoveringGroups.coveringPreimage_subtype_smooth_and_differential_range
    - Langlands.RealCoveringGroups.coveringPreimages_eq_of_connected_and_differential_preimages_eq
    - Langlands.RealCoveringGroups.derivedCartanProperties_transport
    - Langlands.RealCoveringGroups.differentiatedInduction_intertwining_of_borel_identity_evaluation
    - Langlands.RealCoveringGroups.differentiatedInduction_intertwining_of_identity_evaluation
    - Langlands.RealCoveringGroups.eq_of_polynomial_dependence_and_positive_odd_eq
    - Langlands.RealCoveringGroups.eq_zero_of_exp_mul_uniformly_bounded
    - Langlands.RealCoveringGroups.evenSineKernel_cartan_integral
    - Langlands.RealCoveringGroups.evenSineKernel_complex_mass_ne_zero
    - Langlands.RealCoveringGroups.evenSineKernel_integral_neg_of_periodic
    - Langlands.RealCoveringGroups.evenSineKernel_mass_pos
    - Langlands.RealCoveringGroups.evenSineKernel_root_integral
    - Langlands.RealCoveringGroups.existsUnique_linearEquiv_of_equal_normalized_cyclic_coefficients
    - Langlands.RealCoveringGroups.existsUnique_normalized_compactInvariant_functional
    - Langlands.RealCoveringGroups.existsUnique_normalized_functional_original_spherical_subquotient
    - Langlands.RealCoveringGroups.exists_compactIdentity_lieAdjoint_maps_splitCartan
    - Langlands.RealCoveringGroups.exists_compactIdentity_lieAdjoint_maps_splitCartan_of_regular
    - Langlands.RealCoveringGroups.exists_compactInvariant_functional_with_haar_formula
    - Langlands.RealCoveringGroups.exists_compactNormalizer_positive_translate_of_trace_root_data
    - Langlands.RealCoveringGroups.exists_compact_evenSineKernel_intertwiner
    - Langlands.RealCoveringGroups.exists_compact_fixed_mean_preserving_invariant_functionals
    - Langlands.RealCoveringGroups.exists_compact_fixed_mean_of_continuous_orbit
    - Langlands.RealCoveringGroups.exists_compact_realNormalizer_action
    - Langlands.RealCoveringGroups.exists_componentCartan_projection_with_kernel_topology
    - Langlands.RealCoveringGroups.cartanRetraction_mem_identityComponent_of_connected_kernel
    - Langlands.RealCoveringGroups.exists_connected_graph_central_coverings
    - Langlands.RealCoveringGroups.exists_covering_compact_retraction
    - Langlands.RealCoveringGroups.exists_covering_positiveCartan_logarithm
    - Langlands.RealCoveringGroups.exists_derivedSeries_lieEquiv_of_lieEquiv
    - Langlands.RealCoveringGroups.exists_equiv_differentiatedInduction_of_equal_inducing
    - Langlands.RealCoveringGroups.exists_equiv_original_subquotients_of_equal_cyclic_coefficients
    - Langlands.RealCoveringGroups.exists_equiv_sphericalPrincipalSeries_of_equal_logarithms
    - Langlands.RealCoveringGroups.exists_equiv_spherical_subquotients_of_surjective_comparison
    - Langlands.RealCoveringGroups.exists_finite_connected_graph_central_coverings
    - Langlands.RealCoveringGroups.exists_finite_spanning_smooth_irreducible_summands
    - Langlands.RealCoveringGroups.exists_full_sphericalComplementarySeries_identityComponent_covering
    - Langlands.RealCoveringGroups.exists_full_spherical_covering_family_in_original_coordinates
    - Langlands.RealCoveringGroups.exists_geometricBorel_full_cartan_logarithm_differential
    - Langlands.RealCoveringGroups.exists_geometricBorel_smooth_product_factors_with_kernel_topology
    - Langlands.RealCoveringGroups.exists_geometricBorel_spherical_principalSeries
    - Langlands.RealCoveringGroups.exists_identityComponent_sphericalComplementarySeries_covering
    - Langlands.RealCoveringGroups.exists_identityComponent_spherical_covering_data
    - Langlands.RealCoveringGroups.exists_inner_logarithm_of_positive_eigenbasis
    - Langlands.RealCoveringGroups.exists_lieDerivation_logarithm_of_positive_eigenbasis
    - Langlands.RealCoveringGroups.exists_lifted_positiveCartan_exponential
    - Langlands.RealCoveringGroups.exists_linearMap_comp_eq_of_ker_le
    - Langlands.RealCoveringGroups.exists_normalizedPrincipalSeries_covering_of_positiveCartan
    - Langlands.RealCoveringGroups.exists_opposite_root_of_cartan_negation
    - Langlands.RealCoveringGroups.exists_original_algebraic_cartan_realization
    - Langlands.RealCoveringGroups.exists_original_algebraic_identityComponents_finite_common_cover
    - Langlands.RealCoveringGroups.exists_original_cartan_coordinates_of_torus_differential
    - Langlands.RealCoveringGroups.exists_original_cartan_identityComponents_finite_common_cover
    - Langlands.RealCoveringGroups.exists_original_common_compact_principalSeries_realization
    - Langlands.RealCoveringGroups.exists_original_compactIdentity_normalizer_matching_positive_system
    - Langlands.RealCoveringGroups.exists_original_compactIdentity_normalizer_positive_translate
    - Langlands.RealCoveringGroups.exists_original_compact_corrected_positive_cartan_equivalence
    - Langlands.RealCoveringGroups.exists_original_compatible_finite_common_cover
    - Langlands.RealCoveringGroups.exists_original_faithful_cartan_complex_representation
    - Langlands.RealCoveringGroups.exists_original_finite_common_cover_preserving_cartan
    - Langlands.RealCoveringGroups.exists_original_geometric_compatible_common_cover
    - Langlands.RealCoveringGroups.exists_original_geometric_simple_reflection_unitarity
    - Langlands.RealCoveringGroups.exists_original_geometric_spherical_data
    - Langlands.RealCoveringGroups.exists_original_geometric_spherical_root_data
    - Langlands.RealCoveringGroups.exists_original_inner_conjugates_cartanInvolutions_fixing_product
    - Langlands.RealCoveringGroups.exists_original_inner_conjugates_cartanInvolutions_on_ideal
    - Langlands.RealCoveringGroups.exists_original_inner_conjugates_reductive_cartanInvolutions
    - Langlands.RealCoveringGroups.exists_original_inner_conjugates_reductive_cartanInvolutions_fixing_common_negative
    - Langlands.RealCoveringGroups.exists_original_irreducible_matrix_family
    - Langlands.RealCoveringGroups.exists_original_localLieEquiv_intertwining_cartanInvolutions
    - Langlands.RealCoveringGroups.exists_original_localLieEquiv_intertwining_fixing_common_negative
    - Langlands.RealCoveringGroups.exists_original_localLieEquiv_matching_cartan
    - Langlands.RealCoveringGroups.exists_original_positive_regular_direction
    - Langlands.RealCoveringGroups.exists_original_principalSeries_compact_kernel
    - Langlands.RealCoveringGroups.exists_original_rootEquiv_of_cartan_map
    - Langlands.RealCoveringGroups.exists_original_simple_quarter_rotation_positive_word
    - Langlands.RealCoveringGroups.exists_original_simple_reflection_permutation_data
    - Langlands.RealCoveringGroups.exists_original_simple_root_integral_lie_intertwiner
    - Langlands.RealCoveringGroups.exists_original_simple_roots_halfSum_and_strings
    - Langlands.RealCoveringGroups.exists_original_sphericalPrincipalSeries_vector_and_haar_functional
    - Langlands.RealCoveringGroups.exists_original_splitLinear_compact_root_integrals
    - Langlands.RealCoveringGroups.exists_original_splitTorus_positiveCartan
    - Langlands.RealCoveringGroups.exists_polynomial_cyclic_coefficient_of_affine_generators
    - Langlands.RealCoveringGroups.exists_positiveCartan_openSubgroup_coordinates
    - Langlands.RealCoveringGroups.exists_positive_coroot_trace_functional
    - Langlands.RealCoveringGroups.exists_positive_eigenbasis_cartanProduct
    - Langlands.RealCoveringGroups.exists_positive_translate_of_compact_reflections
    - Langlands.RealCoveringGroups.exists_positive_translate_of_compact_root_permutations
    - Langlands.RealCoveringGroups.exists_real_matrix_trace_factorization_of_central_scalars
    - Langlands.RealCoveringGroups.exists_real_scalar_central_action_of_irreducible_and_symmetric
    - Langlands.RealCoveringGroups.exists_real_scalar_original_central_subrepresentation
    - Langlands.RealCoveringGroups.exists_real_trace_factorization_of_central_scalars
    - Langlands.RealCoveringGroups.exists_rootBase_of_regular_real_functional
    - Langlands.RealCoveringGroups.exists_scalar_central_action_of_irreducible_complexification
    - Langlands.RealCoveringGroups.exists_simple_reflection_word_positive
    - Langlands.RealCoveringGroups.exists_smooth_irreducible_decomposition_of_adjoint_range
    - Langlands.RealCoveringGroups.exists_smooth_kFinite_compact_convolution
    - Langlands.RealCoveringGroups.exists_smooth_matrix_realizing_original_finite_representation
    - Langlands.RealCoveringGroups.exists_sphericalComplementarySeries_covering_preimage_eq_of_positiveCartan
    - Langlands.RealCoveringGroups.exists_sphericalPrincipalSeries_covering_comparison_of_positiveCartan
    - Langlands.RealCoveringGroups.exponent_two_character_torus_exp_eq_one
    - Langlands.RealCoveringGroups.finiteCovering_identityComponent_isProperMap
    - Langlands.RealCoveringGroups.finiteKernelCovering_isProperMap
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_comp_hom
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_jointly_faithful_of_spanning_summands
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_natural_of_intertwining
    - Langlands.RealCoveringGroups.finite_central_common_kernel_of_real_infinitesimal_scalars
    - Langlands.RealCoveringGroups.finite_central_subgroup_of_irreducible_det_eq_one
    - Langlands.RealCoveringGroups.finite_central_subgroup_of_original_hermitian_representations
    - Langlands.RealCoveringGroups.finite_components_of_finite_character_connected_kernel
    - Langlands.RealCoveringGroups.exists_geometricBorel_lieGroup_and_finite_components
    - Langlands.RealCoveringGroups.finite_components_original_borel_preimage
    - Langlands.RealCoveringGroups.finite_subgroup_comap_of_finite_kernel
    - Langlands.RealCoveringGroups.finite_subgroup_of_scalar_actions_and_det_eq_one
    - Langlands.RealCoveringGroups.freeAlgebra_intertwining_of_original_generators
    - Langlands.RealCoveringGroups.freeAlgebra_original_jointAction_apply
    - Langlands.RealCoveringGroups.freeAlgebra_original_jointAction_surjective
    - Langlands.RealCoveringGroups.full_sphericalComplementarySeries_eq_of_common_cover_logarithms
    - Langlands.RealCoveringGroups.geometricBorel_contraction_criterion_of_original_filtration
    - Langlands.RealCoveringGroups.geometricBorel_contraction_criterion_of_positiveRootImage
    - Langlands.RealCoveringGroups.hasDerivAt_evenSineKernel_cartan_primitive
    - Langlands.RealCoveringGroups.hasDerivAt_evenSineKernel_root_primitive
    - Langlands.RealCoveringGroups.hasDerivAt_matrix_det_of_one
    - Langlands.RealCoveringGroups.hasDerivAt_normalized_exponential_affine_parameter
    - Langlands.RealCoveringGroups.hasDistinguishedJointTypeSubquotient_trivial_iff_of_surjective_intertwining_equiv
    - Langlands.RealCoveringGroups.hasDistinguishedTypeSubquotient_trivial_iff_of_linearEquiv
    - Langlands.RealCoveringGroups.hasDistinguishedTypeSubquotient_trivial_iff_of_semilinearEquiv
    - Langlands.RealCoveringGroups.hasDistinguishedTypeSubquotient_trivial_of_linearEquiv
    - Langlands.RealCoveringGroups.hasDistinguishedTypeSubquotient_trivial_of_semilinearEquiv
    - Langlands.RealCoveringGroups.hasFDerivAt_matrix_det_one
    - Langlands.RealCoveringGroups.identityComponent_contraction_criterion
    - Langlands.RealCoveringGroups.identityComponent_covering_ambient_properties
    - Langlands.RealCoveringGroups.isClosed_realLieSubalgebraNormalizer
    - Langlands.RealCoveringGroups.isCompact_closure_image_iff_of_isProperMap
    - Langlands.RealCoveringGroups.isCompact_closure_matrixUnits_range_of_entry_bounds
    - Langlands.RealCoveringGroups.isCompact_closure_range_comp_iff_of_isProperMap
    - Langlands.RealCoveringGroups.isCoveringMap_subtype_comp_of_isClopen
    - Langlands.RealCoveringGroups.isSemisimpleRepresentation_of_adjoint_range
    - Langlands.RealCoveringGroups.isSimpleModule_comp_surjective_algHom
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_of_injective_intertwining
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_equal_ambient_coefficients
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_equal_cyclic_coefficients
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_surjective_real_intertwining_equiv
    - Langlands.RealCoveringGroups.ker_eq_of_vanishes_on_complement_and_separates
    - Langlands.RealCoveringGroups.lieEquiv_shiftedAdjoint_pow
    - Langlands.RealCoveringGroups.lieHom_shiftedAdjoint_pow
    - Langlands.RealCoveringGroups.linearCharacter_eq_zero_of_ambient_rootSpace
    - Langlands.RealCoveringGroups.linearCharacter_eq_zero_of_shiftedAdjoint_pow
    - Langlands.RealCoveringGroups.linearCharacter_shiftedAdjoint_pow
    - Langlands.RealCoveringGroups.linearMap_eq_zero_of_spanning_original_summands
    - Langlands.RealCoveringGroups.matrixContraction_closure_compact_of_triangular_entries
    - Langlands.RealCoveringGroups.matrixLieDifferential_normalized_root_pair
    - Langlands.RealCoveringGroups.matrixLogAbsDetHom
    - Langlands.RealCoveringGroups.matrixLogAbsDetHom_lieGroupExp
    - Langlands.RealCoveringGroups.matrix_det_eq_exp_of_real_trace_factorization
    - Langlands.RealCoveringGroups.matrix_det_eq_one_on_common_kernel_of_real_trace_factorization
    - Langlands.RealCoveringGroups.matrix_det_lieGroupExp_smul
    - Langlands.RealCoveringGroups.matrix_trace_commutator_coroot
    - Langlands.RealCoveringGroups.matrix_trace_mul_transpose_pos
    - Langlands.RealCoveringGroups.mem_center_of_surjective_lieHom
    - Langlands.RealCoveringGroups.mem_realLieSubalgebraNormalizer_iff
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_trivial_eq_of_logarithms
    - Langlands.RealCoveringGroups.normalizedPrincipalSeries_spherical_properties_of_global_factors
    - Langlands.RealCoveringGroups.normalized_compactInvariant_functional_comp_equivariant
    - Langlands.RealCoveringGroups.normalized_exponential_mfderiv_affine
    - Langlands.RealCoveringGroups.normalized_exponential_mfderiv_three_parameters
    - Langlands.RealCoveringGroups.normalized_exponential_parameter_deriv_affine
    - Langlands.RealCoveringGroups.oneParameter_complex_eq_exp_of_hasDerivAt_zero
    - Langlands.RealCoveringGroups.originalBorel_vectorCharacters_eq_of_cartan_differentials
    - Langlands.RealCoveringGroups.original_Borel_logarithm_normalized_upper_eq_zero
    - Langlands.RealCoveringGroups.original_action_eq_of_spanning_summand_actions
    - Langlands.RealCoveringGroups.original_commonBorel_logarithms_eq_of_finite_cover
    - Langlands.RealCoveringGroups.original_compactPrincipalSeries_lieAction_affine
    - Langlands.RealCoveringGroups.original_compact_rootRotation_signed_conjugation
    - Langlands.RealCoveringGroups.original_family_reflection_unitarity_of_affine_compact_realization
    - Langlands.RealCoveringGroups.original_finite_pullback_differential_properties
    - Langlands.RealCoveringGroups.original_hermitian_identityComponent_properties
    - Langlands.RealCoveringGroups.original_lieAdjoint_exp_eq_operatorExp
    - Langlands.RealCoveringGroups.original_lieAdjoint_exp_mem_of_bracket_invariant
    - Langlands.RealCoveringGroups.original_logarithm_global_factor_zero_on_compact
    - Langlands.RealCoveringGroups.original_logarithm_mfderiv_on_full_cartan
    - Langlands.RealCoveringGroups.original_normalizedInducing_left_differential
    - Langlands.RealCoveringGroups.original_normalizedPrincipalSeries_borel_identity_value
    - Langlands.RealCoveringGroups.original_normalizedPrincipalSeries_positiveRootSum_differential_zero
    - Langlands.RealCoveringGroups.original_normalizedPrincipalSeries_positiveRootSum_identity_zero
    - Langlands.RealCoveringGroups.original_normalizedPrincipalSeries_simple_reflection_unitarity
    - Langlands.RealCoveringGroups.original_normalizedRootHom_lower_weight
    - Langlands.RealCoveringGroups.original_normalized_root_cartan_pairing_two
    - Langlands.RealCoveringGroups.original_principalSeries_evenSineKernel_cartan_and_upper
    - Langlands.RealCoveringGroups.original_principalSeries_evenSineKernel_other_positive_eq_zero
    - Langlands.RealCoveringGroups.original_principalSeries_weightedKernel_other_positive_eq_zero
    - Langlands.RealCoveringGroups.original_rootRotation_fixes_cartan_root_kernel
    - Langlands.RealCoveringGroups.original_rootRotation_lieAdjoint_cartan_and_upper
    - Langlands.RealCoveringGroups.original_simple_rootRotation_preserves_other_positive_root_sum
    - Langlands.RealCoveringGroups.original_simple_root_generator_preserves_other_positive_root_sum
    - Langlands.RealCoveringGroups.original_simple_root_normalized_parameter_coordinates
    - Langlands.RealCoveringGroups.original_sphericalSubquotient_coefficients_eq_ambient
    - Langlands.RealCoveringGroups.original_torus_section_logarithm
    - Langlands.RealCoveringGroups.parameter_predicate_invariant_linear_word
    - Langlands.RealCoveringGroups.parameter_predicate_invariant_original_coroot_word
    - Langlands.RealCoveringGroups.polynomial_eq_of_eval_positive_odd_eq
    - Langlands.RealCoveringGroups.positiveCartan_range_le_connectedComponent
    - Langlands.RealCoveringGroups.positiveRootSpaceSum_comap_of_lieEquiv
    - Langlands.RealCoveringGroups.positiveRootSpaceSum_eq_of_root_signs
    - Langlands.RealCoveringGroups.positiveRootSpaceSum_map_of_lieEquiv
    - Langlands.RealCoveringGroups.positive_root_add_simple_other
    - Langlands.RealCoveringGroups.positive_root_finset_eq_image_of_original_cartan_equivalence
    - Langlands.RealCoveringGroups.positive_root_signs_of_mapped_borelLieImage
    - Langlands.RealCoveringGroups.positive_root_signs_of_positiveRootSpaceSum_eq
    - Langlands.RealCoveringGroups.positive_root_sub_simple_other
    - Langlands.RealCoveringGroups.prescribed_cartan_parameter_preimage_eq_of_target_invariance
    - Langlands.RealCoveringGroups.prescribed_cartan_parameter_eq_iff_of_tangent_basis
    - Langlands.RealCoveringGroups.realLieSubalgebraNormalizer
    - Langlands.RealCoveringGroups.rightTranslationDerivative_eq_left_differential_adjoint
    - Langlands.RealCoveringGroups.rootBase_isPos_iff_of_positive_on_support
    - Langlands.RealCoveringGroups.rootRotation_left_differential_eq_scalar_deriv
    - Langlands.RealCoveringGroups.rootSpace_le_positiveRootSpaceSum_iff
    - Langlands.RealCoveringGroups.rootSpace_map_of_lieEquiv
    - Langlands.RealCoveringGroups.rootSpace_mem_iff_of_lieEquiv
    - Langlands.RealCoveringGroups.root_signs_eq_of_positive_imp_of_cartan_negation
    - Langlands.RealCoveringGroups.root_value_ne_zero_on_regular_normalizer_translate
    - Langlands.RealCoveringGroups.scalarComplementarySeries_eq_spherical_of_same_inducing_maps
    - Langlands.RealCoveringGroups.simple_coroot_halfSum
    - Langlands.RealCoveringGroups.simple_reflection_halfSum
    - Langlands.RealCoveringGroups.sl2Hom_upper_ne_zero_of_ne_zero
    - Langlands.RealCoveringGroups.sl2Rotation_lieAdjoint_cartan
    - Langlands.RealCoveringGroups.sl2Rotation_lieAdjoint_upper
    - Langlands.RealCoveringGroups.sl2TangentLieEquiv_adjoint_matrix
    - Langlands.RealCoveringGroups.smooth_vectorCharacter_coordinates_eq_of_mfderiv_eq
    - Langlands.RealCoveringGroups.smooth_vectorCharacter_eq_of_mfderiv_eq
    - Langlands.RealCoveringGroups.sphericalComplementarySeries_eq_of_equal_subgroups_and_logarithms
    - Langlands.RealCoveringGroups.sphericalComplementarySeries_preimage_eq_of_equal_logarithms
    - Langlands.RealCoveringGroups.spherical_coefficients_eq_of_nonzero_spherical_intertwiner
    - Langlands.RealCoveringGroups.spherical_coefficients_reflection_eq_of_affine_generators_and_integral_intertwiners
    - Langlands.RealCoveringGroups.splitTorus_lieGroupExp_add
    - Langlands.RealCoveringGroups.subgroupPreimages_eq_of_original_contraction_criteria
    - Langlands.RealCoveringGroups.subgroupPreimages_eq_of_proper_contraction_criteria
    - Langlands.RealCoveringGroups.subgroup_contraction_criterion_comap_of_isProperMap
    - Langlands.RealCoveringGroups.subgroup_contraction_criterion_of_original_matrix_filtration
    - Langlands.RealCoveringGroups.trace_coroot_eq_positive_multiple_root
    - Langlands.RealCoveringGroups.trace_eq_zero_of_mem_derivedSeries_one
    - Langlands.RealCoveringGroups.triangular_entries_of_matrixContraction_compact_closure
    - Langlands.RealCoveringGroups.vectorCharacter_eq_of_equal_on_exponentials_of_finite_components
    - Langlands.RealCoveringGroups.vectorCharacter_eq_of_finiteIndex_eqOn
    - Langlands.RealCoveringGroups.vectorCharacter_lieGroupExp_eq_mfderiv
    - Langlands.RealCoveringGroups.vectorCharacter_mfderiv_adjoint_invariant
    - Langlands.RealCoveringGroups.vectorCharacter_mfderiv_lie_eq_zero
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Lemmas 4.19–4.20, pp. 714–715
---

# Linear compact types and finite-index unitarity criteria

**Convention (representation category).** Throughout the representation-theoretic
assertions, representations are algebraic $(\mathfrak g,K)$-modules. A module
is unitarizable if it admits a positive-definite Hermitian form preserved
by $K$ for which the real Lie algebra acts by skew-adjoint operators.

**Verified scope.** All assertions of ABPTV Lemmas 4.19 and 4.20 are proved in the algebraic $(\mathfrak g,K)$-module category, with unitarizability defined by an invariant positive-definite Hermitian form. The comparisons retain all complex parameters, the full split centre and the prescribed Cartan and torus maps. The complete statements and proofs are given in [[node:unitary_shimura.linear_pseudospherical_types|pseudospherical types of possibly disconnected split linear groups]].

**Lemma.** Let \(G\) be a real Lie group with a faithful smooth matrix
realization in which the involution \(\theta\) acts by inverse transpose.
Suppose its fixed subgroup \(K\) is compact. Let \(\mathfrak a\) be a
subalgebra of \(\operatorname{Lie}(G)\) negated by the differential of
\(\theta\), and suppose \(\mathfrak a\) is the centralizer of some
\(H\in\mathfrak a\). For every vector \(X\) negated by the differential
of \(\theta\), there exists \(u\in K^0\) with
\(\operatorname{Ad}(u)X\in\mathfrak a\).

**Proof.** The trace pairing in the given realization is invariant
and negative definite on \(\operatorname{Lie}(K)\), whose matrices
are skew-symmetric. Apply the
[[node:unitary_shimura.compact_adjoint_conjugacy|compact conjugacy proposition]]
to \(H\) and \(X\) over \(K^0\). It gives \(u\in K^0\) for which
\([H,\operatorname{Ad}(u)X]=0\). The centralizer hypothesis gives the
assertion. \(\square\)

**Definition (logarithmic absolute determinant).** If
\(\rho:G\to\operatorname{GL}_n(\mathbb C)\) is a group
representation, its logarithmic absolute determinant is the additive
character
\[
\ell_\rho(g)=\log|\det\rho(g)|\in\mathbb R.
\]
The determinant is nonzero, so multiplicativity of the determinant and
the absolute value makes this an additive homomorphism.

**Lemma (determinants on the original exponential curves).** Let
\(G\) be a finite-dimensional real Lie group and let
\(\rho:G\to\operatorname{GL}_n(\mathbb C)\) be smooth, with actual
infinitesimal matrix representation \(d\rho\). For every
\(X\in\mathfrak g\) and every \(t\in\mathbb R\),
\[
\det\rho(\exp_G(tX))=\exp(t\operatorname{tr}d\rho(X)).
\]
Consequently
\(\ell_\rho(\exp_G X)=\operatorname{Re}\operatorname{tr}d\rho(X)\).

**Proof.** The original curve
\(t\mapsto\rho(\exp_G(tX))\) is a one-parameter subgroup whose
derivative at zero is \(d\rho(X)\). Its determinant is multiplicative
in the parameter and has derivative \(\operatorname{tr}d\rho(X)\)
at zero by the determinant differential lemma. The complex
one-parameter character lemma proves the first identity. Taking
absolute values and logarithms proves the second, because
\(|\exp z|=\exp(\operatorname{Re}z)\). \(\square\)

**Proposition (determinant character from real traces).** Let \(G\)
be a connected finite-dimensional real Lie group. Let
\((\rho_i)_{i\in I}\) be a family of smooth finite-dimensional
complex matrix representations, and let \(\sigma\) be another such
representation. Suppose that a real linear map
\(\Lambda:\mathbb R^I\to\mathbb R\) satisfies
\[
\operatorname{tr}d\sigma(X)=
\Lambda\bigl((\operatorname{Re}\operatorname{tr}d\rho_i(X))_{i\in I}\bigr)
\qquad(X\in\mathfrak g),
\]
where the right side is regarded as a complex number. Then, for every
\(g\in G\),
\[
\det\sigma(g)=
\exp\left(\Lambda\bigl((\ell_{\rho_i}(g))_{i\in I}\bigr)\right).
\]
In particular, if \(\rho_i(g)=1\) for every \(i\), then
\(\det\sigma(g)=1\).

**Proof.** The two sides of the asserted equality are group characters
with values in \(\mathbb C^\times\). The preceding lemma and the
trace factorization make them equal on \(\exp_G X\) for every
\(X\in\mathfrak g\). A connected Lie group is generated by these
exponentials, so the characters agree on all of \(G\). If every
\(\rho_i(g)=1\), then every logarithmic absolute determinant at
\(g\) is zero, proving the last assertion. \(\square\)

**Lemma (smooth invariant subspaces and their differentials).** Let
\(G\) be a real Lie group. Let \(\rho\) and \(\tau\) be
finite-dimensional complex representations on \(V\) and \(W\), and
let \(j:W\to V\) be an injective complex-linear map satisfying
\(j\tau(g)=\rho(g)j\) for every \(g\in G\). If \(\rho\) is smooth,
then \(\tau\) is smooth. If both representations are smooth, then
\[
j\,d\tau(X)=d\rho(X)j\qquad(X\in\mathfrak g).
\]
The differential identity holds for any complex-linear intertwiner,
without an injectivity assumption.

**Proof.** Choose a complex-linear left inverse \(p:V\to W\) of
\(j\), which exists by extending a basis of \(j(W)\). Then
\(\tau(g)w=p\rho(g)j(w)\). Linear maps between finite-dimensional
vector spaces are smooth, so this formula proves smoothness of every
orbit map of \(\tau\). Differentiating
\(j\tau(g)w=\rho(g)j(w)\) at the identity and applying the chain rule
gives the differential identity. The last argument does not use
injectivity of \(j\). \(\square\)

**Lemma (the inherited scalar structure).** Let $G$ be a group and let $M$
be a complex vector space equipped with a compatible $\mathbb C[G]$-module
structure. If $M$ is simple as a $\mathbb C[G]$-module, the representation
of $G$ obtained by restricting this action to the group elements is
irreducible on the original complex vector space $M$.

**Proof.** Extending the restricted action linearly to $\mathbb C[G]$
recovers the given module action, by the defining universal property of
the group algebra. Thus the invariant complex subspaces are precisely
the $\mathbb C[G]$-submodules. Simplicity gives irreducibility. $\square$

**Convention (real scalar actions).** Each ambient complex Hermitian
space retains its given real scalar action, compatible with its complex
scalar action in the sense that $r\cdot v=(r\cdot 1_{\mathbb C})\cdot v$
for every $r\in\mathbb R$ and every vector $v$. A complex-linear
inclusion of an invariant subspace is therefore also real linear.
The action of $\mathbb R$ on an algebraic summand is the restriction of
its inherited complex scalar action. The ambient real action and norm
remain the given ones throughout differentiation.

**Proposition (the original irreducible summands).** Let \(V\) be a
finite-dimensional complex Hermitian space, and let \(\rho\) be a
smooth representation of a real Lie group \(G\) on \(V\). Suppose
that for every \(g\in G\) there exists \(h\in G\) such that
\(\rho(g)^*=\rho(h)\). Then the original representation is a finite
direct sum of irreducible smooth subrepresentations.

**Proof.** If \(U\subseteq V\) is invariant, then, for
\(u\in U\) and \(v\in U^\perp\),
\(\langle u,\rho(g)v\rangle=\langle\rho(g)^*u,v\rangle=0\).
Thus \(U^\perp\) is invariant, and finite-dimensional orthogonal
decomposition gives an invariant complement to every subrepresentation.
The representation is therefore semisimple. A semisimple
finite-dimensional module is a finite direct sum of simple modules;
apply this assertion through the usual correspondence between complex
representations of \(G\) and modules over \(\mathbb C[G]\).
The summand inclusions are the original complex-linear intertwiners.
The preceding lemma proves smoothness of each summand and identifies its
infinitesimal action with the restriction of the original orbit
differential. \(\square\)

**Lemma (faithfulness on the original spanning summands).** Let \(\rho\)
be a finite-dimensional complex representation of a group \(G\) on
\(V\), and let \((V_i)_{i\in I}\) be a finite family of original
invariant subspaces with \(V=\sum_i V_i\). An endomorphism of \(V\)
vanishing on every \(V_i\) is zero. Consequently, if two elements of
\(G\) have the same action on every \(V_i\), then their actions on
\(V\) are equal. If \(G\) is a Lie group, the original representations
are smooth, and the original differential \(d\rho\) is faithful, then
the differentials of the restricted representations are jointly faithful.

**Proof.** A linear endomorphism vanishing on each \(V_i\) vanishes on
their sum, which is \(V\). Apply this assertion to
\(\rho(g)-\rho(h)\) to obtain the group-action conclusion. For the
last assertion, let \(X\in\mathfrak g\) act trivially on every
restricted representation. Naturality of the original orbit differential
with the summand inclusions makes \(d\rho(X)\) zero on each
\(V_i\). It is therefore zero on \(V\), and faithfulness gives
\(X=0\). \(\square\)

**Lemma (real central infinitesimal scalars).** Let \(L\) be a real
Lie algebra and let \(\sigma:L\to\operatorname{End}_{\mathbb C}(V)\)
be a real Lie algebra representation on a finite-dimensional complex
vector space. Suppose that its stated complexification on
\(\mathbb C\otimes_{\mathbb R}L\) is irreducible. Then each
\(Z\in Z(L)\) acts by a complex scalar. If \(V\) is a nonzero
Hermitian space and \(\sigma(Z)\) is Hermitian symmetric, that scalar
is real.

**Proof.** For \(X\in L\), centrality gives
\([\sigma(X),\sigma(Z)]=\sigma([X,Z])=0\). Complex linearity
extends this commutation identity to the stated complexification.
Thus \(\sigma(Z)\) is an endomorphism of the irreducible complexified
Lie module. Schur's lemma gives \(\sigma(Z)=c\operatorname{id}\)
for some \(c\in\mathbb C\). If \(\sigma(Z)\) is symmetric, choose
\(v\neq0\). Then
\[
\overline c\langle v,v\rangle
=\langle cv,v\rangle
=\langle v,cv\rangle
=c\langle v,v\rangle.
\]
Since \(\langle v,v\rangle\neq0\), one has \(\overline c=c\).
Hence \(c\in\mathbb R\). \(\square\)

**Proposition (real trace factorization on the full Lie algebra).** Let
\(L\) be a finite-dimensional real Lie algebra with
\(L=Z(L)+[L,L]\). Let \((\sigma_i,V_i)_{i\in I}\) be a finite
jointly faithful family of real Lie algebra representations on nonzero
finite-dimensional complex vector spaces. Let \(\tau\) be another
such representation. Suppose that each \(Z\in Z(L)\) acts by a real
scalar in every \(\sigma_i\) and in \(\tau\). There exists a real
linear functional \(\Lambda:\mathbb R^I\to\mathbb R\) such that
\[
\operatorname{tr}\tau(X)=
\Lambda\bigl((\operatorname{Re}\operatorname{tr}\sigma_i(X))_{i\in I}\bigr)
\qquad(X\in L).
\]

**Proof.** The trace of a commutator is zero. Consequently all the trace
functionals vanish on \([L,L]\). On the centre, write
\(\sigma_i(Z)=r_i(Z)\operatorname{id}_{V_i}\) with
\(r_i(Z)\in\mathbb R\). Its real trace is
\((\dim_{\mathbb C}V_i)r_i(Z)\). If all these traces vanish, every
\(r_i(Z)=0\), since \(\dim_{\mathbb C}V_i>0\). Joint faithfulness
then gives \(Z=0\). Thus the real source trace family separates the
full centre. The trace-separation lemma makes its kernel exactly
\([L,L]\). The target trace is real on the centre by its real scalar
action, and vanishes on \([L,L]\), so it is real on \(L\). Its real
part factors through the source trace family by the linear extension
argument in that lemma. This is the asserted factorization.
\(\square\)

**Corollary (finite central common kernels).** Let \(G\) be a connected
finite-dimensional real Lie group with reductive Lie algebra. Let
\((\rho_i)_{i\in I}\) and \((\sigma_j)_{j\in J}\) be finite
families of smooth complex matrix representations on nonzero spaces.
Suppose that the differentials of the \(\rho_i\) are jointly faithful,
that central Lie algebra elements act by real scalars in both families,
and that each \(\sigma_j\) is irreducible. Let \(S\leq Z(G)\) be
contained in the common kernel of all the \(\rho_i\), and suppose that
the restrictions \((\sigma_j|_S)_j\) are jointly faithful. Then
\(S\) is finite.

**Proof.** For each \(j\), the full-centre trace-factorization
proposition expresses the actual trace of \(d\sigma_j\) as a real
linear functional of the real traces of the \(d\rho_i\). The
determinant-character proposition implies that
\(\det\sigma_j(s)=1\) for every \(s\in S\). Centrality of \(S\)
and irreducibility of \(\sigma_j\) make each \(\sigma_j(s)\) scalar
by Schur's lemma. The scalar-action finiteness lemma now applies to the
jointly faithful target family. \(\square\)

**Proposition.** Let \(H=\mathbf H(\mathbb R)\), where \(\mathbf H\)
is a connected split reductive real algebraic group. Let \(\theta\)
be a Cartan involution with compact fixed subgroup \(K_H\), and let
\(A_H\) be the original split Cartan on which \(\theta\) acts by
inversion. Put \(M_H=K_H\cap A_H\). With the normalized root rotations,
every component of \(H\) meets \(M_H\). Consequently \(M_H\to H/H^0\)
is surjective and \(H/H^0\) is finite abelian. The kernel of
\(K_H\to H/H^0\) is \(K_H^0\).

**Proof.** Write \(\mathfrak a_H=\operatorname{Lie}(A_H)\). Choose
\(X\in\mathfrak a_H\) with Lie algebra centralizer \(\mathfrak a_H\).
Fix \(k\in K_H\). In a faithful inverse-transpose realization, the
trace pairing is invariant and negative definite on the fixed Lie
algebra. The
[[node:unitary_shimura.compact_adjoint_conjugacy|compact conjugacy proposition]]
applied over \(K_H^0\) gives \(u\in K_H^0\) such that
\([X,\operatorname{Ad}(uk)X]=0\). Thus \(\operatorname{Ad}(uk)X\)
belongs to \(\mathfrak a_H\). Since \(\mathfrak a_H\) is abelian,
\(\operatorname{Ad}((uk)^{-1})\mathfrak a_H\subseteq\mathfrak a_H\).
The dimensions are equal. Preservation of the Lie algebra in both
directions implies preservation of the original split torus by
algebraic conjugation, so \(uk\in N_{K_H}(A_H)\).

The [[node:unitary_shimura.root_endpoint_and_weyl_comparisons|normalizer quotient theorem]]
gives generators for \(N_{K_H}(A_H)/M_H\) represented by the normalized
quarter rotations. These lie in \(K_H^0\), since each lies on a rotation
curve from the identity. Every element of \(N_{K_H}(A_H)\) therefore
differs from an element of \(M_H\) by a product of elements of
\(K_H^0\). By the [[node:unitary_shimura.compact_cover_connectedness|polar retraction]],
every component of \(H\) meets \(K_H\), and \(K_H\cap H^0=K_H^0\).
Hence every component meets \(M_H\). The component quotient is
abelian as an image of \(M_H\), and it is finite because it is
discrete and is the continuous image of the compact group \(K_H\).
\(\square\)

**Corollary.** Let $p:\widetilde K_H\to K_H$ be a covering
homomorphism and put $\widetilde M_H=p^{-1}(M_H)$. Then
$\widetilde K_H=\widetilde K_H^\circ\widetilde M_H$.

**Proof.** The kernel comparison identifies the components of $K_H$
with those of $H$. Hence $M_H$ meets every component of $K_H$.
Given $x\in\widetilde K_H$, choose $m\in M_H$ in the component of
$p(x)$. The point $p(x)m^{-1}$ can be joined to the identity by a path
in $K_H$. Lift this path from the identity of $\widetilde K_H$ and let
$u$ be its endpoint. Then $u\in\widetilde K_H^\circ$ and
$p(u^{-1}x)=m$, giving the asserted factorization. $\square$

**Proposition.** Let \(K\) be a Lie group and let a family of smooth
one-parameter subgroups with period \(2\pi\) generate \(K^0\), the identity
component of \(K\). A smooth finite-dimensional complex representation
of \(K\) has level at most one half relative to the family if and only
if it is trivial on \(K^0\). In a finite-dimensional Lie group,
a finite family with tangent generators spanning \(\operatorname{Lie}(K)\)
satisfies the generation condition.

For the fixed subgroup of a Cartan involution on a reductive real Lie
group, assume the split Cartan comparison and the injective differential
of the fixed-subgroup inclusion. If the rotations have projected tangent
generators equal to the normalized compact root generators, they satisfy
the spanning condition.

If \(p:M\to C\) is a surjective group homomorphism and its kernel is
generated by a family \((m_i)\), a character of \(M\) factors uniquely
through \(C\) if and only if it is trivial on every \(m_i\).
When each \(m_i^2=1\), this is equivalent to excluding the value
\(-1\) on every \(m_i\).

**Proof.** By the \(2\pi\) period, the imaginary differentials have
integral eigenvalues. A level bound of one half forces all these
eigenvalues to be zero. Periodicity gives a decomposition into
eigenspaces, and the orbit equation then shows that each rotation
acts trivially. Thus \(K^0\) acts trivially. Conversely, the orbit
curves are constant for a representation trivial on \(K^0\), so their
differentials vanish. The spanning assertion is the
[[node:unitary_shimura.compact_rotation_generation|generation theorem for the compact curves]].
In the fixed-subgroup setting, the normalized root generators span the
fixed Lie subalgebra. The image of the subgroup differential is this
subalgebra, so injectivity transfers the span to the Lie algebra of the
fixed subgroup.
The character assertion follows from the universal property of the
quotient by the kernel. \(\square\)

**Corollary.** Let $q:K\to C$ be a surjective group homomorphism with
$C$ abelian. Every finite-dimensional irreducible complex representation
of $K$ that is trivial on $\ker q$ has dimension one and is the pullback
of a unique character of $C$.

**Proof.** The action descends to $C$ by the universal property of the
quotient. Every action operator commutes with the representation, so
it is scalar by Schur's lemma. Every line is invariant under scalar
operators, and irreducibility gives dimension one. Surjectivity gives
uniqueness of the character. $\square$

**Proposition.** Let $K$ be the compact fixed subgroup of a Cartan
involution on a split reductive real Lie group with a faithful
finite-dimensional representation. Assume the normalized root curves
$\gamma_\alpha$ and the corresponding rank-one homomorphisms
$f_\alpha:\operatorname{SL}_2(\mathbb R)\to G$ are defined. Suppose
$m\in K^\circ$ centralizes every positive diagonal curve of the
$f_\alpha$. Suppose that its adjoint action on the compact root
generators has signs determined by membership of the roots in an
additive subgroup of the split Cartan dual. Then $m$ belongs to the
subgroup generated by the $\gamma_\alpha(\pi)$.

**Proof.** The fixed Lie algebra lies in the derived ideal. The
negative Killing form of that ideal restricts to a positive definite
invariant form on the fixed Lie algebra. Thus $m$ has a logarithm
$X\in\operatorname{Lie}(K)$, and $\operatorname{Ad}(m)X=X$.
The [[node:unitary_shimura.self_centralizing_compact_root_span|compact root centralizer proposition]]
gives a span of fixed compact root generators that is its own
centralizer in $\operatorname{Lie}(K)^{\operatorname{Ad}(m)}$. Compact
adjoint conjugacy in the centralizer of $m$ moves $X$ into that span.
The selected generators commute, so exponentiating expresses $m$ as a
product of the selected rotations. Each selected rotation commutes with
the diagonal curves belonging to the other selected roots. The
[[node:unitary_shimura.compact_rotation_product_periods|diagonal centralization criterion]]
then gives membership in the subgroup generated by the rotations at
$\pi$. $\square$

**Corollary.** For the original group $H$ and compact Cartan $M_H$,
the kernel of $M_H\to H/H^\circ$ is generated by
$\alpha^\vee(-1)$ as $\alpha$ ranges over the roots of the split Cartan.

**Proof.** The inverse image of $K_H$ in the split torus is compact,
since the torus inclusion is closed. Its points have square one.
The original coroot differential identifies the positive diagonal
curves with curves in the split torus, and identifies each rotation
at $\pi$ with $\alpha^\vee(-1)$. Every $m\in M_H\cap H^\circ$
therefore commutes with the positive diagonal curves. The
[[node:unitary_shimura.root_endpoint_and_weyl_comparisons|algebraic root-sign comparison]]
gives the sign condition for the preceding proposition. The kernel
comparison gives $m\in K_H^\circ$, so the preceding proposition
expresses $m$ as a product of coroot endpoints. Conversely, each
endpoint belongs to $M_H$ and lies on a rotation curve from the
identity. Hence each endpoint belongs to $M_H\cap H^\circ$. $\square$

**Proposition (extension of the finite Cartan action).** Let \(G\) be a
topological group and let \(M\subseteq K\subseteq G\) be subgroups.
Suppose that \(M\) meets every connected component of \(G\). Let
\(\delta\) be a complex representation of \(M\) on a vector space \(V\),
trivial on \(M\cap G^0\). There is a representation \(\mu\) of
\(K\) on the same vector space such that
\[
\mu|_M=\delta,\qquad \mu|_{K\cap G^0}=1.
\]

**Proof.** The map \(M\to G/G^0\) is surjective. Its kernel is
\(M\cap G^0\), on which \(\delta\) is trivial. The quotient universal
property therefore gives a representation of \(G/G^0\) whose pullback
to \(M\) is \(\delta\). Pulling the same representation back along
\(K\to G/G^0\) gives \(\mu\), with both asserted identities.
\(\square\)

**Proposition (Cartan factors of a split torus).** Let \(\mathbf T\)
be a split real algebraic torus. Put \(T=\mathbf T(\mathbb R)\),
let \(T^0\) be its identity component, and put
\[
M=\{t\in T:t^2=1\}.
\]
Every \(t\in T\) has a unique factorization \(t=m(t)a(t)\), with
\(m(t)\in M\) and \(a(t)\in T^0\). The maps
\(m:T\to M\) and \(a:T\to T^0\) are continuous group
homomorphisms. Moreover, \(m|_{T^0}=1\) and \(m|_M\) is the
identity.

**Proof.** By the
[[node:tori.split_torus_scheme|real-point properties of a split torus]],
there is a continuous homomorphism \(c:(\mathbb R,+)\to T\) with
\(c(1)=t^2\). Set \(a=c(1/2)\) and \(m=ta^{-1}\).
The curve \(c\) lies in \(T^0\), and \(a^2=t^2\), so
\(m^2=1\). This proves existence.

Suppose \(t=ma=nb\), with \(m,n\in M\) and
\(a,b\in T^0\). Since \(T\) is abelian, \(a^2=b^2=t^2\).
Thus \(ab^{-1}\in T^0\) has square one. The
[[node:tori.split_torus_scheme|absence of nontrivial elements of order two in \(T^0\)]]
gives \(a=b\), and then \(m=n\). Uniqueness applied to products
proves that both factor maps are homomorphisms and gives their stated
restrictions. The subgroup \(T^0\) is open, since \(T\) is a Lie
group. The homomorphism \(m\) is constant on each coset of \(T^0\),
so it is continuous. Finally, \(a(t)=m(t)^{-1}t\) is continuous.
\(\square\)

**Proposition (split logarithm).** Retain \(T\), \(M\), and the
factor maps of the preceding proposition. Put
\(\mathfrak t=\operatorname{Lie}(T)\). The exponential map is a
bijective homomorphism
\[
\exp:(\mathfrak t,+)\longrightarrow T^0.
\]
There is a smooth map \(\ell:T\to\mathfrak t\) such that
\[
\ell(st)=\ell(s)+\ell(t),\qquad
t=m(t)\exp\ell(t)\quad(s,t\in T),\qquad
\ell|_M=0.
\]

**Proof.** The Lie group \(T\) is abelian. For
\(X,Y\in\mathfrak t\), the curve
\(s\mapsto\exp(sX)\exp(sY)\) is a one-parameter subgroup with
tangent vector \(X+Y\). Uniqueness of a one-parameter subgroup with
prescribed tangent vector gives
\(\exp(X+Y)=\exp(X)\exp(Y)\).

Suppose \(\exp X=1\). The element \(\exp(X/2)\) belongs to
\(T^0\) and has square one, so it is one. Repetition gives
\(\exp(2^{-n}X)=1\) for every integer \(n\geq0\). The
exponential is injective on a neighborhood of zero, and
\(2^{-n}X\to0\). Hence \(2^{-n}X=0\) for some \(n\), so
\(X=0\). The homomorphism property now gives injectivity.

The exponential image is contained in \(T^0\). Conversely, every
element of \(T^0\) is a square in \(T\), and every such square
lies on a continuous one-parameter subgroup of the original torus.
These are the
[[node:tori.split_torus_scheme|real-point properties of a split torus]].
A continuous one-parameter subgroup of a finite-dimensional Lie group
is smooth and is the exponential of its tangent vector. This gives
surjectivity. Define \(\ell(t)\) by
\(\exp\ell(t)=a(t)\). Injectivity proves additivity. The local
smooth inverse of the exponential agrees with \(\ell\) near the
identity, because \(a(t)=t\) there. For a fixed \(s\in T\),
the equality \(\ell(t)=\ell(s)+\ell(s^{-1}t)\) proves smoothness
near \(s\). The factorization follows from the preceding
proposition, and \(a|_M=1\) gives \(\ell|_M=0\).
\(\square\)

**Corollary.** Let \(G\) be the real points of an affine real
algebraic group, let \(\theta\) be an algebraic involution with
compact fixed subgroup \(K\), and let \(B\leq G\). Suppose that
\(B\cap\theta(B)\) is the real-point subgroup of an original
closed split torus \(\mathbf T\leq\mathbf G\). Put
\(M_G=K\cap\mathbf T(\mathbb R)\), and let
\(j:T\hookrightarrow G\) be the original inclusion. There are a
continuous homomorphism \(m_G:T\to M_G\) and a smooth additive
map \(\ell:T\to\operatorname{Lie}(T)\) such that
\[
j(t)=m_G(t)j(\exp\ell(t))\qquad(t\in T).
\]
If \(j(t)\in G^0\), then \(m_G(t)\in M_G\cap G^0\).

**Proof.** The
[[node:unitary_shimura.algebraic_cartan_lie_comparison|Cartan involution theorem]]
gives inversion on the original split torus. Consequently
\(j^{-1}(M_G)=M\). Apply the preceding
proposition and compose the finite projection with \(j\). The
inclusion \(j\) maps \(T^0\) into \(G^0\), so
\(j(\exp\ell(t))\in G^0\). If \(j(t)\in G^0\), the equality
\(m_G(t)=j(t)j(\exp\ell(t))^{-1}\) proves the assertion.
\(\square\)

**Definition.** Let \(\mathbf G\) be an affine real algebraic group,
let \(\rho:\mathbf G\hookrightarrow\mathrm{GL}_{n,\mathbb R}\) be a
closed immersion, and let \(c:\mathbb G_m\to\mathbf G\) be a
cocharacter. Choose integers \(w_1,\ldots,w_n\) such that
\[
\rho(c(u))=\operatorname{diag}(u^{w_1},\ldots,u^{w_n})
\qquad(u\in\mathbb R^\times).
\]
The associated
[[node:unitary_shimura.cocharacter_conjugation|cocharacter filtration subgroup]]
\(\mathbf Q\leq\mathbf G\) is the closed subgroup whose points over
each commutative real algebra \(A\) satisfy
\[
\mathbf Q(A)=\{g\in\mathbf G(A):\rho_A(g)_{ij}=0
                 \text{ whenever }w_i<w_j\},
\]
where \(\rho_A\) is the homomorphism induced by \(\rho\) on
\(A\)-points. An algebraic homomorphism
\(r:\mathbf Q\to\mathbf Q\) is the **specialization** if, for
every such \(A\) and every \(g\in\mathbf Q(A)\),
\[
\rho_A(r_A(g))_{ij}=
\begin{cases}
\rho_A(g)_{ij},&w_i=w_j,\\
0,&w_i\ne w_j.
\end{cases}
\]

**Proposition (specialization and the identity component).** With the
preceding notation, there exists an algebraic specialization \(r\)
with \(r^2=r\). For every idempotent specialization and every
\(g\in\mathbf Q(\mathbb R)\),
\[
g\in\mathbf G(\mathbb R)^0
\quad\Longleftrightarrow\quad
r(g)\in\mathbf G(\mathbb R)^0.
\]

**Proof.** Existence and idempotence follow from the
[[node:unitary_shimura.cocharacter_conjugation|algebraic specialization theorem]].
Let \(\mathbf U=\ker r\). The same theorem makes \(\mathbf U\)
a smooth unipotent algebraic group. Its real points are simply
connected, by the
[[node:unitary_shimura.cocharacter_conjugation|exponential theorem for real unipotent groups]],
and hence connected. The inclusion into \(\mathbf G(\mathbb R)\)
therefore maps \(\mathbf U(\mathbb R)\) into
\(\mathbf G(\mathbb R)^0\).

For \(g\in\mathbf Q(\mathbb R)\), idempotence gives
\[
r\bigl(g\,r(g)^{-1}\bigr)=r(g)\,r^2(g)^{-1}=1.
\]
Thus \(g\,r(g)^{-1}\in\mathbf G(\mathbb R)^0\). Multiplying by
this element or its inverse proves the equivalence. \(\square\)

**Proposition (Cartan maps on the inducing subgroup).** Retain the
cocharacter filtration subgroup \(\mathbf Q\leq\mathbf G\) of the
preceding definition, and suppose that \(\mathbf Q\) is smooth. Put
\(G=\mathbf G(\mathbb R)\) and \(B=\mathbf Q(\mathbb R)\), viewed
as the original real-point subgroup of \(G\). Let \(\theta\) be an
algebraic involution with compact real fixed subgroup \(K\). Suppose
that \(B\cap\theta(B)\) is the real-point subgroup \(T\) of a
closed split torus \(\mathbf T\leq\mathbf G\). Put
\(M=K\cap T\) and \(\mathfrak t=\operatorname{Lie}(T)\).

Suppose that algebraic homomorphisms
\(s:\mathbf T\to\mathbf Q\) and \(p:\mathbf Q\to\mathbf T\)
satisfy \(p\circ s=\operatorname{id}_{\mathbf T}\), that \(s\)
is the original inclusion into \(\mathbf G\), and that
\(r=s\circ p\) is the algebraic specialization. Then there exist
a continuous homomorphism \(m_B:B\to M\) and a smooth
map \(\ell_B:B\to\mathfrak t\) satisfying, for all \(b,b'\in B\),
\[
p(b)=m_B(b)\exp\ell_B(b),\qquad
\ell_B(bb')=\ell_B(b)+\ell_B(b').
\]
For every \(b\in B\cap G^0\), one has
\(m_B(b)\in M\cap G^0\).

**Proof.** The closed immersion identifies the real points of
\(\mathbf Q\) homeomorphically with the original subgroup \(B\).
Both groups carry their natural finite-dimensional real Lie
structures. The inverse group isomorphism is smooth by automatic
smoothness of continuous homomorphisms. The same conclusion holds
for any finite-dimensional real Lie structure on \(B\) inducing
its original topology.

Let \(m_T\) and \(\ell_T\) be the original torus maps of the
split logarithm proposition. On the actual subgroup \(B\), define
\[
m_B=m_T\circ p,\qquad \ell_B=\ell_T\circ p.
\]
The algebraic projection \(p\) is smooth on real points, so these
maps have the asserted continuity, smoothness, and homomorphism
properties. The torus factorization gives their product identity.
If \(b\in B\cap G^0\), the preceding proposition gives
\(s(p(b))=r(b)\in G^0\). The component assertion for the original
torus then gives \(m_T(p(b))\in M\cap G^0\), as required.
\(\square\)

**Corollary.** Under the hypotheses of the preceding proposition,
let \(\delta:M\to\mathbb C^\times\) be a character satisfying
\(\delta|_{M\cap G^0}=1\). For every \(b\in B\cap G^0\),
\[
\delta(m_B(b))=1.
\]
Consequently, for every real-linear functional
\(\lambda:\mathfrak t\to\mathbb C\), the character
\[
b\longmapsto\delta(m_B(b))\exp\bigl(\lambda(\ell_B(b))\bigr)
\]
restricts on \(B\cap G^0\) to
\(b\mapsto\exp(\lambda(\ell_B(b)))\).

**Proof.** The proposition places \(m_B(b)\) in \(M\cap G^0\).
Apply the assumed restriction of \(\delta\), then substitute the
result in the displayed character. \(\square\)

**Definition.** A homomorphism \(m:B\to M\) is a **retraction** of a
specified homomorphism \(i:M\to B\) if
\(m\circ i=\operatorname{id}_M\). When \(M\leq B\) and \(i\) is
the inclusion, this means \(m|_M=\operatorname{id}_M\).

**Lemma (retraction from the torus factorization).** Let \(T\) be
the real points of a split real algebraic torus, and let \(T^0\) be
its identity component. Let \(G\) be a group, and let
\(j:T\hookrightarrow G\) be an injective
group homomorphism. Let \(M\leq G\) satisfy \(M\subseteq j(T)\)
and \(x^2=1\) for every \(x\in M\). Let \(B\) be a group and let
\(p:B\to T\), \(i:M\to B\), and \(m:B\to M\) be homomorphisms.
Suppose that \(j(p(i(x)))=x\) for every \(x\in M\). If a map
\(a:B\to T^0\) satisfies
\[
m(b)j(a(b))=j(p(b))\qquad(b\in B),
\]
then \(m\circ i=\operatorname{id}_M\).

**Proof.** Fix \(x\in M\). The factorization gives
\[
j(a(i(x)))=m(i(x))^{-1}x.
\]
The group \(j(T)\) is abelian, and both factors on the right have
square one. Thus \(j(a(i(x)))^2=1\). Injectivity gives
\(a(i(x))^2=1\). Since \(a(i(x))\in T^0\), the split-torus
two-torsion criterion gives \(a(i(x))=1\). The factorization now
gives \(m(i(x))=x\). \(\square\)

**Lemma (the kernel and the ambient identity component).** Let \(G\)
be a topological group, let \(B,M\leq G\), and let \(T\) be the
real points of a split real torus, with identity component \(T^0\).
Let \(j:T\to G\) be a continuous
homomorphism, let \(p:B\to T\) and \(m:B\to M\) be homomorphisms,
and suppose that a map \(a:B\to T^0\) satisfies
\(m(b)j(a(b))=j(p(b))\) for every \(b\in B\). Suppose also that
\[
b\in G^0\quad\Longleftrightarrow\quad j(p(b))\in G^0
\qquad(b\in B).
\]
Then \(\ker m\subseteq G^0\), with the kernel viewed as a subgroup
of the original ambient group.

**Proof.** If \(m(b)=1\), then \(j(p(b))=j(a(b))\). Continuity
maps \(T^0\) into \(G^0\), so \(j(p(b))\in G^0\). The assumed
component equivalence gives \(b\in G^0\). \(\square\)

**Proposition (smooth global factors).** Let \(G\) be a real Lie
group and let \(B,K\leq G\) carry real Lie group structures with
their inherited topologies and smooth inclusions. Suppose that
\(B\) is closed, that \(K\) is compact and meets every connected
component of \(G\), and that \(M=B\cap K\) is discrete. Let
\(m:B\to M\) be a continuous homomorphism satisfying
\(m|_M=\operatorname{id}_M\). Write
\(\mathfrak b=\operatorname{Lie}(B)\),
\(\mathfrak k=\operatorname{Lie}(K)\), and
\(\mathfrak g=\operatorname{Lie}(G)\). Suppose that the sum of the
inclusion differentials is a linear isomorphism
\[
\mathfrak b\oplus\mathfrak k\longrightarrow\mathfrak g,
\qquad (X,Y)\longmapsto d\iota_B(X)+d\iota_K(Y).
\]
There exist smooth maps \(b:G\to B\) and \(k:G\to K\) such that
\[
g=b(g)k(g),\qquad m(b(g))=1\qquad(g\in G),
\]
and
\[
b(x)=1,\qquad k(x)=x\qquad(x\in K).
\]

**Proof.** Put \(C=\ker m\) as a subgroup of \(B\), and let
\(S\) be its image in the original group \(G\). Since \(M\) is
discrete and \(m\) is continuous, \(C\) is open and closed in
\(B\). Hence \(S\) is closed in \(G\). Give \(C\) the open
subgroup Lie structure and transport it along the original embedding
onto \(S\), with its inherited topology. The natural map
\(S\to B\) is a local diffeomorphism. Its differential at the
identity is therefore invertible, and the inclusion of \(S\) has
the same tangent image as the inclusion of \(B\).

If \(x\in S\cap K\), then \(x\in M\) and \(m(x)=1\).
The retraction identity gives \(x=1\). The sum of the inclusion
differentials for \(S\) and \(K\) remains bijective, since it is
the preceding sum composed with the invertible differential
\(\operatorname{Lie}(S)\to\mathfrak b\) in the first variable.
Apply the
[[node:unitary_shimura.smooth_cover_product_factors|complementary-subgroup theorem]].
Multiplication \(S\times K\to G\) is a global diffeomorphism.
Compose the two components of its smooth inverse with the original
inclusions into \(B\) and \(K\). These are the required maps.
For \(x\in K\), the unique factorization is \(x=1\cdot x\),
which gives the last assertions. \(\square\)

**Corollary (global factors from the original torus projection).**
Retain the groups, inclusions, closedness, compactness, discreteness
of \(M\), component condition, and tangent-sum hypothesis of the preceding proposition.
Let \(T\subseteq G\) be the real-point subgroup of a split real
torus, with its original topology and identity component \(T^0\),
and suppose that \(M\subseteq T\)
and \(x^2=1\) for every \(x\in M\). Let \(s:T\to B\) be the
original inclusion and let \(p:B\to T\) be a homomorphism satisfying
\(p\circ s=\operatorname{id}_T\). Suppose that the continuous
homomorphism \(m:B\to M\) and a map \(a:B\to T^0\) satisfy
\[
p(y)=m(y)a(y),\qquad
y\in G^0\ \Longleftrightarrow\ p(y)\in G^0
\qquad(y\in B).
\]
The preceding smooth maps \(b\) and \(k\) then exist without a
separate retraction hypothesis, and satisfy
\[
b(g)\in G^0,\qquad
k(g)\in G^0\ \Longleftrightarrow\ g\in G^0
\qquad(g\in G).
\]

**Proof.** Since \(s\) is the original inclusion and \(M\subseteq T\),
the identity \(p\circ s=\operatorname{id}_T\) shows that \(p\)
fixes every element of \(M\). The retraction lemma therefore gives
\(m|_M=\operatorname{id}_M\), and the kernel lemma gives
\(\ker m\subseteq G^0\). Apply the proposition. Its normalization
\(m(b(g))=1\) places \(b(g)\) in \(G^0\). The equation
\(g=b(g)k(g)\) now gives the asserted equivalence for \(k(g)\).
\(\square\)

**Theorem (factors on the original geometric Borel).** Let
\(\mathbf G\) be a smooth geometrically connected affine algebraic
group over \(\mathbb R\). Put \(G=\mathbf G(\mathbb R)\) and
\(\mathfrak g=\operatorname{Lie}(G)\), and suppose that the solvable
radical of \(\mathfrak g\) is contained in its center. Let
\(\mathbf B\) be a smooth geometrically connected closed subgroup
whose complexification is a Borel subgroup of \(\mathbf G_{\mathbb C}\).
Let \(\mathbf T\subseteq\mathbf B\) be a closed split torus.
Write \(B,T\subseteq G\) for the original real-point images, and
let \(\mathfrak a\) be the image of the original torus inclusion
differential. Suppose that \(\mathfrak a\) is a Cartan subalgebra
and that its adjoint action on \(\mathfrak g\) is triangularizable
over \(\mathbb R\).

Let \(\Phi\) be the set of nonzero generalized weights of this
adjoint action, and denote the generalized weight space for
\(\alpha\) by \(\mathfrak g_\alpha\). For every
\(\alpha\in\Phi\), suppose that there is a nontrivial smooth
homomorphism \(f_\alpha:\operatorname{SL}_2(\mathbb R)\to G\)
whose differential \(\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)
\to\mathfrak g\) satisfies
\[
\varphi_\alpha(E)\in\mathfrak g_\alpha,
\qquad
\varphi_\alpha(F)\in\mathfrak g_{-\alpha},
\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},
\quad F=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
\]

Let \(\vartheta\) be an algebraic involution of \(\mathbf G\),
let \(\theta\) be its automorphism on \(G\), and put
\(K=\{g\in G:\theta(g)=g\}\). Suppose that \(K\) is compact
and that \(T=B\cap\theta(B)\). Put \(M=T\cap K=B\cap K\).
Give \(B\) any finite-dimensional real Lie-group structure compatible
with its inherited topology. There are an algebraic retraction
\(p:\mathbf B\to\mathbf T\), a continuous homomorphism
\(m:B\to M\), and a smooth additive homomorphism
\(\ell:B\to\operatorname{Lie}(T)\) such that
\[
p(y)=m(y)\exp_T\ell(y)\qquad(y\in B).
\]
Here the displayed identity is viewed in \(G\), using the original
torus inclusion. Moreover,
\[
y\in G^0\ \Longleftrightarrow\ p(y)\in G^0,
\qquad
y\in B\cap G^0\ \Longrightarrow\ m(y)\in M\cap G^0.
\]
The original inclusion \(\iota_B:B\hookrightarrow G\) is smooth.
There exists \(H\in\mathfrak a\) with \(\alpha(H)\ne0\)
for every \(\alpha\in\Phi\), such that
\[
\operatorname{im}(d\iota_B)=\mathfrak a+
\sum_{\substack{\alpha\in\Phi\\\alpha(H)>0}}\mathfrak g_\alpha.
\]

**Proof.** The
[[node:unitary_shimura.borel_cartan_comparison|geometric Borel filtration theorem]]
constructs a regular \(H\), a section of \(\mathbf T\) into
\(\mathbf B\), and the retraction \(p\). It identifies the
original Borel with the ordered cocharacter filtration and identifies
the section followed by \(p\) with the identity of \(\mathbf T\).
The corresponding endomorphism of \(\mathbf B\) is its algebraic
specialization. The Cartan-map proposition above therefore gives
\(m\), \(\ell\), their continuity and smoothness, the product
identity, and the asserted implication for \(m(y)\).

Specialization preserves the ambient identity component in both
directions by the specialization proposition. Its value is the
original torus point \(p(y)\), which gives the displayed equivalence.
The geometric Borel theorem gives the differential-image equality
for the canonical Lie group of real Borel points. The original closed
immersion is a closed embedding on real points. The
[[node:unitary_shimura.smooth_cover_product_factors|comparison for a prescribed compatible subgroup structure]]
therefore proves smoothness of the original inclusion for the prescribed
structure and preserves its differential image. \(\square\)

**Corollary (smooth global factors for the original Borel).**
Retain the algebraic group, torus, Borel, Cartan subalgebra, rank-one
homomorphisms, and involution of the theorem. Suppose, in addition, that
\[
\{z\in\mathbf G(\mathbb C):\vartheta(z)=\overline z\}
\]
is compact. Give \(K\) a finite-dimensional real Lie-group structure
compatible with its inherited topology, and suppose that the prescribed
structures on \(B\) and \(K\) have no boundary. The maps \(m\)
and \(\ell\) in the preceding theorem may be chosen together with
smooth maps \(b:G\to B\) and \(k:G\to K\) so that
\(m|_M=\operatorname{id}_M\) and, for every \(g\in G\),
\[
g=b(g)k(g),\qquad m(b(g))=1,\qquad b(g)\in G^0,
\qquad k(g)\in G^0\ \Longleftrightarrow\ g\in G^0.
\]
For every \(x\in K\), one has \(b(x)=1\) and \(k(x)=x\).

**Proof.** The compact real-form hypothesis supplies compactness of
\(K\) and a point of \(K\) in every connected component of \(G\),
by the
[[node:unitary_shimura.compact_cover_connectedness|compact component theorem]].
The algebraic involution acts by inversion on \(T\). Differentiating
this identity shows that \(d\theta\) is minus the identity on
\(\mathfrak a\). The inclusion of \(K\) is smooth by automatic
smoothness. The positive-root differential image in the theorem and the
[[node:unitary_shimura.smooth_cover_product_factors|original inclusion differential theorem]]
therefore give a bijective tangent sum for the inclusions of \(B\)
and \(K\).

The original compact Cartan \(M\) is finite, and \(x^2=1\)
for every \(x\in M\). Thus \(M\) is discrete. The subgroup
\(B\) is closed because its original algebraic inclusion is closed.
The retraction \(p\), finite projection \(m\), and positive factor
\(\exp_T\ell(y)\) satisfy every hypothesis of the preceding
global-factor corollary. That corollary gives the required maps and all
their stated identities. To retain the retraction identity for these
same maps, let \(x\in M\). The torus projection fixes \(x\)
because its section is the original torus inclusion. Thus
\(x=m(x)\exp_T\ell(x)\). Both \(x\) and \(m(x)\)
have square one in the abelian group \(T\), so
\((\exp_T\ell(x))^2=1\). The identity component of a split real
torus has no nonidentity element of square one. Consequently
\(\exp_T\ell(x)=1\) and \(m(x)=x\). \(\square\)

For a group \(K\) acting by automorphisms on a Lie algebra \(\mathfrak g\),
actions of \(K\) and \(\mathfrak g\) on a complex vector space \(V\) are
compatible if \(k(Xv)=(\operatorname{Ad}(k)X)(kv)\) for all \(k\in K\),
\(X\in\mathfrak g\), and \(v\in V\). The pair is irreducible if \(V\ne0\)
and its only subspaces invariant under both actions are \(0\) and \(V\).
A pair for a real Lie algebra is unitarizable if it admits a positive definite
Hermitian form invariant under the group action and infinitesimally invariant
under the Lie algebra action.

**Proposition.** Let \(H\) be a finite-index subgroup of \(K\). Let
\(V\) carry irreducible compatible actions of \(K\) and a real Lie
algebra \(\mathfrak g\). Suppose that its restriction has a nonzero
equivariant map \(P:V\to W\) into a unitarizable pair of
\((\mathfrak g,H)\)-actions. Then \(V\) is unitarizable.
If \(W\) is supplied as a nonzero equivariant summand, with both
inclusion and projection intertwining the two actions, unitarity
of \(V\) is equivalent to unitarity of \(W\).

**Proof.** Pull the form on \(W\) back through each map
\(v\mapsto P(k^{-1}v)\), and sum over the left cosets \(kH\).
The summands are independent of the representatives by equivariance
and invariance under \(H\). The sum is \(K\)-invariant because left
translation permutes the cosets. Compatibility of the two actions
gives infinitesimal invariance of every summand. A vector has zero
self-pairing for the sum exactly when \(P(k^{-1}v)=0\) for every
\(k\in K\). The intersection of these kernels is invariant under
both actions and is proper because \(P\ne0\). It is therefore zero
by irreducibility. Conversely, pull an invariant positive definite
form on \(V\) back along the inclusion of \(W\). \(\square\)

**Proposition.** Let \(V\) carry irreducible compatible actions of a group \(K\) and a complex Lie algebra \(\mathfrak g\). If \(H\) is a subgroup of finite index in \(K\), then the restriction to \((\mathfrak g,H)\) is a finite direct sum of irreducible pairs of actions.

**Proof.** When \(H\) is normal, let \(A\) be the complex subalgebra of \(\operatorname{End}_{\mathbb C}(V)\) generated by the restricted actions. Conjugation by \(K\) preserves \(A\). For a nonzero vector \(v\), the \(A\)-span of its \(K\)-orbit is \(V\) by irreducibility. For representatives \(k_i\) of the cosets \(k_iH\), this span is generated over \(A\) by the \(k_i v\), since \(k_i h v=(k_i h k_i^{-1})k_i v\) for \(h\in H\). In particular \(V\) is finitely generated over \(A\), so it has a maximal proper \(A\)-submodule \(P\). Its translates are maximal proper \(A\)-submodules, indexed by a finite coset space. Their intersection is zero by irreducibility under the full pair of actions. Thus \(V\) embeds into the finite product of the simple quotients by these translates and is semisimple over \(A\).

For arbitrary \(H\), apply this argument to its normal core \(N=\bigcap_{k\in K}kHk^{-1}\), which has finite index. Any \((\mathfrak g,H)\)-invariant subspace admits a \((\mathfrak g,N)\)-equivariant projection onto it. Averaging the conjugates of the projection over \(H/N\) gives a \((\mathfrak g,H)\)-equivariant projection onto the same subspace. Thus the restriction to \(H\) is semisimple. It is finitely generated over the algebra of the restricted actions, because the corresponding algebra for \(N\) is contained in it. The decomposition therefore has finitely many summands. \(\square\)

**Corollary.** Suppose \(H\) is normal in \(K\) and \(\dim_{\mathbb C}V^H=1\), where \(V^H\) is the space of vectors fixed by \(H\). Then the restriction to \((\mathfrak g,H)\) is irreducible.

**Proof.** Write \(A\) for the algebra of the restricted actions, and choose \(0\ne v\in V^H\). Since \(K\) preserves the line \(V^H\) and normalizes \(A\), it preserves \(Av\). Irreducibility gives \(Av=V\). Let \(P\) be an \(A\)-submodule. By semisimplicity write \(V=P\oplus Q\) with \(Q\) an \(A\)-submodule. The projection onto \(P\) is \(H\)-equivariant, so it sends \(v\) to a scalar multiple of \(v\). If the scalar is zero, then \(v\in Q\), hence \(Q=V\) and \(P=0\). Otherwise \(v\in P\), hence \(P=V\). \(\square\)

**Corollary.** Suppose the complex Lie algebra in the preceding proposition is the complexification of a real Lie algebra and the action of \(K\) preserves this real Lie algebra. Then \(V\) is unitarizable if and only if any given nonzero invariant subspace of its finite-index restriction is unitarizable for the restricted group and real Lie algebra actions.

**Proof.** A complex subspace invariant under the real Lie algebra action is invariant under its complexification. Semisimplicity therefore furnishes an equivariant projection onto the given subspace. The unitarity equivalence follows from the invariant form construction above. \(\square\)

**Proposition.** Pullback along a surjective homomorphism of the groups preserves and reflects unitarizability when the two real Lie algebra actions are identified.

**Proof.** A form is invariant under the pullback group action precisely when it is invariant under the original action, by surjectivity. The infinitesimal invariance condition is the same for the two actions. \(\square\)

**Proposition (surjective pullback of equivariant functions).** Let
\(p:E\to G\) be a surjective group homomorphism, let \(B\subseteq G\)
be a subgroup, and let \(\sigma\) be a complex representation of
\(B\) on \(V\). Write
\[
\mathcal F(G,B,\sigma)=
\{f:G\to V:f(bg)=\sigma(b)f(g)\text{ for all }b\in B,
\ g\in G\}.
\]
Give this space the action by right translation. Put
\(\widehat B=p^{-1}(B)\) and
\(\widehat\sigma=\sigma\circ(p|_{\widehat B})\).
Then pullback \(f\mapsto f\circ p\) is an \(E\)-equivariant
complex-linear isomorphism
\[
p^*\mathcal F(G,B,\sigma)
\simeq\mathcal F(E,\widehat B,\widehat\sigma).
\]

**Proof.** Pullback preserves the defining covariance relation and
intertwines right translation. It is injective by surjectivity of \(p\).
If \(u\) belongs to the target and \(p(x)=p(y)\), then
\(xy^{-1}\in\ker p\subseteq\widehat B\), and
\[
u(x)=\widehat\sigma(xy^{-1})u(y)=u(y).
\]
Thus \(u\) descends uniquely to a function \(f:G\to V\).
For \(b\in B\), choose a preimage \(\widehat b\in\widehat B\),
and for \(g\in G\), choose a preimage \(x\in E\). Then
\[
f(bg)=u(\widehat b x)=\widehat\sigma(\widehat b)u(x)
=\sigma(b)f(g).
\]
Hence \(f\) lies in the original equivariant-function space and pulls
back to \(u\). This proves surjectivity and the assertion. \(\square\)

**Corollary (smooth equivariant functions under a covering).** Retain
\(p,E,G,B,V,\sigma\) and the equivariant-function spaces of the preceding
proposition. Suppose \(E\) and \(G\) are real Lie groups, \(V\) is
a complex normed vector space with its real normed structure, and \(p\)
is a surjective smooth local diffeomorphism. Then the same pullback
isomorphism identifies the smooth equivariant functions on \(G\) with
the smooth equivariant functions on \(E\).

**Proof.** Composition with \(p\) preserves smoothness. Conversely,
let \(f\) be a function on \(G\) whose pullback is smooth. Given
\(g\in G\), choose \(x\in E\) with \(p(x)=g\), and choose a
smooth local inverse \(s\) of \(p\) near \(g\). On its domain,
\[
f=(f\circ p)\circ s.
\]
The right side is smooth, so \(f\) is smooth near every point of
\(G\). Apply this observation to the inverse of the preceding
surjective pullback isomorphism. \(\square\)

**Corollary (finite vectors under surjective pullback).** Retain the
notation of the surjective equivariant-function proposition, let
\(K\subseteq G\) be a subgroup, and put \(\widehat K=p^{-1}(K)\).
A vector is \(K\)-finite if the complex linear span of its \(K\)-orbit
is finite-dimensional. Then \(f\) is \(K\)-finite if and only if
\(f\circ p\) is \(\widehat K\)-finite.

**Proof.** The map \(\widehat K\to K\) is surjective. The equivariant
pullback isomorphism therefore carries the linear span of the \(K\)-orbit
of \(f\) onto the linear span of the \(\widehat K\)-orbit of
\(f\circ p\). These two vector spaces have the same dimension. The
finite-vector conditions are consequently equivalent. \(\square\)

**Corollary (smooth finite induced representations under a covering).**
Retain the notation of the preceding two corollaries. Suppose the inducing
space \(V\) is finite-dimensional. Then the same literal pullback
\(f\mapsto f\circ p\) gives an equivalence of the smooth finite
induced representations, with \(K\) acting on the original group and
\(\widehat K=p^{-1}(K)\) acting on the covering group.
The source action is pulled back along \(\widehat K\to K\).

**Proof.** Smoothness is equivalent by the smooth descent corollary, and
finite vectors are equivalent by the finite-vector corollary. Therefore
the original equivariant-function isomorphism restricts to a linear
isomorphism of the two prescribed subspaces. Its intertwining identity
restricts to the same subspaces, and its value at \(x\in E\) remains
\(f(p(x))\). This proves the assertion. \(\square\)

**Corollary (differentiation of the original induced pullback).**
Retain the hypotheses of the smooth finite induced comparison. Write
\(dp:\operatorname{Lie}(E)\to\operatorname{Lie}(G)\) for the actual
differential of \(p\) at the identity. If \(T(f)=f\circ p\) is the
proved equivalence and \(d\pi_G,d\pi_E\) are the complexified
differentials of right translation, then
\[
T\bigl(d\pi_G((\operatorname{id}_{\mathbb C}\otimes dp)X)f\bigr)
=d\pi_E(X)T(f)
\]
for every \(X\in\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(E)\)
and every original smooth finite induced function \(f\).

**Proof.** For a real tangent vector \(X\), the homomorphism identity
\(p(xt)=p(x)p(t)\) identifies the right-translation function of
\(f\circ p\) with the right-translation function of \(f\) composed
with \(p\). The manifold chain rule at the identity therefore gives
\[
d\pi_E(X)(f\circ p)(x)=d\pi_G(dp(X))f(p(x)).
\]
The actual pullback formula for \(T\) proves the required equality for
real tangent vectors. Complex linearity proves the formula for pure
tensors, and additivity proves it for every element of the complexified
Lie algebra. All equalities take place in the already proved original
smooth finite induced spaces. \(\square\)

**Lemma (centralizers and a finite kernel).** Let \(E\) be a Hausdorff
topological group, let \(p:E\to G\) be a group homomorphism with finite
kernel, and let \(A\subseteq E\) be a connected subgroup with its
induced topology. Then
\[
p^{-1}\bigl(Z_G(p(A))\bigr)=Z_E(A),
\]
where \(Z_H(S)=\{h\in H:hs=sh\text{ for all }s\in S\}\)
denotes the centralizer of a subset \(S\) in a group \(H\).

**Proof.** The inclusion from right to left follows by applying \(p\)
to the commutation identities. Conversely, suppose \(p(x)\) centralizes
\(p(A)\). The function
\[
A\longrightarrow\ker p,\qquad a\longmapsto axa^{-1}x^{-1}
\]
is well defined and continuous. The finite subgroup \(\ker p\) is
discrete, since \(E\) is Hausdorff. Connectedness of \(A\) makes
the function constant. Its value at the identity is the identity, so
\(ax=xa\) for every \(a\in A\). Thus \(x\in Z_E(A)\), proving
the reverse inclusion. \(\square\)

**Proposition (the actual covering differential).** Let
\(p:\widehat G\to G\) be a smooth homomorphism of real Lie groups
on complete normed real model spaces, and suppose \(p\) is a local
diffeomorphism. Its actual differential at the identity is an isomorphism
of real Lie algebras
\[
dp:\operatorname{Lie}(\widehat G)\xrightarrow{\sim}\operatorname{Lie}(G).
\]
Its complexification is an isomorphism of complex Lie algebras and satisfies
\[
(dp)_{\mathbb C}(z\otimes X)=z\otimes dp(X)
\qquad(z\in\mathbb C,\ X\in\operatorname{Lie}(\widehat G)).
\]

**Proof.** The differential of a local diffeomorphism at the identity is
a continuous linear equivalence, with inverse given by the differential
of a local inverse. The differential of a smooth group homomorphism
preserves Lie brackets. These two facts give the asserted real Lie
equivalence. Extending this linear equivalence and its inverse by scalars
gives mutually inverse complex linear maps. The extended bracket identity
holds on pure tensors, and hence on the entire tensor product by
bilinearity. The displayed formula is the scalar-extension formula for
the original differential. \(\square\)

**Proposition.** Let \(G\) be a topological group and let
\(M\subseteq B\) be subgroups of \(G\). Suppose that \(M\)
meets every connected component of \(G\). Then \(G=BG^\circ\),
where \(G^\circ\) denotes the identity component of \(G\).

**Proof.** The identity component is a normal subgroup. The map
\(M\to G/G^\circ\) is surjective because \(M\) meets every
component. Given \(g\in G\), choose \(m\in M\) with the same
image as \(g\) in this quotient. Then \(m^{-1}g\in G^\circ\),
and \(g=m(m^{-1}g)\) is the required product, since \(m\in B\).
\(\square\)

On an inducing subgroup on which the restricted finite Cartan action is trivial, the normalized inducing action is the scalar exponential factor times the identity. The split logarithm restricts by composition with the inclusion, so the formula retains the original parameter and the same half-sum of positive roots.

**Lemma (complexification of the inclusion).** Let \(G\) be a real
Lie group, let \(S\leq G\) be an open subgroup with the restricted
Lie group structure, and let \(\iota:S\hookrightarrow G\) be the
original inclusion. Put \(\mathfrak s=\operatorname{Lie}(S)\) and
\(\mathfrak g=\operatorname{Lie}(G)\). The differential
\(d\iota:\mathfrak s\to\mathfrak g\) is an isomorphism of real
Lie algebras. Its complexification
\[
e:\mathbb C\otimes_{\mathbb R}\mathfrak s
  \longrightarrow\mathbb C\otimes_{\mathbb R}\mathfrak g,
\qquad e(z\otimes X)=z\otimes d\iota(X),
\]
is an isomorphism of complex Lie algebras.

**Proof.** The inclusion is a local diffeomorphism, so its
differential at the identity is bijective. Differentiation of a
smooth group homomorphism preserves Lie brackets. Thus \(d\iota\)
is an isomorphism of real Lie algebras. Extension of scalars sends
its underlying linear isomorphism to a complex-linear isomorphism.
For \(z,w\in\mathbb C\) and \(X,Y\in\mathfrak s\), one has
\[
e([z\otimes X,w\otimes Y])
 =zw\otimes d\iota([X,Y])
 =zw\otimes[d\iota(X),d\iota(Y)]
 =[e(z\otimes X),e(w\otimes Y)].
\]
Bilinearity and the fact that pure tensors span the tensor product
give preservation of every bracket. \(\square\)

**Proposition.** Let \(G\) be a real Lie group, let \(S\) be an open subgroup, and let \(B,K\) be subgroups of \(G\) with \(K\) compact. Suppose \(G=BS\). For a finite-dimensional complex representation \(\sigma\) of \(B\), restriction identifies the smooth \(K\)-finite functions on \(G\) satisfying \(f(bg)=\sigma(b)f(g)\) with the smooth \(K\cap S\)-finite functions on \(S\) satisfying the corresponding equivariance for \(\sigma|_{B\cap S}\). This identification preserves the action of \(K\cap S\) and the complexified Lie algebra actions under \(\operatorname{Lie}(S)\simeq\operatorname{Lie}(G)\). If \(\sigma\) is the normalized inducing action attached to a finite Cartan character that is trivial on the Cartan image of \(B\cap S\), the latter space is the spherical principal series at the same parameter.

**Proof.** The inverse to restriction extends a function \(u\) on \(S\) by \(f(bs)=\sigma(b)u(s)\). If \(bs=b's'\), then \(b^{-1}b'=ss'^{-1}\in B\cap S\), and equivariance makes the formula independent of the factorization. The formula on each open translate \(bS\) is smooth because it is the composition of inverse translation, \(u\), and the fixed linear map \(\sigma(b)\). Since \(K\cap S\) is open in the compact group \(K\), it has finite index. The span of the finitely many translates of a finite-dimensional \((K\cap S)\)-invariant space is a finite-dimensional \(K\)-invariant space, so the finite-vector conditions agree. Restriction commutes with right translation by \(K\cap S\). The chain rule for right translation along the inclusion \(S\hookrightarrow G\) gives the Lie algebra identity. The differential of the inclusion is invertible because \(S\) is open. The preceding comparison of inducing actions gives the last assertion. \(\square\)

**Corollary (the ambient complex Lie algebra action).** Retain the
hypotheses of the preceding proposition. Suppose that \(\sigma\)
is the normalized inducing action attached to a finite Cartan
character whose restriction to the Cartan image of \(B\cap S\)
is trivial. Write \(P\) for the original normalized principal
series and \(P_0\) for the resulting spherical principal series on
\(S\). Let \(d\pi\) and \(d\pi_0\) be their complexified
differentiated right-translation actions. With \(e\) as in the
lemma, define the action of
\(\mathfrak g_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak g\)
on \(P_0\) by
\[
\tau(Z)=d\pi_0(e^{-1}Z)\qquad(Z\in\mathfrak g_{\mathbb C}).
\]
The restriction isomorphism \(R:P\to P_0\) intertwines the
\(K\cap S\)-actions and satisfies
\[
R(d\pi(Z)f)=\tau(Z)R(f)
\qquad(Z\in\mathfrak g_{\mathbb C},\ f\in P).
\]
The inducing parameter and the half-sum of positive roots are the
original ones.

**Proof.** Composition with the Lie algebra isomorphism \(e^{-1}\)
makes \(\tau\) a Lie algebra action. The differentiated restriction
identity in the proposition gives
\[
R(d\pi(eX)f)=d\pi_0(X)R(f)
\qquad
(X\in\mathbb C\otimes_{\mathbb R}\mathfrak s,\ f\in P).
\]
Substitute \(X=e^{-1}Z\). The compact group identity and the
comparison of the normalized inducing characters are those of
the proposition. \(\square\)

**Proposition (construction of the original split-linear root data).**
Let \(\mathbf G\) be a smooth geometrically connected affine algebraic group over
\(\mathbb R\), let \(\mathbf T\) be a geometric maximal torus split
over \(\mathbb R\), and let \(\vartheta\) be an algebraic involution
whose associated real form over \(\mathbb C\) is compact. Put
\(G=\mathbf G(\mathbb R)\), let \(\theta\) be the induced real group
involution, and put \(K=G^\theta\). Suppose the original real Borel
subgroup \(B\) satisfies
\(B\cap\theta(B)=\mathbf T(\mathbb R)\).
Then the original compact subgroup has a compatible finite-dimensional
Lie structure. The original torus differential identifies
\(\operatorname{Lie}(\mathbf T(\mathbb R))\) with a split Cartan
subalgebra \(\mathfrak a\) of \(\operatorname{Lie}(G)\). There exist
an algebraic root character \(\chi_\alpha\), its algebraic coroot
\(c_\alpha\), a normalized nonzero homomorphism
\(\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\operatorname{Lie}(G)\),
its smooth integration \(\Phi_\alpha:\operatorname{SL}_2(\mathbb R)\to G\),
and an original subgroup-valued normalized rotation
\(\gamma_\alpha:\mathbb R\to K\), for every Lie root \(\alpha\),
with the original character differential, coroot differential and Cartan
intertwining identities. The characters \(\chi_\alpha\) exhaust all
nonzero algebraic adjoint weights. All rotations use the same constructed
compact Lie structure. The Cartan involution negates \(\mathfrak a\),
and \(\mathfrak a\) is abelian.

**Proof.** Construct the Lie structure on the original algebraic fixed
subgroup and its compactness from the compact real form. This construction
does not require a root. The split Cartan comparison constructs the
torus differential equivalence, the Cartan and its triangularization,
and the bijection of original algebraic root characters with Lie roots.
Choose \(\chi_\alpha\) through that bijection. The algebraic coroot
comparison supplies its unique original coroot \(c_\alpha\). Apply
the normalized algebraic root homomorphism theorem and its smooth
integration theorem to obtain \(\varphi_\alpha\) and \(\Phi_\alpha\).
Their character differential identities give the actual simultaneous
root eigenspace condition in the chosen Cartan. Their diagonal values are
the differentials of the original coroots, hence belong to that Cartan.
Negative-transpose intertwining fixes the compact generator under the
Cartan differential. The fixed-subgroup differential theorem therefore
places that generator in the image of the original compact inclusion.
The normalized-rotation existence theorem constructs \(\gamma_\alpha\)
on the same compact subgroup and chart for every \(\alpha\).

The root-character bijection proves exhaustion and the required character
differential formula. Finally, for \(X,Y\in\mathfrak a\), bracket
preservation and negation on \(\mathfrak a\) give both
\(d\theta[X,Y]=[X,Y]\) and \(d\theta[X,Y]=-[X,Y]\). Thus
\(2[X,Y]=0\), so \([X,Y]=0\) over \(\mathbb R\). This proves
commutativity without discarding any central direction. \(\square\)

**Corollary (application of the original constructions).** Retain the
original split-linear hypotheses of the preceding proposition. Suppose the
original algebraic Borel is closed and contains the original split torus.
Then there are compatible Lie structures on the original compact and Borel point-image subgroups, and
the original finite Cartan projection and smooth split logarithm, such
that every original character excluding the value \(-1\) at the original
coroot endpoints has a compact extension chosen once for all parameters.
For each parameter, restriction identifies its principal series and
distinguished constituent with the spherical series and constituent on
the actual identity component. The literal complementary-series sets are
equal, with the same logarithm, parameter and positive-root half-sum.

**Proof.** The preceding construction supplies the compact Lie structure,
Cartan, original torus differential, algebraic roots and coroots,
normalized homomorphisms, integrations and rotations. The smooth closed
subgroup theorem supplies the compatible Lie structure on the original
Borel point-image subgroup; smoothness and geometric connectedness follow
from the geometric Borel hypothesis by the regularity theorem. Apply the
original coroot-character principal-series restriction theorem to these constructed data. This gives
the actual coroot endpoints, the finite projection, the logarithm and the
compact extension uniformly in all parameters. Apply the established
canonical complementary-series comparison to this same family. Its
restricted finite projection is fixed once for all parameters and has the
prescribed original ambient values. This proves the asserted literal
set equality. Neither a root family nor a subgroup Lie structure remains
an input, and no nondegeneracy assumption on the ambient Killing form is
introduced. \(\square\)

**Corollary (the original geometric Borel hypotheses).** In the preceding
corollary, closedness of the original Borel inclusion follows from its
geometric Borel hypothesis. Thus the conclusions hold without an additional
closedness premise, with the same original families and uniformly in all
parameters.

**Proof.** Apply the closedness theorem for the original geometric Borel
to obtain the closed inclusion. The original split-linear construction
and restriction theorem then gives the entire conclusion. \(\square\)

**Proposition (spherical subquotients under surjective comparisons).**
Let \(K\) be a compact Lie group and let \(\mathfrak g\) be a complex
Lie algebra. Let \(V\) carry actions \(\rho\) of \(K\) and \(\sigma\)
of \(\mathfrak g\), with \(\rho\) smooth locally finite and
\(\dim_{\mathbb C}V^K=1\). Let \(q:K\to K'\) and
\(t:\mathfrak g\to\mathfrak h\) be surjective homomorphisms of groups
and complex Lie algebras, respectively. Suppose a complex vector space
\(W\) carries actions \(\pi,\tau\) of \(K',\mathfrak h\), and that
a complex-linear isomorphism \(e:V\to W\) satisfies
\[
e\rho(k)=\pi(q(k))e,\qquad e\sigma(X)=\tau(t(X))e.
\]
For every simple spherical subquotient \(P/N\) of the original joint
action on \(V\), and every simple spherical subquotient \(S/T\) of the
original joint action on \(W\), there is a complex-linear isomorphism
\(u:P/N\to S/T\) satisfying
\[
u\rho_{P/N}(k)=\pi_{S/T}(q(k))u,\qquad
u\sigma_{P/N}(X)=\tau_{S/T}(t(X))u.
\]
Here spherical means that the quotient has a nonzero vector fixed by
its stated group. The quotient actions are those induced by the original
submodule inclusions and quotient maps.

**Proof.** The [[node:unitary_shimura.joint_action_algebra|surjective generated-algebra comparison]] gives an algebra
isomorphism \(E\) from the source joint action algebra to the canonical
target joint action algebra. Restrict the scalar action on \(W\),
\(S\), and \(S/T\) along \(E\). Their underlying vector spaces and
original inclusion and quotient maps are unchanged. Since \(E\) is
surjective, a subspace of \(S/T\) is invariant for the restricted algebra
if and only if it is invariant for the target algebra. Thus \(S/T\)
remains simple. Its spherical vector is fixed by the source group
through \(q\). The ambient map \(e\) is now linear over the source
joint action algebra. The distinguished spherical subquotient theorem
for \(V\) therefore identifies \(P/N\) with \(S/T\) as modules over
that algebra. Restriction to its original compact and Lie generators
gives the two displayed identities. \(\square\)

**Proposition (existence for the canonical spherical target).**
Let \(K\) be a compact Lie group, let \(q:K\to K'\) be surjective, and
let \(W\) carry actions \(\pi\) of \(K'\) and \(\tau\) of a complex
Lie algebra \(\mathfrak h\). Suppose \(\pi\circ q\) is smooth locally
finite and its invariant subspace has dimension one. Then the original
joint action of \(\pi\) and \(\tau\) has a distinguished spherical
simple subquotient, with multiplicity one and unique among its spherical
simple subquotients as a module over the original generated algebra.

**Proof.** Regard \(W\) as a module over the algebra generated by its
original actions, and compose only the compact generator map with \(q\).
The arbitrary-algebra distinguished-type theorem applies to this map,
because the trivial representation of \(K\) is smooth and has
multiplicity one. Its distinguished quotient is therefore a quotient of
an original submodule for the canonical target algebra. For every such
quotient, surjectivity gives equality of the \(K\)-fixed and
\(K'\)-fixed subspaces. It also identifies the intertwiners from their
trivial representations by the identity on the underlying linear maps.
Thus multiplicity one and the same algebra-linear uniqueness assertion
hold for the original \(K'\)-action. \(\square\)

**Corollary (finite-index distinguished restriction with canonical target actions).**
Let \(H\) be a normal subgroup of finite index in a compact Lie group
\(K\). Let \(V\) carry compatible actions of \(K\) and a complex Lie
algebra \(\mathfrak g\). Suppose its restriction to \(H\) is smooth
locally finite with a one-dimensional fixed space. Retain a target
representation \((W,\pi,\tau)\), a surjection \(q:H\to K'\), a
surjection \(t:\mathfrak g\to\mathfrak h\), and an ambient intertwining
isomorphism as in the preceding proposition. Let \(\mu\) be a
finite-dimensional representation of \(K\) trivial on \(H\).
Every original simple subquotient of \(V\) containing \(\mu\) restricts
to every original simple spherical subquotient of \(W\) by an
isomorphism intertwining the compact actions through \(q\) and the Lie
actions through \(t\).

**Proof.** The established finite-index distinguished restriction theorem
identifies the restricted prescribed-type quotient with a simple
spherical subquotient of \(V|_H\). Apply the preceding proposition to
that quotient and the prescribed original target quotient. Composition
of the two equivalences gives the asserted compact and infinitesimal
identities. \(\square\)

**Proposition (the canonical compact subgroup of the restricted series).**
Let \(S\leq G\) be an open subgroup of a finite-dimensional real Lie group,
and let \(B,K,M\leq G\). Suppose that the finite Cartan projection
\(m:B\to M\) satisfies \(m(B\cap S)\subseteq M\cap S\). Put
\[
D=B\cap S,\qquad K_0=K\cap S,\qquad M_0=M\cap S,
\]
where these three intersections are regarded as subgroups of \(S\).
Restrict \(m\) to \(m_0:D\to M_0\), and restrict the original split
logarithm \(\ell\) to \(D\). The spherical induced space on \(S\),
previously acted on by the subgroup \(K\cap S\) of \(K\), is identified
with the normalized principal series for the actual subgroup \(K_0\) of
\(S\), with inducing subgroup \(D\), finite Cartan \(M_0\), and these
restricted maps. This identification is the identity on every original
function on \(S\). It intertwines the compact actions through the
canonical intersection isomorphism and intertwines the differentiated
action of the real Lie algebra of \(S\) and its complexification.
The parameter and half-sum of positive roots are unchanged.

**Proof.** The two compact intersections have the same ambient elements.
Sending an element of the intersection regarded as a subgroup of \(K\)
to that element regarded as a subgroup of \(S\) is a group isomorphism.
It leaves its image in \(S\) unchanged. The projection \(m_0\) exists by
the stated component-preservation hypothesis and has the same underlying
ambient value as \(m\). For a trivial finite Cartan representation the
normalized inducing action is
\[
d\longmapsto e^{(\nu+\rho)(\ell(d))}\operatorname{id}.
\]
Thus replacing the codomain \(M\) by \(M_0\) leaves that action unchanged.
The surjective compact-group comparison in
[[node:unitary_shimura.smooth_compact_realization|the smooth compact realization]]
identifies the finite vectors by the identity on functions. Smoothness
and the inducing condition are the same. The
[[node:unitary_shimura.differentiated_induction|differentiated comparison]]
then gives the assertion for the Lie algebra of \(S\). \(\square\)

**Corollary (the original restriction with the canonical spherical target).**
Suppose that the original normalized principal series has the distinguished
spherical restriction described above, and that its finite Cartan projection
preserves the ambient identity component. The original restriction of
functions identifies it with the literal normalized spherical principal
series on \(G^0\), using the subgroups \(B\cap G^0\), \(K\cap G^0\),
and \(M\cap G^0\) of \(G^0\). For the actual real inclusion differential
\(r:\operatorname{Lie}(G^0)\to\operatorname{Lie}(G)\) and its
complexification \(c\), this restriction \(R\) satisfies
\[
R(d\pi(cX)f)=d\pi_0(X)R(f),
\qquad c(z\otimes Y)=z\otimes r(Y).
\]
Here \(d\pi_0\) is the normalized series' own differentiated action on
\(G^0\), \(X\) is in its complexified Lie algebra, \(Y\) is in its real
Lie algebra, and \(z\in\mathbb C\).

**Proof.** Compose the established original-function restriction with the
identity-on-functions equivalence of the preceding proposition. The
resulting compact equivalence is induced by the canonical interchange of
the two compact intersections. Both complex Lie algebra identifications
are the complexification of the actual inclusion differential, so they
agree. Their inverse factors therefore cancel in the original
intertwining identity, which gives the displayed formula. The pure-tensor
formula is the definition of complexification of the real differential.
\(\square\)

**Proposition (unitarity under a real distinguished restriction comparison).**
Suppose \(H\) is a subgroup of finite index in \(K\),
\(q:H\to K'\) is surjective, and
\(r:\mathfrak l'\to\mathfrak l\) is an isomorphism of real Lie
algebras. Let \(c\) be its complexification, so that
\(c(z\otimes X)=z\otimes r(X)\). Suppose the source compact and
complexified real Lie actions satisfy adjoint covariance and have a
distinguished constituent for a prescribed compact type. Suppose the target
actions have a distinguished spherical constituent and every original
distinguished source quotient restricts to every original spherical target
quotient through \(q\) and \(c^{-1}\). Then these two distinguished
constituents are simultaneously unitarizable for their own compact and
real Lie algebra actions.

**Proof.** Choose original simple quotient representatives containing the
two prescribed types. Finite-index unitarity identifies unitarizability of
the source quotient with that of its restricted compact action. The
prescribed quotient equivalence intertwines this action with the target
compact action composed with \(q\). On real Lie elements the identity
\[
c^{-1}(1\otimes Y)=1\otimes r^{-1}(Y)
\]
identifies the transported infinitesimal action with the target real
action composed with \(r^{-1}\). The equivalence therefore transports
positive definite invariant Hermitian forms. Surjectivity of \(q\) and
\(r^{-1}\) makes these literal invariance equations equivalent to the
target's own compact and real infinitesimal equations. Finally,
distinguished-constituent uniqueness makes unitarizability independent of
the original quotient representatives chosen. \(\square\)

**Corollary (distinguished restriction to the canonical spherical target).**
Retain the original distinguished restriction hypotheses, suppose the
original compact subgroup is compact with its compatible Lie structure,
and suppose its prescribed scalar type is trivial on \(K\cap G^0\).
The canonical normalized spherical principal series on \(G^0\) has a
distinguished spherical simple subquotient. Every original distinguished
simple subquotient restricts to every original canonical spherical
subquotient by an equivalence intertwining the actual compact intersection
isomorphism and the inverse complexified real inclusion differential.
The principal-series restriction and all its original-function and real
differential identities hold simultaneously with this comparison. The
original distinguished constituent and the canonical spherical
distinguished constituent are simultaneously unitarizable for their own
compact and real Lie algebra actions.

**Proof.** The previous corollary supplies the ambient restriction to the
literal canonical target. The established original spherical realization
gives smooth local finiteness and a one-dimensional fixed space for the
restricted original compact action. Transport these two properties through
the ambient equivalence to its compact pullback of the canonical target.
The canonical target existence proposition therefore gives its
distinguished spherical subquotient. The compact intersection isomorphism
and the inverse complexified inclusion differential are surjective.
The finite-index distinguished comparison above applies to these actual
maps. The original differentiated right translations satisfy adjoint
covariance, and the prescribed scalar compact type is trivial on the
normal finite-index compact intersection. Thus every hypothesis holds
for the original actions and quotient representatives. Applying the real
unitarity comparison with the actual inclusion differential gives the
last assertion. \(\square\)

**Corollary (literal equality of complementary-series parameter sets).**
Suppose the preceding original distinguished restriction hypotheses hold
for every \(\nu\in\operatorname{Hom}_{\mathbb R}(A,\mathbb C)\), with
the same finite Cartan projection, logarithm, compact type and positive-root
half-sum. Fix the actual restricted finite Cartan projection
\(m_0:B\cap G^0\to M\cap G^0\). The complementary-series parameter set
of the original distinguished family equals that of the literal canonical
normalized spherical family on \(G^0\), with its own real Lie algebra
action and with the same parameter \(\nu\).

**Proof.** The projection \(m_0\) is uniquely determined by its ambient
values, which are the values of the original \(m\). Thus the restricted
projections supplied by the preceding corollary for different parameters
are equal. Its unitarity equivalence therefore compares the two fixed
normalized families at every \(\nu\). Membership in the existing
complementary-series sets is precisely the corresponding distinguished
unitarizability predicate. Extensionality of sets proves their equality.
\(\square\)

**Lemma (the inducing action on a subgroup of exponent dividing two).**
Let \(B,M,C\) be groups, let \(A\) be a real vector space, and let
\(V\) be a complex vector space. Let \(m:B\to M\) and
\(i:C\to B\) be group homomorphisms, and let
\(\ell:B\to(A,+)\) be a group homomorphism. Suppose that
\(x^2=1\) for every \(x\in C\). Let
\(\delta:M\to\operatorname{GL}_{\mathbb C}(V)\) be a group
homomorphism and let \(\lambda:A\to\mathbb C\) be real linear.
For the inducing action
\[
\sigma(b)=e^{\lambda(\ell(b))}\delta(m(b))\qquad(b\in B),
\]
one has \(\ell(i(x))=0\) and
\[
\sigma(i(x))=\delta(m(i(x)))\qquad(x\in C).
\]
In particular, the exponential factor in a normalized inducing action
is trivial on this subgroup at every inducing parameter.

**Proof.** For \(x\in C\), the homomorphism identities give
\[
2\ell(i(x))=\ell(i(x^2))=\ell(1)=0.
\]
Multiplication by \(2\) is injective on a real vector space, so
\(\ell(i(x))=0\). Thus the scalar exponential in \(\sigma(i(x))\)
is one, which proves the asserted equality. \(\square\)

**Proposition (restriction from the Cartan component conditions).**
Let \(G\) be a finite-dimensional real Lie group. Let
\(B,K,M\leq G\), with \(K\) compact and \(M\subseteq B\),
and suppose that every connected component of \(G\) meets \(M\).
Let \(G^0\) be the identity component. Let \(A\) be a real vector
space, let \(V\) be a finite-dimensional complex vector space, and
let
\[
m:B\to M,\qquad \ell:B\to(A,+),\qquad
\delta:M\to\operatorname{GL}_{\mathbb C}(V)
\]
be group homomorphisms. Suppose that
\[
m(B\cap G^0)\subseteq M\cap G^0,
\qquad \delta(x)=\operatorname{id}_V\quad(x\in M\cap G^0).
\]
Fix a finite subset \(\Psi\subseteq\operatorname{Hom}_{\mathbb R}(A,\mathbb R)\)
and a parameter \(\nu\in\operatorname{Hom}_{\mathbb R}(A,\mathbb C)\).
Regard each element of \(\Psi\) as complex valued by the standard
inclusion \(\mathbb R\subseteq\mathbb C\), and put
\(\rho=\frac12\sum_{\alpha\in\Psi}\alpha\).
Define
\[
\sigma(b)=e^{(\nu+\rho)(\ell(b))}\delta(m(b))\qquad(b\in B).
\]
Let \(I\) be the space of smooth functions \(f:G\to V\)
satisfying \(f(bg)=\sigma(b)f(g)\) for all \(b\in B\),
\(g\in G\), whose right \(K\)-translates span a finite-dimensional
complex vector space.

Put \(B_1=B\cap G^0\) and \(K_1=K\cap G^0\). Let
\(I_1\) be the corresponding smooth right \(K_1\)-finite function
space on \(G^0\), with covariance
\[
u(bs)=e^{(\nu+\rho)(\ell(b))}u(s)
\qquad(b\in B_1,\ s\in G^0).
\]
Restriction is a complex-linear isomorphism
\[
R:I\longrightarrow I_1,\qquad R(f)=f|_{G^0}.
\]
It intertwines right translation by \(K_1\). If
\(e:\operatorname{Lie}(G^0)_{\mathbb C}
\to\operatorname{Lie}(G)_{\mathbb C}\) is the complexification of
the original inclusion differential, then \(e\) is a Lie algebra
isomorphism and
\[
R(d\pi(Z)f)=d\pi_1(e^{-1}Z)R(f)
\qquad(Z\in\operatorname{Lie}(G)_{\mathbb C},\ f\in I),
\]
where \(d\pi\) and \(d\pi_1\) are the differentiated
right-translation actions. The logarithm, parameter, and half-sum
are the original ones.

**Proof.** For every \(g\in G\), choose \(x\in M\) in the
connected component of \(g\). Then \(x^{-1}g\in G^0\), so
\(G=BG^0\). For \(b\in B_1\), the component condition gives
\(m(b)\in M\cap G^0\), and hence
\[
\sigma(b)=e^{(\nu+\rho)(\ell(b))}\operatorname{id}_V.
\]
The subgroup \(G^0\) is open because a finite-dimensional real
manifold is locally connected. The preceding open-subgroup
restriction proposition therefore applies with \(S=G^0\).
It gives the restriction isomorphism and the compact action identity.
The preceding complexified differential comparison gives the stated
Lie algebra isomorphism and differentiated identity. Neither the
logarithm nor either of the two linear forms is changed. \(\square\)

**Lemma (the compact product from the ambient component condition).**
Let \(G\) be a topological group, and let \(B,K,M\leq G\), with
\(M\subseteq B\cap K\). Suppose that every connected component of
\(G\) meets \(M\). Then
\[
K=(B\cap K)(K\cap G^0).
\]

**Proof.** For \(k\in K\), choose \(m\in M\) in the same ambient
connected component. Multiplication by \(m^{-1}\) sends the component
of \(m\) onto \(G^0\). Thus \(m^{-1}k\in G^0\). Both \(m\)
and \(k\) belong to \(K\), so \(m^{-1}k\in K\cap G^0\), and
\(k=m(m^{-1}k)\) is the required product. \(\square\)

**Proposition (the scalar normalized principal series for a compact component character).**
Let \(G\) be a finite-dimensional Hausdorff real Lie group. Let
\(B,K\leq G\) have compatible finite-dimensional boundaryless real
Lie-group structures with their inherited topologies, and suppose that
\(K\) is compact. Put \(M=B\cap K\) and \(L=K\cap G^0\).
Suppose that \(M\) is finite, every \(x\in M\) satisfies
\(x^2=1\), and every connected component of \(G\) meets \(M\).
Let \(\mathfrak a\) be a finite-dimensional real vector space. Suppose
there are a continuous homomorphism \(m:B\to M\), a smooth additive
homomorphism \(\ell:B\to\mathfrak a\), and smooth maps
\(\beta:G\to B\), \(\kappa:G\to K\) such that
\[
m|_M=\operatorname{id}_M,\qquad
\beta(g)\kappa(g)=g\quad(g\in G).
\]
Let \(\mu:K\to\mathbb C^\times\) be a character trivial on \(L\),
and put \(\delta=\mu|_M\). Fix a finite set
\(\Psi\subseteq\operatorname{Hom}_{\mathbb R}(\mathfrak a,\mathbb R)\),
put \(\rho=\frac12\sum_{\alpha\in\Psi}\alpha\), and regard
\(\rho\) as complex valued. For
\(\nu\in\operatorname{Hom}_{\mathbb R}(\mathfrak a,\mathbb C)\), define
\[
\sigma_{\delta,\nu}(b)
=e^{(\nu+\rho)(\ell(b))}\delta(m(b)).
\]
Let \(I(\delta,\nu)\) be the smooth, right \(K\)-finite functions on
\(G\) with covariance \(f(bg)=\sigma_{\delta,\nu}(b)f(g)\).
Then the compact action on \(I(\delta,\nu)\) is smooth and locally
finite, its \(L\)-fixed subspace has complex dimension one, and it has
a unique irreducible subquotient containing \(\mu\), up to an
isomorphism intertwining the compact and differentiated Lie algebra actions.

**Proof.** The subgroup \(G^0\) is open because \(G\) is a
finite-dimensional manifold, so \(L\) is open in \(K\). The character
\(\mu\) is constant on each coset of \(L\), and hence is smooth.
The finite subgroup \(M\) is discrete. Continuity of \(m\) therefore
makes \(\delta\circ m\) locally constant. Together with smoothness
of \(\ell\), this proves smoothness of the inducing orbit maps.

The exponent-two lemma gives \(\ell|_M=0\). The retraction identity
then gives \(\sigma_{\delta,\nu}|_M=\delta=\mu|_M\). The smooth
compact realization thus identifies \(I(\delta,\nu)\), as a
\(K\)-representation, with the smooth, right \(K\)-finite functions
on \(K\) having left covariance \(\mu|_M\). The preceding compact
product lemma gives \(K=ML\). The
[[node:unitary_shimura.smooth_compact_realization|scalar fixed-space theorem]]
therefore gives dimension one for the \(L\)-fixed space.

For smooth local finiteness, let \(U\) be a finite-dimensional
\(K\)-invariant subspace of the induced functions. Finitely many point
evaluations give an injective linear map \(U\to\mathbb C^r\): the
intersection of the kernels of all point evaluations is zero, and finite
dimension permits a finite subfamily. Every orbit map is smooth after
these evaluations, since it has coordinates \(k\mapsto f(g_i k)\).
The inverse linear map on the evaluation image is smooth, so the orbit
maps in \(U\) are smooth.

Evaluation at the identity identifies the multiplicity space of \(\mu\)
in the compact realization with
\(\operatorname{Hom}_M(\mu|_M,\mu|_M)\), which has dimension one.
Its inverse is given by the original orbit functions. The
[[node:unitary_shimura.distinguished_induced_constituent|distinguished-subquotient theorem]]
for a smooth locally finite compact action with this multiplicity gives
existence and uniqueness of the asserted irreducible subquotient for the
original joint action. \(\square\)

**Theorem (normalized inducing maps on the original geometric Borel).**
Let \(\mathbf G\) be a smooth geometrically connected affine algebraic group over
\(\mathbb R\), and put \(G=\mathbf G(\mathbb R)\). Use the canonical algebraic
real-point Lie structure for the following geometric hypotheses. Suppose that
the solvable radical of \(\mathfrak g=\operatorname{Lie}(G)\) is central. Let
\(\mathbf B\) be a smooth geometrically connected closed subgroup whose
complexification is a Borel subgroup, and let \(\mathbf T\subseteq\mathbf B\)
be a closed split torus. Write \(B,T\subseteq G\) for their original real-point
images. Suppose that the differential image \(\mathfrak a\) of the torus
inclusion is a Cartan subalgebra and that its adjoint action is triangularizable
over \(\mathbb R\). Let \(\Phi\) be the nonzero generalized weights of that
action, and write \(\mathfrak g_\alpha\) for their generalized weight spaces.
For every \(\alpha\in\Phi\), suppose there is a nontrivial smooth homomorphism
\(f_\alpha:\operatorname{SL}_2(\mathbb R)\to G\) whose differential satisfies
\[
df_\alpha(E)\in\mathfrak g_\alpha,\qquad
df_\alpha(F)\in\mathfrak g_{-\alpha},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad F=E^{\mathsf t}.
\]
Let \(\vartheta\) be an algebraic involution, let \(\theta\) be its
real-point automorphism, and put \(K=G^\theta\). Suppose that
\[
\{z\in\mathbf G(\mathbb C):\vartheta(z)=\overline z\}
\]
is compact and that \(T=B\cap\theta(B)\). Put \(M=T\cap K=B\cap K\),
and suppose that every connected component of \(G\) meets \(M\).
Give \(G,B,K\) compatible finite-dimensional boundaryless real Lie-group
structures with their original topologies. In what follows, the differentiated
representation actions use these prescribed structures.

Put \(\mathfrak t=\operatorname{Lie}(T)\), with its canonical torus structure.
There exist a continuous homomorphism \(m:B\to M\), a smooth additive
homomorphism \(\ell:B\to\mathfrak t\), and smooth maps
\(\beta:G\to B\), \(\kappa:G\to K\) satisfying
\[
m|_M=\operatorname{id}_M,\qquad
m(B\cap G^0)\subseteq M\cap G^0,
\]
and, for every \(g\in G\),
\[
g=\beta(g)\kappa(g),\quad m(\beta(g))=1,\quad
\beta(g)\in G^0,\quad
\kappa(g)\in G^0\ \Longleftrightarrow\ g\in G^0.
\]
For every \(x\in K\), one has \(\beta(x)=1\) and \(\kappa(x)=x\).

Fix real linear coordinates on \(\mathfrak t\), and use them consistently for
\(\ell\) and all inducing parameters. Let \(\Psi\) be a finite set of real
linear forms on \(\mathfrak t\), and put \(\rho=\frac12\sum_{\alpha\in\Psi}\alpha\),
viewed as complex valued by \(\mathbb R\subseteq\mathbb C\). For every character
\(\delta:M\to\mathbb C^\times\) and every
\(\nu\in\operatorname{Hom}_{\mathbb R}(\mathfrak t,\mathbb C)\), define
\[
\sigma_{\delta,\nu}(b)=e^{(\nu+\rho)(\ell(b))}\delta(m(b))\qquad(b\in B).
\]
Then \(\sigma_{\delta,\nu}|_M=\delta\). In particular, the prescribed compact
Cartan character is the inducing character on the original compact Cartan.
The usual normalized principal-series convention is obtained by taking
\(\Psi\) to be the positive roots used in the induction.

Suppose, in addition, that \(\delta|_{M\cap G^0}=1\). Let
\(I_G(\delta,\nu)\) be the space of smooth functions \(f:G\to\mathbb C\)
with covariance \(f(bg)=\sigma_{\delta,\nu}(b)f(g)\), whose right
\(K\)-translates span a finite-dimensional complex space. Put
\(B_1=B\cap G^0\) and \(K_1=K\cap G^0\), and define \(I_0(1,\nu)\)
by the analogous smooth right \(K_1\)-finite functions on \(G^0\), with
covariance \(u(bs)=e^{(\nu+\rho)(\ell(b))}u(s)\) for
\(b\in B_1\), \(s\in G^0\). Restriction is an isomorphism
\[
R:I_G(\delta,\nu)\longrightarrow I_0(1,\nu),\qquad R(f)=f|_{G^0}.
\]
It intertwines the \(K_1\)-actions. Let
\(e:\operatorname{Lie}(G^0)_{\mathbb C}\to\operatorname{Lie}(G)_{\mathbb C}\)
be the complexification of the original inclusion differential in the prescribed
ambient Lie structure. Then \(e\) is a Lie algebra isomorphism and
\[
R(d\pi(Z)f)=d\pi_0(e^{-1}Z)R(f)
\qquad(Z\in\operatorname{Lie}(G)_{\mathbb C},\ f\in I_G(\delta,\nu)).
\]
Here \(d\pi\) and \(d\pi_0\) are differentiated right translations. The
logarithm, parameter, and half-sum are the original ones.

**Proof.** The original geometric Borel construction gives the algebraic torus
projection and section, finite Cartan map, split logarithm, and global smooth
factors. To retain the compact normalization, fix \(x\in M\). The torus
projection fixes \(x\), so its factorization gives
\(x=m(x)a(x)\), where \(a(x)\in T^0\). Both \(x\) and \(m(x)\)
have square one and belong to the abelian group \(T\); hence \(a(x)^2=1\).
The identity component of a split real torus has no nonidentity element of
square one. Thus \(a(x)=1\) and \(m(x)=x\). This argument concerns the same
maps used to construct the global factors.

The identity homomorphism from the prescribed ambient Lie group into its
canonical algebraic real-point Lie structure is smooth by automatic smoothness.
Composition therefore gives the stated smoothness of \(\beta\) and \(\kappa\)
in the prescribed structure, with the same pointwise identities.

The logarithm vanishes on \(M\), by the preceding exponent-two lemma. Together
with \(m|_M=\operatorname{id}_M\), this gives
\(\sigma_{\delta,\nu}|_M=\delta\) for every character and parameter. If
\(\delta|_{M\cap G^0}=1\), component preservation makes its finite inducing
action trivial on all of \(B_1\). The preceding component restriction theorem
then gives \(R\), the compact action identity, and the differentiated identity
through the actual complexified inclusion differential. \(\square\)

**Corollary (scalar component characters for the original geometric Borel).**
Let \(\mathbf G\) be a smooth geometrically connected affine algebraic
group over \(\mathbb R\), put \(G=\mathbf G(\mathbb R)\), and suppose
that the solvable radical of its real Lie algebra is central. Use the canonical
algebraic real-point Lie structure in the following geometric hypotheses.
Let \(\mathbf B\) be a smooth geometrically connected closed subgroup
whose complexification is a Borel subgroup, and let
\(\mathbf T\subseteq\mathbf B\) be a closed split torus. Write
\(B,T\subseteq G\) for their real-point images. Suppose that the torus
inclusion has a split Cartan differential image \(\mathfrak a\), with
triangularizable adjoint action. Write \(\Phi\) for its nonzero generalized
weights and \(\mathfrak g_\alpha\) for the corresponding generalized
weight spaces. For every \(\alpha\in\Phi\), suppose that there is a
nontrivial smooth homomorphism \(f_\alpha:\operatorname{SL}_2(\mathbb R)\to G\)
with
\[
df_\alpha(E)\in\mathfrak g_\alpha,\qquad
df_\alpha(F)\in\mathfrak g_{-\alpha},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad F=E^{\mathsf t}.
\]
Let \(\vartheta\) be an algebraic involution with real-point automorphism
\(\theta\). Suppose that its complex real form
\[
\{z\in\mathbf G(\mathbb C):\vartheta(z)=\overline z\}
\]
is compact and that \(T=B\cap\theta(B)\). Put
\(K=G^\theta\), \(M=T\cap K=B\cap K\), and \(L=K\cap G^0\).
Suppose that every component of \(G\) meets \(M\). Give \(G,B,K\)
compatible finite-dimensional boundaryless real Lie-group structures with
their original topologies, and use these structures for differentiated actions.

There are a continuous homomorphism \(m:B\to M\), a smooth additive
homomorphism \(\ell:B\to\mathfrak t\), where
\(\mathfrak t=\operatorname{Lie}(T)\) has its canonical torus structure,
and smooth maps \(\beta:G\to B\), \(\kappa:G\to K\), such that
\[
m|_M=\operatorname{id}_M,\qquad m(B\cap G^0)\subseteq M\cap G^0,
\]
\[
g=\beta(g)\kappa(g),\quad m(\beta(g))=1,\quad
\beta(g)\in G^0,\quad
\kappa(g)\in G^0\ \Longleftrightarrow\ g\in G^0.
\]
Moreover, \(\beta(x)=1\) and \(\kappa(x)=x\) for every \(x\in K\).
Fix linear coordinates on \(\mathfrak t\). For every character
\(\mu:K\to\mathbb C^\times\) trivial on \(L\), put \(\delta=\mu|_M\).
For every finite set
\(\Psi\subseteq\operatorname{Hom}_{\mathbb R}(\mathfrak t,\mathbb R)\)
and \(\nu\in\operatorname{Hom}_{\mathbb R}(\mathfrak t,\mathbb C)\), put
\(\rho=\frac12\sum_{\alpha\in\Psi}\alpha\) and use the inducing character
\[
\sigma_{\delta,\nu}(b)=e^{(\nu+\rho)(\ell(b))}\delta(m(b)).
\]
The resulting smooth right \(K\)-finite principal series has smooth locally
finite compact action, a one-dimensional \(L\)-fixed space, and a unique
irreducible subquotient containing \(\mu\). Restriction of its original
functions identifies it with the principal series on \(G^0\) having trivial
finite part and the same logarithm, parameter, and half-sum. This restriction
intertwines \(L\) and the original ambient complex Lie algebra through the
inverse complexification of the actual inclusion differential.

Write \(I_0(1,\nu)\) for this principal series on \(G^0\), and let
\(J_\mu(\delta,\nu)\) and \(J_1(\nu)\) denote the distinguished
irreducible subquotients containing \(\mu\) and the trivial \(L\)-type,
respectively. Restriction identifies their representatives by an isomorphism
\[
J_\mu(\delta,\nu)|_L\simeq J_1(\nu)
\]
intertwining both the compact and complex infinitesimal actions. Use
\(\operatorname{Lie}(G)\) as the common real Lie algebra, acting on
\(I_0(1,\nu)\) through the inverse inclusion differential. Then
\[
J_\mu(\delta,\nu)\text{ is unitarizable}
\quad\Longleftrightarrow\quad
J_1(\nu)\text{ is unitarizable}.
\]
Every original character \(\delta:M\to\mathbb C^\times\) trivial on
\(M\cap G^0\) admits such an extension \(\mu\), chosen independently
of \(\Psi\) and \(\nu\). All these conclusions therefore apply to each
such original inducing character.

**Proof.** The geometric Borel theorem supplies the original maps and global
factors, retaining the finite Cartan retraction for these same maps. The actual
compact Cartan is finite and has exponent dividing two by the compact subgroup
theorem for the original split torus. Thus every hypothesis of the preceding
scalar normalized principal-series proposition holds for these original
subgroups and maps. It gives smooth local finiteness, the fixed-space dimension,
and the prescribed distinguished constituent.

For \(x\in M\cap G^0\), the corresponding element of \(K\) lies in
\(L\), so \(\delta(x)=1\). The already proved component preservation
of \(m\) makes the finite inducing action trivial on \(B\cap G^0\).
The preceding original-function restriction theorem therefore applies to
these same maps, with the original parameter and actual inclusion differential.
The subgroup \(L\) is open, closed, normal, and of finite index in the
compact group \(K\). Smooth local finiteness and the dimension of the
fixed space pass through restriction of functions. The distinguished
subquotient restriction theorem consequently identifies every prescribed
distinguished representative with every spherical representative, with both
actions intertwined. Finite-index invariance of positive definite Hermitian
forms gives the asserted equivalence of unitarizability. Finally, the
extension proposition above constructs \(\mu\) from each original
\(\delta\) trivial on \(M\cap G^0\), without dependence on either
inducing parameter.
\(\square\)

**Corollary (the original coroot-character family).** Let \(\mathbf G\)
be a smooth geometrically connected affine real algebraic group. Let
\(\mathbf B\) be a smooth geometrically connected closed subgroup whose
complexification is a Borel subgroup, and let \(\mathbf T\subseteq\mathbf B\)
be a closed split geometrically maximal torus. Write \(G,B,T\) for their
real-point groups, with the subgroup images understood inside \(G\).
Let \(\vartheta\) be an algebraic involution with real-point automorphism
\(\theta\), and suppose that
\[
\{z\in\mathbf G(\mathbb C):\vartheta(z)=\overline z\}
\]
is compact and that \(T=B\cap\theta(B)\). Put \(K=G^\theta\), and
suppose that \(K\) is compact. Use the canonical real-point Lie structure
on \(G\) and \(T\), and compatible finite-dimensional boundaryless
real Lie-group structures on \(B\) and \(K\). Suppose that \(\theta\),
\(\theta^{-1}\), and the inclusion of \(K\) are smooth.

Let \(\mathfrak a\subseteq\mathfrak g=\operatorname{Lie}(G)\) be the
torus differential image. Suppose that it is an abelian Cartan subalgebra,
that its adjoint action is triangularizable over \(\mathbb R\), and that
the torus differential gives an isomorphism
\(e_T:\operatorname{Lie}(T)\to\mathfrak a\). Suppose that
\(d\theta|_{\mathfrak a}=-1\). For every nonzero root \(\alpha\), fix a
[[node:unitary_shimura.normalized_root_homomorphisms|normalized Cartan-compatible root homomorphism]]
\(\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g\), a
[[node:unitary_shimura.normalized_root_rotations|normalized compact rotation]]
in \(K\), and a smooth homomorphism
\(f_\alpha:\operatorname{SL}_2(\mathbb R)\to G\) with differential
\(\varphi_\alpha\). Let \(E\) and \(H\) denote the upper nilpotent
and diagonal standard generators of \(\mathfrak{sl}_2(\mathbb R)\).
Suppose that the original algebraic root characters \(\xi_\alpha\) have
\(\varphi_\alpha(E)\) as adjoint eigenvectors, exhaust the nonzero
algebraic adjoint weights of \(\mathbf T\), and satisfy
\(d\xi_\alpha=\alpha\circ e_T\). Let \(c_\alpha\) be the original
algebraic coroots, satisfying, after inclusion in \(G\),
\[
\left.\frac{d}{dt}\right|_{t=0}c_\alpha(e^t)=\varphi_\alpha(H).
\]

Then the actual subgroup \(M=(B\cap\theta(B))\cap K\) equals
\(K\cap T\), and every original coroot endpoint
\(m_\alpha=c_\alpha(-1)\) belongs to \(M\). There are original inducing
maps \(m:B\to M\) and \(\ell:B\to\operatorname{Lie}(T)\), independent
of the inducing character and parameter, with the retraction, smoothness,
and component-preservation properties stated above. For every character
\(\delta:M\to\mathbb C^\times\) satisfying
\[
\delta(m_\alpha)\ne-1\qquad\text{for every }\alpha,
\]
there is a representation \(\mu\) of \(K\) on \(\mathbb C\), independent
of the parameter, satisfying
\[
\mu(x)z=\delta(x)z\quad(x\in M,\ z\in\mathbb C),\qquad
\mu|_{K\cap G^0}=1.
\]
It is also trivial on \(K^0\). For every finite set of real linear
forms \(\Psi\) on \(\operatorname{Lie}(T)\), put
\(\rho=\frac12\sum_{\alpha\in\Psi}\alpha\). For every complex-valued
real linear parameter \(\nu\), the normalized action
\[
\sigma_{\delta,\nu}(b)
=e^{(\nu+\rho)(\ell(b))}\delta(m(b))
\]
satisfies the full principal-series and distinguished-constituent restriction
conclusions of the preceding corollary, including both distinguished
existence assertions, the equivalences intertwining both actions, and the
unitarizability equivalence for the common ambient real Lie algebra.

**Proof.** The equality of the two compact intersections follows from
\(T=B\cap\theta(B)\). The original compact component theorem shows
that every component of \(G\) meets this same subgroup. The original
coroot-character theorem gives the endpoints with the stated values and
shows that the displayed character condition implies
\(\delta|_{M\cap G^0}=1\).

The compact real form gives a central solvable radical. The isomorphism
\(e_T\) identifies the torus differential range with \(\mathfrak a\).
Write \(\theta_*=d\theta\), \(x_\alpha=\varphi_\alpha(E)\), and
\(y_\alpha=\varphi_\alpha(F)\), where \(F\) is the lower standard
nilpotent generator. Cartan compatibility gives
\(y_\alpha=-\theta_*x_\alpha\). For every \(h\in\mathfrak a\),
\[
[h,\theta_*x_\alpha]
=\theta_*[-h,x_\alpha]
=-\alpha(h)\theta_*x_\alpha.
\]
Thus \(y_\alpha\) belongs to the opposite root eigenspace, and hence to
the opposite generalized root space. Each normalized differential is
nonzero, so its integrated homomorphism cannot be trivial. All hypotheses
of the geometric Borel corollary therefore hold for the original data.
Apply that corollary to each original \(\delta\). The equality between
the compact component kernel and \(K^0\), proved by the original compact
component theorem, also makes \(\mu\) trivial on \(K^0\).
\(\square\)

**Proposition.** Let \(K\) be a group, let \(H\) be a normal subgroup
of finite index, and give \(H\) the structure of a compact Hausdorff
real Lie group. Let \(V\) carry compatible actions of \(K\) and a
complex Lie algebra \(\mathfrak g\). Let \(A\) be the algebra
generated by these actions. Suppose that the restricted representation
\(V|_H\) is smooth and locally finite and that
\(\dim_{\mathbb C}V^H=1\). Let \(Q\) be a simple
\(A\)-subquotient of \(V\) with \(Q^H\ne0\). Then
\(\dim_{\mathbb C}Q^H=1\), and the restriction of \(Q\) to
\((\mathfrak g,H)\) is irreducible.

If \(\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0\),
where \(\mathfrak g_0\) is a real Lie algebra, and the action of
\(K\) preserves \(\mathfrak g_0\), then \(Q\) is unitarizable
for \((\mathfrak g_0,K)\) if and only if its restriction is
unitarizable for \((\mathfrak g_0,H)\).

**Proof.** Choose an \(A\)-module \(S\), an injective
\(A\)-linear map \(j:S\to V\), and a surjective \(A\)-linear
map \(q:S\to Q\). The restricted actions of \(H\) on these
modules make both maps equivariant. The
[[node:unitary_shimura.smooth_locally_finite_subrepresentations|fixed-space comparison for subquotients]]
therefore gives \(\dim_{\mathbb C}Q^H=1\). The preceding
[[node:unitary_shimura.joint_action_algebra|description of the actions on an algebra module]]
shows that the actions on \(Q\) are compatible and irreducible
together. The normal finite-index corollary above applies to \(Q\)
and proves irreducibility of its restriction. Finally, the invariant
form construction for finite-index restriction, applied to the
identity map of \(Q\), proves the equivalence of unitarizability.
\(\square\)

**Corollary.** Retain the hypotheses on \(V\), \(K\), and \(H\)
in the preceding proposition, and suppose that
\(\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0\) with
\(K\) preserving \(\mathfrak g_0\). Let \(\mu\) be a compact type trivial
on \(H\), and suppose that the
[[node:unitary_shimura.distinguished_constituent_actions|distinguished subquotient for \(\mu\)]]
exists. Every simple subquotient representing that constituent
restricts irreducibly to \((\mathfrak g,H)\), has a
one-dimensional \(H\)-fixed space, and is unitarizable precisely
when its restriction is unitarizable.

**Proof.** A nonzero equivariant map from \(\mu\) to the chosen
subquotient has a nonzero value. Since \(H\) acts trivially on
\(\mu\), that value is fixed by \(H\). Apply the proposition.
The equivalence for the distinguished constituent is independent of
its representative by the distinguished-subquotient uniqueness
theorem. \(\square\)

**Definition.** A representation of \((\mathfrak g,H)\) is
**spherical** if its space of \(H\)-fixed vectors is nonzero.

**Proposition.** Retain the hypotheses of the preceding proposition
on the compatible actions on \(V\), the normal subgroup \(H\)
of finite index, smooth local finiteness of \(V|_H\), and
\(\dim_{\mathbb C}V^H=1\). The restricted representation has a
unique simple spherical subquotient, up to isomorphism. If a simple
subquotient \(Q\) for the original actions contains a compact type
\(\mu\) on which \(H\) acts trivially, then \(Q|_H\) is
isomorphic to that spherical subquotient. The isomorphism
intertwines both the \(H\)-action and the complex Lie algebra
action.

**Proof.** Evaluation at \(1\in\mathbb C\) identifies
\(\operatorname{Hom}_H(\mathbf 1,V)\) with \(V^H\), by the
[[node:unitary_shimura.smooth_compact_realization|fixed-space and multiplicity comparison]].
Here \(\mathbf 1\) is the trivial representation of \(H\) on
\(\mathbb C\). It is smooth, and this multiplicity space has
dimension one. Apply the
[[node:unitary_shimura.distinguished_type_subquotient|distinguished-subquotient theorem]]
to the algebra \(R\) generated by \(H\) and \(\mathfrak g\)
on \(V\). It gives existence and uniqueness of the simple
spherical subquotient.

Let \(A\) be the original joint action algebra, and write
\(Q=S/T\) with \(S\subseteq V\) an \(A\)-submodule and
\(T\subseteq S\) an \(A\)-submodule. Since \(R\subseteq A\),
both submodules are also \(R\)-submodules. Write \(S_R\) and
\(T_R\) for these submodules with their restricted actions. The
natural map
\[
S_R/T_R\longrightarrow (S/T)|_R
\]
is an \(R\)-linear isomorphism. Thus the restricted \(Q\)
remains a subquotient of the restricted ambient representation.
The preceding proposition makes this restriction simple and
spherical. Uniqueness identifies it with the spherical simple
subquotient. Since an \(R\)-linear map intertwines every
generator of \(R\), it intertwines both asserted actions.
\(\square\)

**Corollary.** Suppose, in addition, that
\(\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0\),
that \(K\) preserves \(\mathfrak g_0\), and that the
distinguished constituent for \(\mu\) exists. This constituent
is unitarizable if and only if any simple spherical subquotient
of the restricted ambient representation is unitarizable.

**Proof.** Finite-index restriction preserves and reflects
unitarizability by the preceding restriction criterion. The
proposition identifies the restricted distinguished constituent
with the chosen spherical subquotient, intertwining the group and
real Lie algebra actions. The
[[node:unitary_shimura.invariant_hermitian_forms|equivalence of invariant positive definite forms]]
under this isomorphism gives the assertion. \(\square\)

**Proposition.** Let \(V\) carry compatible actions of a group
\(K\) and a complex Lie algebra \(\mathfrak g\). Let \(H\) be
a normal subgroup of finite index in \(K\), equipped with the
structure of a compact Hausdorff real Lie group. Let \(W\) carry
actions of \(H\) and \(\mathfrak g\). Suppose that its
\(H\)-action is smooth and locally finite and that
\(\dim_{\mathbb C}W^H=1\). Suppose that a complex-linear
isomorphism \(e_V:V|_H\to W\) intertwines both the group and
Lie algebra actions.

Let \(\mu\) be a compact type of \(K\) trivial on \(H\).
Let \(Q\) be a simple subquotient of \(V\) for the original
joint action, and suppose that \(Q\) contains \(\mu\). Let
\(Q'\) be any simple spherical subquotient of \(W\). Then
there is an isomorphism
\[
Q|_H\simeq Q'
\]
intertwining both the \(H\)-action and the complex Lie algebra
action.

If \(\mathfrak g\) is the complexification of a real Lie algebra
\(\mathfrak g_0\), and \(K\) preserves \(\mathfrak g_0\),
then \(Q\) is unitarizable if and only if \(Q'\) is
unitarizable. In particular, when the distinguished constituent
for \(\mu\) exists, its unitarizability is equivalent to that of
\(Q'\).

**Proof.** Pullback by \(e_V\) preserves smooth local finiteness
and identifies the fixed spaces. Thus the preceding proposition
applies to the restricted ambient representation and \(Q\).
It identifies \(Q|_H\) with a simple spherical subquotient of
\(V|_H\).

By the
[[node:unitary_shimura.joint_action_algebra|conjugation proposition]],
\(e_V\) identifies the joint action algebras of \(V|_H\) and
\(W\). Restriction of scalars along this algebra isomorphism
makes \(e_V\) linear over the first algebra. The original
inclusion and quotient defining \(Q'\) are therefore an
injective map into \(V|_H\) followed by a surjection onto a
simple module containing the trivial \(H\)-type. The
[[node:unitary_shimura.distinguished_type_subquotient|uniqueness proposition for such inclusions and surjections]]
identifies this module with the simple spherical subquotient of
\(V|_H\). Composing the two isomorphisms proves the assertion
about both actions. Finite-index restriction and pullback of
invariant positive definite forms give the unitarizability
equivalence. Distinguished-subquotient uniqueness makes this
equivalence independent of the representative of that constituent.
\(\square\)

**Corollary (unitarity of the distinguished constituents under restriction).**
Let \(K\) be a group acting on a real Lie algebra \(\mathfrak g_0\),
and put \(\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0\).
Let \(H\) be a normal subgroup of finite index, equipped with a compact
Hausdorff real Lie-group structure. Let \(V\) carry compatible actions
of \(K\) and \(\mathfrak g\), and let \(W\) carry actions of
\(H\) and \(\mathfrak g\). Suppose that the action on \(W\) is
smooth and locally finite with \(\dim_{\mathbb C}W^H=1\), and that
an isomorphism \(V|_H\to W\) intertwines the group and complex Lie
algebra actions. Let \(\mu\) be a compact type of \(K\) trivial on
\(H\), and suppose that the distinguished constituent \(J_\mu(V)\)
containing \(\mu\) exists. Then the spherical distinguished constituent
\(J_1(W)\) exists, and
\[
J_\mu(V)\text{ is unitarizable}
\quad\Longleftrightarrow\quad
J_1(W)\text{ is unitarizable}.
\]

**Proof.** The smooth fixed-space theorem gives existence of \(J_1(W)\).
Choose simple subquotient representatives for the two distinguished
constituents. Their multiplicity-one assertions supply a nonzero
\(\mu\)-intertwiner on the first and a nonzero fixed vector on the
second. The preceding restriction comparison gives the unitarizability
equivalence for these representatives. The uniqueness of the distinguished
constituents makes this equivalence independent of both choices.
\(\square\)

The
[[node:unitary_shimura.smooth_cover_product_factors|tangent complement theorem]]
does not require a nondegenerate Killing form on the full Lie algebra.
For the original fixed subgroup \(K=G^\theta\), the tangent-sum
hypothesis in the global factor theorem follows once the original
inducing inclusion has differential image equal to the Cartan plus
the positive root spaces. The image of the compact inclusion and
injectivity of both inclusion differentials are proved in that
comparison.

The
[[node:unitary_shimura.cocharacter_conjugation|filtration differential-image theorem]]
proves the required Cartan-plus-positive-root description for the algebraic
filtration subgroup in an ordered diagonal realization, using the prescribed
torus projection and section and the original Cartan differential image.
The argument uses generalized weight spaces and requires no nondegeneracy
of the Killing form. The
[[node:unitary_shimura.borel_cartan_comparison|geometric Borel filtration theorem]]
now identifies the original smooth geometrically connected geometric
Borel and original torus projection with this construction, under the
stated split Cartan and nontrivial integrated rank-one hypotheses.
The theorem and corollary on the original geometric Borel above apply
that identification to construct the finite Cartan map, smooth split
logarithm, and smooth global Borel and compact factors. The original
inclusion differential image is preserved for every compatible prescribed
finite-dimensional subgroup Lie structure. A bijective tangent sum is
derived from this image and the compact fixed-subgroup differential.

The original coroot-character application now derives the character and
component conditions for the same original compact Cartan and applies the
geometric restriction theorem. Its normalized rank-one homomorphisms,
rotations, algebraic roots and coroots, torus differential equivalence, and
compatible Borel and compact Lie structures remain prescribed data. Their
construction from the split-linear hypotheses remains a separate obligation.
The principal-series and distinguished-subquotient restriction are now
identified with the literal normalized spherical series on \(G^0\),
using its actual compact and finite Cartan subgroups and its own real
inclusion differential. Both distinguished constituents exist. Their
unitarizability predicates agree for the original compact and real Lie
actions, and one fixed restricted projection gives equality of the literal
complementary-series parameter sets. The remaining obligation is the
local-isomorphism comparison through the common finite central cover,
with the originally prescribed full-Cartan parameter map.

The original split-linear root construction, Borel regularity and Borel
closedness are checked. The original root characters, coroots, integrations
and rotations are constructed on one actual compact Lie structure, including
the case of an empty root system and retaining the full split centre.
Surjective pullback identifies the original equivariant-function spaces,
preserves and reflects smoothness and compact finiteness, and intertwines
the actual complexified infinitesimal actions. The actual real covering
differential and its complexification are Lie equivalences. The finite-kernel
centralizer comparison is also checked. The combined original-group application is now checked in
`exists_original_splitLinear_principalSeries_restriction`. The corollary
`exists_original_geometricBorel_principalSeries_restriction` supplies the
derived Borel closedness proof, so the entire conclusion follows from the
original geometric Borel hypotheses. The compact extension and restricted
finite projection are fixed uniformly in all parameters. Both principal-series
and distinguished restriction and literal complementary-series equality
use the original functions, subgroups and real infinitesimal actions.
The normalized inducing-character pullback, including the parameter and
positive-root half-sum, is also checked for the commuting actual Cartan maps.
The representation category is fixed as algebraic $(\mathfrak g,K)$-modules.
The full original finite central-cover construction, constituent and
unitarity comparisons remain under verification.

**Proposition (normalization under the Cartan maps).** Let
\(B,\widehat B,M,\widehat M\) be groups and let
\(p_B:\widehat B\to B\), \(p_M:\widehat M\to M\),
\(m:B\to M\), and \(\widehat m:\widehat B\to\widehat M\)
be homomorphisms satisfying
\[
p_M(\widehat m(b))=m(p_B(b))\qquad(b\in\widehat B).
\]
Let \(A,\widehat A\) be real vector spaces, let
\(e:\widehat A\xrightarrow{\sim}A\) be a real linear equivalence,
and let \(\ell:B\to A\) and \(\widehat\ell:\widehat B\to\widehat A\)
be homomorphisms into the additive groups such that
\[
e(\widehat\ell(b))=\ell(p_B(b))\qquad(b\in\widehat B).
\]
For a finite set \(R\subseteq\operatorname{Hom}_{\mathbb R}(A,\mathbb R)\),
put \(\widehat R=\{\alpha\circ e:\alpha\in R\}\).
For every complex representation \(\delta\) of \(M\) and every
\(\nu\in\operatorname{Hom}_{\mathbb R}(A,\mathbb C)\), the normalized
inducing representation for \((m,\ell,\delta,R,\nu)\), pulled back by
\(p_B\), is the normalized inducing representation for
\((\widehat m,\widehat\ell,\delta\circ p_M,\widehat R,\nu\circ e)\).

**Proof.** Surjectivity of \(e\) makes precomposition by \(e\) injective.
Consequently,
\[
\left(\frac12\sum_{\beta\in\widehat R}\beta\right)(X)
=\left(\frac12\sum_{\alpha\in R}\alpha\right)(eX)
\qquad(X\in\widehat A).
\]
Apply this identity to \(X=\widehat\ell(b)\) and use the two assumed
commutation identities. The exponential factors in the normalized
inducing representations are equal, and their representation factors are
equal. Thus the two representations agree on every \(b\in\widehat B\).
\(\square\)

**Corollary (normalized principal series under the covering and Cartan maps).**
Let \(p:\widehat G\to G\) be a surjective homomorphism of
finite-dimensional real Lie groups which is a smooth local diffeomorphism.
Let \(B,K\subseteq G\) be
subgroups and put \(\widehat B=p^{-1}(B)\),
\(\widehat K=p^{-1}(K)\). Retain the Cartan maps and their commutation
identities from the preceding proposition, with
\(p_B=p|_{\widehat B}\), and suppose the inducing representation is
finite dimensional. Then literal function pullback
\[
Uf=f\circ p
\]
identifies the original smooth \(K\)-finite normalized principal series
with the smooth \(\widehat K\)-finite normalized principal series for
\((\widehat m,\widehat\ell,\delta\circ p_M,\widehat R,\nu\circ e)\).
It intertwines the \(\widehat K\)-action with the pulled-back \(K\)-action, and
\[
U\bigl(d\pi((\operatorname{id}_{\mathbb C}\otimes dp)X)f\bigr)
=d\widehat\pi(X)Uf
\qquad
\bigl(X\in\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(\widehat G)\bigr).
\]

**Proof.** The preceding proposition identifies the actual target
normalized inducing representation with the pullback of the source
normalized inducing representation. Apply the smooth finite induced
pullback theorem to this equality. Its formula is \(Uf=f\circ p\),
and its differentiated intertwining identity is the displayed equality.
Both spaces and both Lie actions are the original normalized principal
series and differentiated right-translation actions. \(\square\)

The original normalized principal-series pullback is checked in
`exists_equiv_normalizedPrincipalSeries_pullback_of_cartan_maps`.
It retains both original finite projections and logarithms, pulls back the
positive roots and parameter by the Cartan equivalence, and intertwines the
actual complexified covering differential. The commuting Cartan maps remain
explicit geometric hypotheses for application to an original finite cover.

**Proposition (the lifted finite Cartan projection).** Let \(B,E\) be
topological groups, let \(M\leq B\), and let \(r:B\to M\) be a continuous
homomorphism whose restriction to \(M\) is the identity. Suppose that
\(S=\ker r\) is simply connected and locally path connected. For every
covering homomorphism \(p:E\to B\), there is a continuous homomorphic
section \(s:S\to E\) of \(p\) over \(S\) and a continuous retraction
\(\widehat r:E\to p^{-1}(M)\) such that
\[
p(\widehat r(x))=r(p(x)),\qquad
\ker\widehat r=s(S).
\]
The subgroup \(s(S)\) is normal in \(E\).

**Proof.** Restrict the covering to \(p^{-1}(S)\). The
[[node:unitary_shimura.simply_connected_subgroup_lift|simply connected covering-section theorem]]
supplies its identity-preserving continuous
homomorphic section. For \(x\in E\), the two maps on \(S\) given by
\[
u\longmapsto xs(u)x^{-1},\qquad
u\longmapsto s(p(x)up(x)^{-1})
\]
have the same projection and agree at the identity. Uniqueness of covering
lifts makes them equal, proving normality of \(s(S)\).

Put \(\widehat M=p^{-1}(M)\). If \(s(u)\in\widehat M\), then
\(u\in M\cap\ker r=\{1\}\), so \(\widehat M\cap s(S)=\{1\}\).
For \(x\in E\), the element
\[
u_x=r(p(x))^{-1}p(x)
\]
belongs to \(S\), and \(xs(u_x)^{-1}\in\widehat M\). Thus
\(E=\widehat M s(S)\). The restriction of the quotient homomorphism
\(E\to E/s(S)\) to \(\widehat M\) is an isomorphism. Its inverse defines
the required homomorphic retraction, explicitly
\[
\widehat r(x)=xs(u_x)^{-1}.
\]
This formula proves continuity and the asserted projection identity.
The quotient construction proves the kernel identity. \(\square\)

This proposition supplies the actual lifted retraction from a simply
connected original kernel. The original geometric Borel corollary below now
derives this kernel topology from the positive split and original unipotent
factors. The lifted split-logarithm comparison remains.

**Proposition (compact and finite inverse images).** Let \(p:E\to G\)
be a surjective covering homomorphism with finite kernel, where \(E\) is
a topological group. Then \(p\) is proper. Consequently the inverse image
of every compact subgroup is compact, and the inverse image of every finite
subgroup is finite.

**Proof.** For every closed subset \(C\subseteq E\),
\[
p^{-1}(p(C))=\bigcup_{z\in\ker p}zC.
\]
The union is finite, and each translate is closed. Since \(p\) is a
quotient map, \(p(C)\) is closed. Every fibre is a translate of the finite
kernel and hence is compact. The closed-map and compact-fibre criterion
proves properness. Properness gives compact inverse images of compact
subgroups. On the inverse image of a finite subgroup, the restricted
homomorphism has finite kernel and finite image, so its domain is finite.
\(\square\)

**Proposition (the topology of the positive inducing kernel).** Let
\(q:B\to T\) be a continuous homomorphism of topological groups with a
continuous homomorphic section \(s:T\to B\), and let \(m:T\to M\) be a
group homomorphism. Then
\[
\ker(m\circ q)\simeq\ker m\times\ker q
\]
as topological spaces. In particular, if both factors are simply connected
and locally path connected, then the same properties hold for
\(\ker(m\circ q)\).

**Proof.** The mutually inverse maps are
\[
b\longmapsto\bigl(q(b),s(q(b))^{-1}b\bigr),\qquad
(a,n)\longmapsto s(a)n.
\]
The section identity places the second coordinate of the first map in
\(\ker q\), and the kernel conditions place the first coordinate and the
inverse image in their asserted kernels. Both maps are continuous by the
continuity of multiplication, inversion, \(q\), and \(s\). Products
preserve simple connectedness and local path connectedness, and these
properties are invariant under homeomorphism. \(\square\)

**Corollary (the original inducing and Cartan inverse images).** Let
\(p:E\to G\) be a covering homomorphism of topological groups, let
\(M\leq B\leq G\), and let \(r:B\to M\) be a continuous retraction.
If \(\ker r\) is simply connected and locally path connected, then there
is a continuous retraction
\[
\widehat r:p^{-1}(B)\longrightarrow p^{-1}(M)
\]
such that \(p\circ\widehat r=r\circ p\) on \(p^{-1}(B)\).

**Proof.** Regard \(M\) as a subgroup of \(B\), restrict the covering
to \(p^{-1}(B)\), and apply the lifted finite Cartan projection theorem.
The subgroup obtained as the inverse image of \(M\leq B\) is canonically
the original subgroup \(p^{-1}(M)\leq E\). This identification preserves
the original inclusions, projections, and subspace topologies, giving the
asserted retraction and commutation identity. \(\square\)

The covering retraction, original inverse-image application, properness,
compactness, finiteness, and kernel-topology propositions above are checked.
The lifted projection commutes with the original finite projection and fixes
the actual inverse-image Cartan subgroup. The kernel homeomorphism also
proves simple connectedness and local path connectedness from the two original
kernels. The original geometric Borel application below now identifies these kernels
and constructs the continuous lifted Cartan projection on the original inverse
images under every covering. The actual lifted split logarithm, spherical
constituent and real invariant-form comparison, and common finite central-cover
construction remain.

**Proposition (the original split Cartan projection kernel).** Let
\(\mathbf T\) be a split real torus, put \(T=\mathbf T(\mathbb R)\) and
\(\mathfrak t=\operatorname{Lie}(T)\), and let \(j:T\to G\) be an injective
homomorphism. Let \(M\leq G\) be discrete, let \(m:T\to M\) be continuous,
and suppose a smooth additive logarithm \(\ell:T\to\mathfrak t\) satisfies
\[
m(t)\,j(\exp\ell(t))=j(t)\qquad(t\in T).
\]
Then the exponential restricts to a homeomorphism
\[
\mathfrak t\xrightarrow{\ \sim\ }\ker m
\]
whose inverse is \(\ell|_{\ker m}\). Consequently \(\ker m\) is
contractible, simply connected, and locally path connected.

**Proof.** The map \(X\mapsto m(\exp X)\) is continuous from the real
vector space \(\mathfrak t\) to the discrete group \(M\). It is constant
by connectedness and has value \(1\) at zero. Thus the exponential takes
values in \(\ker m\). For \(t\in\ker m\), the factor identity and
injectivity of \(j\) give \(\exp\ell(t)=t\). Applying this identity to
\(t=\exp X\) and using injectivity of the split-torus exponential gives
\(\ell(\exp X)=X\). The exponential and logarithm are continuous, so
they define the asserted homeomorphism. The three topological properties
follow from the corresponding properties of a real vector space.
\(\square\)

**Corollary.** Under the original hypotheses for the split Cartan logarithm,
that logarithm and finite projection can be chosen with the same original
factor and component identities and with contractible, simply connected,
locally path-connected projection kernel.

**Proof.** The original compact Cartan is finite by the compact-intersection
theorem and is discrete as a finite subgroup of a Hausdorff real-point group.
The original closed torus inclusion is injective. Apply the proposition to
the original finite projection, smooth logarithm, and factor identity.
\(\square\)

**Proposition (the original unipotent projection kernel).** Let
\(\mathbf B\) be the original
[[node:unitary_shimura.cocharacter_conjugation|cocharacter filtration subgroup]]
of an affine real algebraic group of finite type. Let
\(p:\mathbf B\to\mathbf T\) and \(s:\mathbf T\to\mathbf B\) be algebraic
homomorphisms with \(p\circ s=\operatorname{id}_{\mathbf T}\), and suppose
\(s\circ p\) is the original cocharacter specialization. Then the kernel
of \(p:\mathbf B(\mathbb R)\to\mathbf T(\mathbb R)\) is contractible,
simply connected, and locally path connected.

**Proof.** The algebraic kernel of \(s\circ p\) is the original smooth
connected unipotent specialization kernel. Its real-point inclusion is a
closed embedding and has image exactly the kernel of the real-point
specialization homomorphism. The exponential and its smooth logarithm
identify these unipotent real points with a real vector space. Hence the
three asserted topological properties hold for the specialization kernel
with its actual subgroup topology. Finally, the section identity makes
\(s\) injective on real points, so
\(\ker(s\circ p)=\ker p\). This gives the assertion for the original
projection kernel. \(\square\)

**Corollary (topology and retraction for the original inducing factors).**
Under the original filtration-inducing-factor hypotheses, the original
finite Cartan projection \(m:B\to M\) and smooth split logarithm can be
chosen with all their original factor and component identities, with
\(m|_M=\operatorname{id}_M\), and with contractible, simply connected,
locally path-connected kernel.

**Proof.** Use the original split Cartan factors supplied by the preceding
torus-kernel corollary. The original closed Borel inclusion identifies its
real-point group homeomorphically with the prescribed inducing subgroup.
Under this identification, the finite inducing projection is the composite
of the original torus projection and the finite torus projection. The
algebraic torus section supplies a continuous homomorphic section of the
first projection. The two preceding propositions prove contractibility and
local path connectedness of its two kernels. The product homeomorphism
therefore proves the same properties, and hence simple connectedness, for
the actual finite inducing kernel. Finally, the original compact Cartan
has exponent dividing two and lies in the original split torus. Apply the
split-torus factorization retraction theorem to the same factors and torus
section to obtain \(m|_M=\operatorname{id}_M\). \(\square\)

**Corollary (the original geometric Borel under a covering).** Under the
original geometric Borel, split Cartan, and nontrivial integrated rank-one
hypotheses of the inducing-factor theorem, its finite Cartan projection
and smooth split logarithm can be chosen with all the original section,
factor, component, and positive-root differential identities. The same
finite projection is a retraction and has contractible, simply connected,
locally path-connected kernel. For every covering homomorphism
\(q:\widehat G\to G\), this projection has a continuous lifted retraction
\[
\widehat m:q^{-1}(B)\longrightarrow q^{-1}(M),\qquad
q\circ\widehat m=m\circ q.
\]

**Proof.** The original geometric Borel filtration theorem supplies the
actual algebraic torus section and projection and the positive-root
differential identity. Apply the strengthened original inducing-factor
theorem to these maps. It proves the stated retraction and kernel topology
for the same finite projection and logarithm. The original-subgroup
covering projection theorem then constructs the lifted retraction on the
actual inverse-image subgroups. \(\square\)

The original torus homeomorphism, unipotent projection-kernel topology,
strengthened original inducing-factor theorem, and geometric Borel covering
application are checked. The latter retains the original positive-root
inclusion differential and gives a lifted Cartan retraction on the actual
inverse-image subgroups under every ambient covering. No connectedness or
simple-connectedness hypothesis on the inducing kernel is added. The
full split centre and empty root system are retained. The split logarithm
under the actual covering differential, the distinguished spherical
constituents and their real invariant forms, and the common-cover
local-isomorphism application remain to be completed.

**Proposition (the lifted positive split Cartan).** Let \(T\) be the real
point group of a split real algebraic torus, let \(G\) and \(\widehat G\)
be finite-dimensional real Lie groups, and let \(j:T\to G\) be an injective
smooth homomorphism. Let \(q:\widehat G\to G\) be a smooth covering
homomorphism whose differential is invertible. Write \(d=dq_1\) and
\(u=dj_1\), and put
\[
\widehat a(X)=\exp_{\widehat G}(d^{-1}uX)
\qquad (X\in\operatorname{Lie}(T)).
\]
Then \(\widehat a\) is a smooth injective homomorphism from the additive
group \(\operatorname{Lie}(T)\) to \(\widehat G\), and
\[
q(\widehat a(X))=j(\exp_T X).
\]
It is the unique continuous lift of the map \(X\mapsto j(\exp_T X)\)
that takes zero to the identity. Its image is called the lifted positive
split Cartan subgroup.

**Proof.** Naturality of the exponential gives the displayed projection
identity. The exponential of a split real torus is a homomorphism from its
additive Lie algebra. Consequently the two continuous maps
\((X,Y)\mapsto\widehat a(X+Y)\) and
\((X,Y)\mapsto\widehat a(X)\widehat a(Y)\) have equal compositions with
\(q\). They agree at \((0,0)\), so uniqueness of lifts on the connected
product Lie algebra proves their equality. Smoothness follows from the
smooth exponential and the linear map \(d^{-1}u\). Injectivity follows by
applying \(q\), then injectivity of \(j\) and of the split-torus
exponential. The same uniqueness theorem proves uniqueness of the lift.
\(\square\)

**Proposition (the logarithm in the actual covering Cartan).** Retain the
preceding hypotheses. Put
\(\mathfrak a=u(\operatorname{Lie}(T))\) and
\(\widehat{\mathfrak a}=d^{-1}(\mathfrak a)\), as Lie subalgebras of
the original ambient Lie algebras. Fix the original linear equivalence
\(c:\operatorname{Lie}(T)\xrightarrow{\sim}V\). There is a linear equivalence
\[
e:\widehat{\mathfrak a}\longrightarrow V,
\qquad e=c\circ u^{-1}\circ d.
\]
Here \(u^{-1}\) denotes the inverse of \(u\) onto its image.
For every subgroup \(B\leq G\) and every additive logarithm
\(\ell:B\to V\), define
\[
\widehat\ell(b)=e^{-1}\ell(q(b))
\qquad (b\in q^{-1}(B)).
\]
This is an additive homomorphism, and its actual ambient exponential is
\[
\exp_{\widehat G}(\widehat\ell(b))
=\widehat a\bigl(c^{-1}\ell(q(b))\bigr).
\]
Moreover
\[
d\widehat\ell(b)=u\bigl(c^{-1}\ell(q(b))\bigr).
\]
Thus the same logarithm is identified through the actual covering
differential and exponentiates to the lifted positive Cartan factor.

**Proof.** If \(uX=0\), exponential naturality gives
\(j(\exp_T X)=1\). Injectivity of \(j\) and of the original torus
exponential gives \(X=0\). Hence \(u\) is injective. Restricting the Lie
equivalence \(d\) to its inverse image of \(\mathfrak a\), then using
the inverse of \(u\) onto \(\mathfrak a\), gives the asserted linear
equivalence \(e\). The definition of \(\widehat\ell\) gives the
differential identity. Applying \(d^{-1}\) to that identity and using
the definition of \(\widehat a\) proves the exponential identity.
Additivity follows from the linearity of \(e^{-1}\) and additivity of
the original logarithm. \(\square\)

**Proposition (normalized principal series in the covering Cartan).**
Retain the preceding hypotheses, and assume that \(q\) is surjective.
Suppose that \(G\) is split reductive, that \(j(T)\) is a split Cartan,
that \(K\) is a compatible maximal compact subgroup, and that \(B\) is
the chosen minimal parabolic. Put \(M=j(T)\cap K\), and let
\(m:B\to M\) and \(\ell:B\to V\) be the original Cartan projection
and additive logarithm. Suppose that \(m\) is continuous and retracts
onto \(M\), and that \(\ker m\) is simply connected and locally path
connected. Put \(\widehat B=q^{-1}(B)\),
\(\widehat K=q^{-1}(K)\) and \(\widehat M=q^{-1}(M)\).
Then the lifted Cartan projection \(\widehat m\) and the logarithm
\(\widehat\ell\) can be chosen as above, with
\[
q\widehat m=mq,\qquad e\widehat\ell=\ell q.
\]
For every finite-dimensional complex representation \(\delta\) of \(M\),
the chosen positive root system \(\Phi^+\) in \(V^*\), and every
complex parameter \(\nu\in\operatorname{Hom}_{\mathbb R}(V,\mathbb C)\),
literal pullback of functions gives
\[
q^*:I_G(\delta,\nu)\longrightarrow
I_{\widehat G}(\delta\circ q,\nu\circ e),
\qquad (q^*f)(x)=f(q(x)),
\]
where the roots on the right are \(\{\alpha\circ e:\alpha\in\Phi^+\}\).
This is an equivalence of the original smooth compact-finite principal
series, intertwining the compact actions and the actual complexified
covering differential. The logarithm on the right has the exponential
identity in the preceding proposition.

**Proof.** The covering retraction theorem gives \(\widehat m\) on the
actual inverse-image subgroups. The preceding proposition supplies
\(e\), \(\widehat\ell\), and their differential and exponential
identities. Hence the two normalized inducing representations agree
under pullback. Indeed, precomposition with the linear equivalence
\(e\) is injective on roots, so the half-sum of the positive roots also
pulls back by \(e\). Apply the already proved smooth finite induced
pullback theorem and its differential identity. The resulting map is
literal function pullback and uses the same constructed projections and
logarithms for every parameter. \(\square\)

**Corollary (the original geometric Borel principal series under a covering).**
Under the original geometric Borel, split Cartan and integrated rank-one
hypotheses of the preceding Borel theorem, retain its original finite
Cartan projection, logarithm, algebraic section and projection, component
identities, and positive-root inclusion differential. For every surjective
smooth covering homomorphism which is a local diffeomorphism, these same
maps satisfy the preceding principal-series comparison in the actual
covering Cartan. The lifted logarithm has the displayed covering-differential
and positive-factor exponential identities. The conclusion holds for every
scalar inducing character, every positive root set, and every parameter.
No connectedness assumption on the original inducing kernel and no
commutation assumption on the logarithms is required.

**Proof.** The original geometric Borel theorem gives the original maps
and proves the retraction identity and the required simple connectedness
and local path connectedness of their actual kernel. The original torus
inclusion is a closed immersion, so its real-point map is injective and
continuous. That homomorphism is smooth in the original Lie structures.
Apply the preceding proposition to these same maps and the actual
inverse-image subgroups. All its hypotheses on the original inducing
kernel are therefore conclusions of the original Borel theorem.
\(\square\)

**Definition.** Let \(K\) be a group, let \(\mathfrak g\) be a real Lie
algebra, and let \(V\) be a complex vector space with a representation
\(\pi:K\to\operatorname{GL}_{\mathbb C}(V)\) and a complex Lie algebra
action \(D:\mathfrak g_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)\),
where \(\mathfrak g_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak g\).
The joint action algebra is the unital complex subalgebra of
\(\operatorname{End}_{\mathbb C}(V)\) generated by the images of \(\pi\)
and \(D\). A simple subquotient for this algebra is spherical if its
\(K\)-fixed space is nonzero. The representation has a distinguished
spherical constituent if there is exactly one isomorphism class of
spherical simple subquotients and the fixed space of that constituent has
dimension one. A subquotient is unitarizable if it admits a positive
definite Hermitian form \(h\), invariant under \(K\), for which
\[
h(D(1\otimes X)v,w)+h(v,D(1\otimes X)w)=0
\]
for every \(X\in\mathfrak g\) and every pair of vectors \(v,w\) in
the subquotient.

**Lemma (the trivial type under a surjection).** Let \(K\) and
\(\widehat K\) be groups, let \(q:\widehat K\to K\) be surjective,
and let \(\pi\) be a representation of \(K\) on a complex vector space
\(W\). Give \(\mathbb C\) the trivial action of each group. Restriction
gives a complex linear isomorphism
\[
\operatorname{Hom}_K(\mathbb C,W)
\xrightarrow{\sim}
\operatorname{Hom}_{\widehat K}(\mathbb C,W),
\]
where \(\widehat K\) acts on \(W\) through \(\pi\circ q\). This map
and its inverse retain the same underlying complex linear map.

**Proof.** A complex linear map \(f:\mathbb C\to W\) intertwines the
trivial \(\widehat K\)-action precisely when
\(\pi(q(k))f(z)=f(z)\) for every \(k\in\widehat K\) and
\(z\in\mathbb C\). Surjectivity makes this equivalent to the
intertwining identity for every element of \(K\). Thus the two
intertwining spaces consist of exactly the same complex linear maps,
with the same addition and scalar multiplication. \(\square\)

**Lemma (distinguished spherical subquotients for a fixed algebra).**
Let \(A\) be a unital complex algebra, let \(V\) be a left
\(A\)-module, and let \(\kappa:K\to A^\times\) be a group
homomorphism. Retain the preceding surjection \(q:\widehat K\to K\),
and let each group act on \(V\) through its indicated homomorphism to
\(A^\times\). Consider the assertion that there is a simple
\(A\)-subquotient of \(V\) with a one-dimensional fixed space and
that every simple \(A\)-subquotient with a nonzero fixed vector is
isomorphic to that subquotient. This assertion holds for \(K\) if and
only if it holds for \(\widehat K\).

**Proof.** The original algebra \(A\), its action on \(V\), and all
\(A\)-submodules and quotients are unchanged. Apply the preceding
lemma to each original quotient. It preserves the dimensions of the
trivial-type intertwining spaces, and it preserves whether such a space
contains a nonzero map. Existence, the dimension-one condition, and the
uniqueness assertion therefore agree in both directions. \(\square\)

**Lemma (the distinguished spherical property under a module equivalence).**
Let \(A\) be a unital complex algebra, let \(V,W\) be left
\(A\)-modules, let \(F:V\xrightarrow{\sim}W\) be an \(A\)-linear
isomorphism, and let \(\kappa:K\to A^\times\) be a group homomorphism.
The distinguished spherical simple-subquotient assertion in the
preceding lemma holds for \(V\) if and only if it holds for \(W\).

**Proof.** The assignments \(P\mapsto F(P)\) and
\(S\mapsto F^{-1}(S)\) are mutually inverse identifications of the
original submodule lattices. For every pair \(N\subseteq P\), the
induced map \(P/N\to F(P)/F(N)\) is an \(A\)-linear isomorphism.
It preserves simplicity and intertwines the \(K\)-actions. Thus the
fixed spaces, their dimensions, and the isomorphism classes of all
spherical simple subquotients correspond in both directions.
\(\square\)

**Lemma (the distinguished spherical property under an algebra equivalence).**
Let \(A,B\) be unital complex algebras, let
\(E:A\xrightarrow{\sim}B\) be a complex algebra isomorphism, and let
\(V,W\) be left modules over \(A,B\), respectively. Suppose that an
additive bijection \(F:V\to W\) satisfies
\[
F(av)=E(a)F(v)\qquad(a\in A,\ v\in V).
\]
Let \(\kappa_A:K\to A^\times\) and
\(\kappa_B:K\to B^\times\) satisfy
\(E(\kappa_A(k))=\kappa_B(k)\) for every \(k\in K\).
Then the distinguished spherical simple-subquotient assertion holds for
the original \(A\)-module \(V\) if and only if it holds for the original
\(B\)-module \(W\).

**Proof.** The surjectivity of \(E\) implies that \(F\) and \(F^{-1}\)
identify the two submodule lattices: for \(b=E(a)\), stability of
\(P\subseteq V\) under \(a\) gives stability of \(F(P)\) under \(b\).
Each resulting quotient bijection is semilinear through \(E\).
Since \(E\) fixes complex scalars, this quotient bijection is complex
linear. The identity for the two homomorphisms \(\kappa_A,\kappa_B\)
shows that it intertwines the compact actions. Simplicity, fixed-space
dimension, and uniqueness among spherical simple subquotients therefore
transfer in both directions. \(\square\)

**Proposition (spherical constituents and real invariant forms).** Let
\(K\) and \(\widehat K\) be groups, and let
\(q_K:\widehat K\to K\) be surjective. Let \(\mathfrak g\) and
\(\widehat{\mathfrak g}\) be real Lie algebras and let
\(r:\widehat{\mathfrak g}\xrightarrow{\sim}\mathfrak g\) be a real
Lie algebra isomorphism. Write \(c=\operatorname{id}_{\mathbb C}\otimes r\).
Let \((\pi,D,V)\) and \((\widehat\pi,\widehat D,\widehat V)\) be
representations as in the definition. Suppose that a complex linear
isomorphism \(F:V\xrightarrow{\sim}\widehat V\) satisfies
\[
F\pi(q_K(k))=\widehat\pi(k)F,
\qquad FD(cZ)=\widehat D(Z)F
\]
for every \(k\in\widehat K\) and
\(Z\in\widehat{\mathfrak g}_{\mathbb C}\).
Then one representation has a distinguished spherical constituent if
and only if the other does. Their distinguished spherical constituents
are identified by the induced subquotient equivalence, and one is
unitarizable if and only if the other is unitarizable. All subquotients
in this assertion are taken for their original joint action algebras.

**Proof.** Let \(A\) and \(\widehat A\) be the two joint action algebras.
Conjugation \(a\mapsto FaF^{-1}\) identifies their compact generators
because \(q_K\) is surjective. It identifies their Lie algebra generators
because \(c\) is bijective. Therefore conjugation restricts to a unital
complex algebra isomorphism \(A\xrightarrow{\sim}\widehat A\).

Consequently \(U\mapsto F(U)\) identifies the lattices of submodules of
the two original representations. For every pair \(N\subseteq U\) of
\(A\)-submodules, the induced map
\[
U/N\longrightarrow F(U)/F(N)
\]
is a linear isomorphism intertwining the corresponding compact and Lie
actions. The lattice identification proves that one quotient is simple
if and only if the other is simple. Surjectivity of \(q_K\) identifies
their fixed spaces, including their dimensions. Thus sphericality,
existence of a spherical simple subquotient, uniqueness of its
isomorphism class, and the dimension-one condition all transfer in both
directions.

Let \(E\) be the resulting equivalence of distinguished constituents.
A Hermitian form \(h\) on the first constituent corresponds to the form
\(\widehat h\) defined by
\(\widehat h(Ev,Ew)=h(v,w)\). Positivity and nondegeneracy are preserved
because \(E\) is bijective. The compact intertwining identity and
surjectivity of \(q_K\) identify compact invariance in both directions.
Finally \(c(1\otimes X)=1\otimes rX\), and \(r\) is surjective.
The infinitesimal intertwining identity therefore identifies the
infinitesimal invariance identity for every real Lie algebra element on each
side. This proves the equivalence of unitarizability. \(\square\)

**Proposition (the original geometric factors with their kernel topology).**
Under the original hypotheses for the geometric Borel smooth-factor
theorem, its witnesses can be chosen to retain simultaneously the original
algebraic torus section and projection, their original finite and positive
factor identity, the component identities, and the original positive-root
inclusion differential. The same finite Cartan map is a retraction and
has contractible, simply connected, locally path-connected kernel. The
same inducing maps admit the smooth global Borel and compact factors of
the original global-factor theorem.

**Proof.** Begin with the strengthened original geometric Borel kernel
theorem. Its finite Cartan map and logarithm have the same factor and
component identities used in the original global-factor proof. Its
positive-root differential gives the same tangent complement to the
compact inclusion differential. The original global-factor proof therefore
applies to these same maps. Retain the algebraic section, projection and
differential conclusions, together with the already proved kernel
properties, when recording the global factors. \(\square\)

**Lemma (the original spherical family from global factors).** Let
\(G\) be a finite-dimensional real Lie group, let \(K\leq G\) be
compact, and suppose that \(G=BK\) admits the original smooth global
factor maps. Let \(M=B\cap K\) be finite of exponent dividing two,
and let \(m:B\to M\) and \(\ell:B\to V\) be the original continuous
finite Cartan map and smooth additive logarithm. For every inducing
parameter, the original normalized principal series with trivial
finite Cartan representation is smooth locally finite under \(K\),
has a one-dimensional \(K\)-fixed space, and has a distinguished
spherical constituent for its original complex infinitesimal action.

**Proof.** For \(x\in B\cap K\), additivity gives
\(2\ell(x)=\ell(x^2)=0\), hence \(\ell(x)=0\). The original scalar
inducing action is therefore trivial on the compact intersection.
The original smooth compact realization identifies the fixed space
with the constant functions, which form a one-dimensional space.
Smooth local finiteness follows from the original smooth compact
realization. The existing multiplicity-one distinguished-subquotient
theorem applies to the original differentiated action and gives the
asserted spherical constituent. \(\square\)

**Corollary (the spherical covering comparison for the original families).**
Retain the hypotheses of the normalized principal-series covering
proposition, with the trivial finite Cartan representation. Assume that
the original base principal series has a distinguished spherical
constituent for every parameter. Then the same constructed Cartan maps,
chosen once for all parameters, give a distinguished spherical
constituent of every covering principal series. Literal function pullback
identifies the original spherical constituents and their real invariant
Hermitian-form conditions. In particular,
\[
\nu\in\operatorname{CS}(G)
\quad\Longleftrightarrow\quad
\nu\circ e\in\operatorname{CS}(\widehat G),
\]
where each complementary-series set consists of the parameters for which
its own original spherical constituent is unitarizable.

**Proof.** Surjectivity of the covering projection implies surjectivity
of its restriction \(q^{-1}(K)\to K\). Apply the preceding proposition
to the inverse of literal principal-series pullback and to the actual
real covering differential and its complexification. The Cartan maps and
their parameter identification are those already constructed, and are
independent of the inducing parameter. This proves the assertion for
every parameter and hence the displayed equality of conditions.
\(\square\)

**Proposition (common connected central coverings).** Let \(G_1\) and
\(G_2\) be connected finite-dimensional real Lie groups, and let
\(L:\mathfrak g_1\xrightarrow{\sim}\mathfrak g_2\) be an isomorphism
of their real Lie algebras. There exist a connected real Lie group
\(E\) and surjective smooth covering homomorphisms
\(p_i:E\to G_i\), for \(i=1,2\), such that
\[
\ker p_i\subseteq Z(E),\qquad
dp_2=L\circ dp_1.
\]
Each \(dp_i\) is an isomorphism, and
\((p_1,p_2):E\to G_1\times G_2\) is injective.

**Proof.** The graph
\[
\{(X,LX):X\in\mathfrak g_1\}
\]
is a Lie subalgebra of \(\mathfrak g_1\oplus\mathfrak g_2\).
Let \(E\) be its connected immersed integration in \(G_1\times G_2\),
with its intrinsic Lie group topology. The inclusion of this immersed
subgroup is injective. Its projections have differentials equal to the
two projections of the graph. The first differential is an isomorphism;
the second is its composition with \(L\), and is therefore also an
isomorphism. The inverse function theorem and translation imply that
both projections are local diffeomorphisms. Their images are open
subgroups of connected groups, so both projections are surjective. A
surjective local homeomorphism which is a homomorphism of topological
groups is a covering map.

Fix \(k\in\ker p_i\). Conjugation defines a continuous map
\(E\to\ker p_i\), \(x\mapsto xkx^{-1}\). The target is discrete,
whereas \(E\) is connected. The map is therefore constant, with value
\(k\). Thus \(k\in Z(E)\). The differential identity and injectivity
of the pair of projections follow from the graph construction.
\(\square\)

**Proposition (lifting the original positive Cartan).** Let
\(q:\widehat G\to G\) be a smooth covering homomorphism which is a
local diffeomorphism between finite-dimensional real Lie groups. Let
\(\mathfrak a\subseteq\mathfrak g\) be a Lie subalgebra, let
\(V\) be a finite-dimensional real vector space, and let
\(c:\mathfrak a\xrightarrow{\sim}V\) be a linear isomorphism.
Suppose that
\[
a:V\longrightarrow G,\qquad a(X)=\exp_G(c^{-1}X),
\]
is an injective homomorphism from the additive group of \(V\).
Write \(r=dq\) and
\(\widehat{\mathfrak a}=r^{-1}(\mathfrak a)\). Then
\[
\widehat a(X)=\exp_{\widehat G}(r^{-1}(c^{-1}X))
\]
is the unique continuous lift of \(a\) taking zero to the identity.
It is a smooth injective homomorphism. The map
\[
\widehat c:\widehat{\mathfrak a}\xrightarrow{\sim}V,
\qquad \widehat c(Y)=c(rY)
\]
is a linear isomorphism. For every subgroup \(B\leq G\) and every
homomorphism \(\ell:B\to V\), the homomorphism
\[
\widehat\ell:q^{-1}(B)\longrightarrow\widehat{\mathfrak a},
\qquad \widehat\ell(b)=\widehat c^{-1}(\ell(qb))
\]
satisfies
\[
\exp_{\widehat G}(\widehat\ell(b))=\widehat a(\ell(qb)).
\]

**Proof.** The inverse function theorem implies that \(r\) is a Lie
algebra isomorphism. Exponential naturality gives
\(q(\widehat a(X))=a(X)\), and the displayed exponential formula gives
smoothness and \(\widehat a(0)=1\). The two maps
\[
(X,Y)\longmapsto\widehat a(X+Y),\qquad
(X,Y)\longmapsto\widehat a(X)\widehat a(Y)
\]
have equal compositions with \(q\) and agree at \((0,0)\).
Uniqueness of lifts from the connected space \(V\times V\) proves
their equality. Injectivity follows by composition with \(q\), and
uniqueness of the identity-preserving lift follows from the same lifting
uniqueness theorem on \(V\). The restriction of \(r\) maps
\(r^{-1}(\mathfrak a)\) isomorphically onto \(\mathfrak a\), proving
the assertion about \(\widehat c\). The definition of
\(\widehat\ell\) is a composition of additive homomorphisms. Its
exponential identity follows from the formula for \(\widehat a\).
\(\square\)

**Corollary (comparison in positive Cartan coordinates).** The preceding
normalized principal-series, distinguished spherical constituent, and
complementary-series comparisons hold when the original Cartan is
specified by \(\mathfrak a\), \(c\), and \(a\) as in the proposition
on lifting the original positive Cartan. In particular, these comparisons
do not require the entire real split torus to be contained in the base
group. The parameter map is the dual of
\(\widehat c:\widehat{\mathfrak a}\xrightarrow{\sim}V\), and the
target family uses its own original inverse-image subgroups and actions.

**Proof.** Construct the inverse-image finite Cartan retraction by the
original retraction lifting theorem. Construct the inverse-image Cartan
logarithm by the preceding proposition. These maps satisfy the same
commuting identities required by literal normalized principal-series
pullback. The proof of the principal-series comparison therefore
applies. The original compact projection is surjective, and the actual
covering differential is a real Lie algebra isomorphism. The proposition
on distinguished spherical constituents and real invariant forms gives
the constituent and unitarity assertions. Applying this assertion to
each parameter gives the equality of the complementary-series sets.
\(\square\)

**Lemma (the original inducing kernel on the identity component).** Let
\(B,M\leq G\) be subgroups of a topological group, with \(M\subseteq B\).
Let \(m:B\to M\) be a continuous retraction with simply connected,
locally path-connected kernel. Suppose that \(m(B\cap G^0)\subseteq
M\cap G^0\), where \(G^0\) is the identity component. The restriction
\[
m_0:B\cap G^0\longrightarrow M\cap G^0
\]
is a continuous retraction, and the original inclusion identifies
\(\ker m_0\) homeomorphically with \(\ker m\). In particular,
\(\ker m_0\) is simply connected and locally path connected.

**Proof.** The component-preservation hypothesis defines the stated
restriction and continuity follows from the subspace topologies.
The retraction identity is the original identity restricted to
\(M\cap G^0\). Simple connectedness implies connectedness of
\(\ker m\). Its image in \(G\) is connected and contains the
identity, and is therefore contained in \(G^0\). Thus every element of
\(\ker m\) belongs to the domain of \(m_0\). Both kernels consist of
the same original ambient elements, with the same subspace topology.
The claimed homeomorphism and its topological consequences follow.
\(\square\)

**Lemma (the original positive Cartan on an open subgroup).** Retain
\(\mathfrak a,c,a,V\) from the proposition on lifting the positive
Cartan. Then \(a(V)\subseteq G^0\). Let \(S\leq G\) be open and
contain \(a(V)\). Write \(\iota:S\hookrightarrow G\),
\(\mathfrak a_S=(d\iota)^{-1}(\mathfrak a)\), and
\(c_S=c\circ d\iota|_{\mathfrak a_S}\). Then \(c_S\) is a linear
isomorphism and the original restricted homomorphism \(a_S:V\to S\)
satisfies
\[
a_S(X)=\exp_S(c_S^{-1}X).
\]

**Proof.** For every \(X\in V\), the path
\(t\mapsto\exp_G(t c^{-1}X)\), for \(0\leq t\leq1\), joins the
identity to \(a(X)\). Hence \(a(X)\in G^0\). Openness of \(S\)
makes \(d\iota\) a Lie algebra isomorphism, proving the assertion
about \(c_S\). Exponential naturality gives
\[
\iota(\exp_S(c_S^{-1}X))=\exp_G(c^{-1}X)=a(X).
\]
The inclusion \(\iota\) is injective, so the displayed identity implies
the asserted formula in \(S\). \(\square\)

**Lemma (adjoint-stable finite-dimensional actions).** Let \(W\) be a
finite-dimensional complex Hermitian space and let
\(A\subseteq\operatorname{End}_{\mathbb C}(W)\) be a unital complex
subalgebra closed under the Hermitian adjoint. Then \(W\) is semisimple
as an \(A\)-module.

**Proof.** Let \(U\subseteq W\) be an \(A\)-submodule. For
\(v\in U^\perp\), \(u\in U\), and \(a\in A\),
\[
\langle u,av\rangle=\langle a^*u,v\rangle=0,
\]
because \(a^*\in A\) and \(a^*u\in U\). Thus \(U^\perp\) is an
\(A\)-submodule. Finite-dimensional orthogonal decomposition gives
\(W=U\oplus U^\perp\). Every submodule therefore has a complement,
which is the semisimplicity assertion. \(\square\)

**Lemma (trace separation of the centre).** Let \(L\) be a real vector
space, let \(Z,D\subseteq L\) be subspaces with \(L=Z+D\), and let
\(T:L\to F\) be linear. Suppose that \(T(D)=0\) and that the
restriction \(T|_Z\) is injective. Then \(\ker T=D\). Every linear
functional \(\lambda:L\to\mathbb R\) vanishing on \(D\) has the
form \(\lambda=\Lambda\circ T\) for some linear functional
\(\Lambda:F\to\mathbb R\).

**Proof.** The inclusion \(D\subseteq\ker T\) is assumed. If
\(X\in\ker T\), write \(X=Z_0+D_0\) with \(Z_0\in Z\) and
\(D_0\in D\). Then \(T(Z_0)=T(X)-T(D_0)=0\), so \(Z_0=0\)
by injectivity. Hence \(X\in D\). The functional \(\lambda\)
descends to \(L/D\), which \(T\) identifies with its image. Extend
the resulting functional on \(T(L)\) to \(F\) by extending a vector
space basis. This gives \(\Lambda\). \(\square\)

**Lemma (scalar actions with determinant one).** Let \(S\) be a
subgroup of a group \(E\). Let \((\rho_i,W_i)_{i\in I}\) be a finite
family of nonzero finite-dimensional complex representations whose
restrictions to \(S\) are jointly faithful. Suppose that, for every
\(s\in S\) and every \(i\in I\), \(\rho_i(s)\) is scalar and
\(\det\rho_i(s)=1\). Then \(S\) is finite.

**Proof.** Put \(d_i=\dim_{\mathbb C}W_i>0\), and write
\(\rho_i(s)=\lambda_i(s)\operatorname{id}_{W_i}\). The determinant
identity gives \(\lambda_i(s)^{d_i}=1\). The map
\[
S\longrightarrow\prod_{i\in I}\{z\in\mathbb C:z^{d_i}=1\},
\qquad s\longmapsto(\lambda_i(s))_{i\in I},
\]
is injective by joint faithfulness. Each factor is finite because a
nonzero polynomial has finitely many roots. Therefore \(S\) is finite.
\(\square\)

**Proposition (finiteness of the two graph kernels for split linear groups).**
Let \(G_1,G_2\) be the identity components of the real points of
connected split reductive algebraic groups. Let
\(L:\mathfrak g_1\xrightarrow{\sim}\mathfrak g_2\) be a real Lie
algebra isomorphism. Both kernels of the connected graph covering
constructed above are finite.

**Proof.** Write \(p_i:E\to G_i\) for the graph projections and
identify the Lie algebra \(\mathfrak e\) of \(E\) with either
\(\mathfrak g_i\) by \(dp_i\). Choose faithful finite-dimensional
real algebraic representations of the two original algebraic groups and
complexify them. Pulling the resulting representations back to \(E\)
gives representations \(\sigma_1,\sigma_2\) which are jointly
faithful. Their differentials are faithful. Each representation is
completely reducible: the semisimple derived Lie algebra acts completely
reducibly by Weyl's theorem, and the split centre acts by commuting
diagonalizable endomorphisms. Accordingly write each representation as a
finite direct sum of nonzero irreducible complex representations.

The Lie algebra \(\mathfrak e\) is reductive. Put
\(Z=Z(\mathfrak e)\) and \(D=[\mathfrak e,\mathfrak e]\), so that
\(\mathfrak e=Z\oplus D\). For each summand of \(\sigma_i\), let
\(t_{i,j}\) denote the trace of its differential. This functional
vanishes on \(D\), because the trace of a commutator is zero. On the
centre the summand acts scalarly by Schur's lemma. The scalar is real:
the original split central torus has real character differentials.
Consequently every \(t_{i,j}\) is real-valued on \(\mathfrak e\).
Faithfulness of \(d\sigma_1\) implies that the family
\((t_{1,j}|_Z)_j\) separates points of \(Z\). Indeed, if all these
traces vanish at \(X\in Z\), then all the scalar actions at \(X\)
vanish, hence \(d\sigma_1(X)=0\) and \(X=0\).

The trace-separation lemma therefore gives real linear functionals
\(\Lambda_j\) such that
\[
t_{2,j}=\Lambda_j\circ(t_{1,1},\ldots,t_{1,r}).
\]
For the corresponding summands of \(\sigma_1\), define smooth
additive characters of \(E\) by
\[
\ell_j(x)=\log|\det\sigma_{1,j}(x)|.
\]
Their differentials are \(t_{1,j}\). For each summand of
\(\sigma_2\), its determinant character and
\[
x\longmapsto
\exp\bigl(\Lambda_j(\ell_1(x),\ldots,\ell_r(x))\bigr)
\]
have the same differential. Both are smooth homomorphisms to
\(\mathbb C^\times\); since \(E\) is connected, they are equal.

If \(x\in\ker p_1\), then \(\sigma_1(x)=1\), so every
\(\ell_j(x)=0\). The equality of determinant characters gives
\(\det\sigma_{2,j}(x)=1\) for every summand. The kernel
\(\ker p_1\) is central in \(E\), so its action on every irreducible
summand of \(\sigma_2\) is scalar. The restrictions of those summands
to \(\ker p_1\) are jointly faithful: an element in their common
kernel lies in both graph kernels, and the graph inclusion is injective.
The scalar-action lemma proves that \(\ker p_1\) is finite.
Interchanging the two indices proves that \(\ker p_2\) is finite.
All central directions occur in the separating trace family, so this
argument also applies when the split centre has positive dimension.
\(\square\)

The last proposition requires further formal proof; the preceding
argument is its mathematical proof, not a completed Lean verification.

**Corollary (comparison through the same common-cover family).** Let
\(V_0,V_1,V_2\) be real Cartan coordinate spaces and let
\(a_i:V_0\xrightarrow{\sim}V_i\), for \(i=1,2\), be their original
coordinate identifications. Suppose that the original spherical families
on the two base groups pull back to one and the same original family on
the common cover, with the actual real differentials, their
complexifications, and surjective compact projections. Suppose that each
base family has its distinguished spherical constituent for every
parameter. Then
\[
\operatorname{CS}(G_1)=
\bigl(\nu\mapsto\nu\circ a_1\circ a_2^{-1}\bigr)^{-1}
\bigl(\operatorname{CS}(G_2)\bigr).
\]

**Proof.** Fix \(\nu\in V_1^*\otimes_{\mathbb R}\mathbb C\) and
put \(\eta=\nu\circ a_1\circ a_2^{-1}\). Then
\(\eta\circ a_2=\nu\circ a_1\), so the two pulled-back parameters
give the same constituent of the common family. The original
surjective spherical comparison identifies unitarizability of this
constituent with unitarizability of the first base constituent and with
unitarizability of the second base constituent. Therefore
\(\nu\in\operatorname{CS}(G_1)\) if and only if
\(\eta\in\operatorname{CS}(G_2)\). This proves the equality.
\(\square\)

**Lemma (the determinant differential).** Let \(n\geq0\) be an integer.
The determinant on \(M_n(\mathbb C)\) is smooth, and its differential
at the identity matrix is the trace. In particular, if
\(A:\mathbb R\to M_n(\mathbb C)\) is differentiable at zero and
\(A(0)=1\), then
\[
\left.\frac{d}{dt}\right|_{t=0}\det A(t)=\operatorname{tr}A'(0).
\]

**Proof.** The determinant is polynomial in the matrix entries and is
therefore smooth. Regard it as an alternating multilinear function of
its rows. For \(X\in M_n(\mathbb C)\), its differential at the
identity applied to \(X\) is
\[
\sum_{i=1}^n\det(1\text{ with row }i\text{ replaced by row }i\text{ of }X).
\]
Write the replacing row as a linear combination of the rows of the
identity. Every summand except the coefficient of row \(i\) has two
equal rows and vanishes. The remaining determinant is \(X_{ii}\).
Thus the differential is \(\sum_i X_{ii}=\operatorname{tr}X\).
The assertion for a differentiable curve follows from the chain rule.
\(\square\)

**Lemma (complex one-parameter characters).** Let \(f:\mathbb R\to
\mathbb C\) satisfy \(f(0)=1\) and
\(f(s+t)=f(s)f(t)\) for all \(s,t\in\mathbb R\). If \(f\) is
differentiable at zero with derivative \(c\in\mathbb C\), then
\[
f(t)=\exp(tc)\qquad(t\in\mathbb R).
\]

**Proof.** Fix \(t\in\mathbb R\). The identity
\(f(t+h)=f(t)f(h)\) shows that \(f\) is differentiable at \(t\)
and \(f'(t)=f(t)c\). Consequently the derivative of
\(g(t)=\exp(-tc)f(t)\) is zero for every real \(t\).
The mean value theorem implies that \(g\) is constant, and
\(g(0)=1\). Multiplying \(g(t)=1\) by \(\exp(tc)\) proves the
assertion. \(\square\)

**Proposition (the original faithful Cartan representation).** Let
\(G\) be a finite-dimensional real Lie group, let \(\theta\) be a
smooth automorphism, and let
\(R:G\to\operatorname{GL}_n(\mathbb R)\) be a faithful smooth
representation satisfying
\[
R(\theta g)=\bigl(R(g)^{-1}\bigr)^{\mathsf T}\qquad(g\in G).
\]
Let \(\mathfrak a\subseteq\mathfrak g\) be a Cartan subalgebra
such that \(d\theta|_{\mathfrak a}=-1\). The original complexified
representation on the standard Hermitian space \(\mathbb C^n\) is
smooth and faithful, its actual differential is faithful, and
\[
\rho(g)^*=\rho(\theta(g^{-1})).
\]
For every \(Z\in Z(\mathfrak g)\), the actual operator
\(d\rho(Z)\) is Hermitian symmetric.

**Proof.** Entrywise scalar extension gives the original complex
matrices \(R(g)\), acting on \(\mathbb C^n\). This is a smooth
representation. Both the scalar extension and the natural matrix
action are faithful, so \(\rho\) is faithful. A faithful smooth
finite-dimensional Lie group representation has injective differential:
if its differential kills \(X\), exponential naturality makes it
trivial on \(\exp(tX)\) for every real \(t\); local injectivity of
the exponential at zero then gives \(X=0\).

The matrices of \(R(g)\) are real. Their Hermitian adjoints are
therefore their transposes. Applying the given Cartan identity to
\(g^{-1}\) proves the displayed adjoint identity. Differentiating
the original inverse-transpose identity gives
\[
dR(d\theta X)=-dR(X)^{\mathsf T}.
\]
Every central Lie algebra element belongs to every Cartan subalgebra.
Hence \(d\theta Z=-Z\), and the last equality implies
\(dR(Z)^{\mathsf T}=dR(Z)\). Its complexification is a real
symmetric matrix, so the original operator \(d\rho(Z)\) is
Hermitian symmetric. \(\square\)

**Proposition (finite graph coverings from the original Hermitian actions).**
Let \(G_1,G_2\) be connected finite-dimensional real Lie groups with
isomorphic Lie algebras. Suppose that each \(G_i\) has a faithful smooth
finite-dimensional complex Hermitian representation \(\rho_i\) with
faithful differential. Suppose that each representation has range closed
under adjoint and that its actual central infinitesimal operators are
Hermitian symmetric. If
\(\mathfrak g_1=Z(\mathfrak g_1)+[\mathfrak g_1,\mathfrak g_1]\),
then the two projections of the connected graph integration have finite
central kernels.

**Proof.** Let \(E\) be the connected graph integration and let
\(p_i:E\to G_i\) be its projections. They are smooth surjective
covering maps with central kernels and injective pair. Their actual
differentials are isomorphisms. Put \(\widehat\rho_i=\rho_i\circ p_i\).
The chain rule for the original orbit maps gives
\[
d\widehat\rho_i=d\rho_i\circ dp_i.
\]
Consequently both pulled-back differentials are faithful. The actual
differentials carry central Lie algebra elements to central elements,
so the original central symmetry assertions also pull back. Surjectivity
of \(p_i\) makes each pulled-back range closed under adjoint. The first
differential identifies the full centre-plus-derived decomposition of
\(\mathfrak g_1\) with that of \(\mathfrak e\).

The subgroup \(\ker p_1\) is killed by \(\widehat\rho_1\).
If two elements of \(\ker p_1\) have the same action under
\(\widehat\rho_2\), faithfulness of \(\rho_2\) gives equality of
their second projections. Their first projections are both the identity,
so injectivity of the pair \((p_1,p_2)\) makes the elements equal.
Thus the second original action is faithful on \(\ker p_1\).
The finiteness theorem for the two original Hermitian representations
proves that \(\ker p_1\) is finite. Interchanging the two
representations proves finiteness of \(\ker p_2\). \(\square\)

**Proposition (the original algebraic groups and the finite common covering).**
Let $\mathbf G_1,\mathbf G_2$ be smooth geometrically connected affine
algebraic groups over $\mathbb R$. For each $i\in\{1,2\}$, let
$\theta_i$ be an algebraic involution whose compact real form
$$
U_i=\{z\in\mathbf G_i(\mathbb C):\theta_i(z)=\overline z\}
$$
is compact. Put $G_i=\mathbf G_i(\mathbb R)$ and
$\mathfrak g_i=\operatorname{Lie}(G_i)$. Suppose that
$\mathfrak a_i\subseteq\mathfrak g_i$ is a Cartan subalgebra and
$d\theta_i|_{\mathfrak a_i}=-1$. For every Lie algebra isomorphism
$L:\mathfrak g_1\to\mathfrak g_2$, there exist a connected real Lie
group $E$ and surjective covering homomorphisms
$$
p_i:E\longrightarrow G_i^\circ
$$
with finite central kernels, such that $(p_1,p_2)$ is injective and
$$
d\iota_2\circ dp_2=L\circ d\iota_1\circ dp_1.
$$
Here $G_i^\circ$ denotes the identity component, and
$\iota_i:G_i^\circ\hookrightarrow G_i$ denotes its inclusion.

**Proof.** Geometric connectedness and smoothness imply that the
complexification has an integral coordinate ring. The separation
theorem for the compact real form therefore applies. The faithful
Cartan realization theorem gives a faithful smooth real representation
$R_i:G_i\to\operatorname{GL}_{n_i}(\mathbb R)$ satisfying
$$
R_i(\theta_i g)=\bigl(R_i(g)^{-1}\bigr)^{\mathsf T}.
$$
Positivity of the derived Cartan form implies that the solvable radical
of $\mathfrak g_i$ is central. Thus
$\mathfrak g_i=Z(\mathfrak g_i)+[\mathfrak g_i,\mathfrak g_i]$.
The preceding faithful Cartan representation proposition supplies the
original faithful complex Hermitian representation and the symmetry
of its full central differential.

The identity component is open, so $d\iota_i$ is an isomorphism.
The involution preserves that component. Consequently restriction
retains faithfulness, closure of the range under adjoint, and symmetry
of the central infinitesimal operators. Apply the finite graph covering
proposition to
$(d\iota_2)^{-1}\circ L\circ d\iota_1$. The differential relation
for its graph is precisely the asserted relation. $\square$

**Lemma (uniqueness of vector characters).** Let $B$ be a group, let
$H\leq B$ have finite index, and let $V$ be a real vector space. If
$f,g:B\to(V,+)$ are group homomorphisms and $f|_H=g|_H$, then $f=g$.

**Proof.** Fix $b\in B$. Among the finitely many left cosets of $H$,
two cosets $b^rH$ and $b^sH$, with $0\leq r<s$, coincide. Hence
$b^{s-r}\in H$. Writing $n=s-r>0$, the homomorphism identities give
$$
nf(b)=f(b^n)=g(b^n)=ng(b).
$$
Multiplication by $n$ is injective on the real vector space $V$.
Therefore $f(b)=g(b)$. Since $b$ was arbitrary, $f=g$. $\square$

**Corollary.** Let $B$ be a finite-dimensional real Lie group with
finitely many connected components. Let $V$ be a real vector space,
and let $f,g:B\to(V,+)$ be group homomorphisms. If
$$
f(\exp X)=g(\exp X)\qquad(X\in\operatorname{Lie}(B)),
$$
then $f=g$.

**Proof.** The identity component is generated by its one-parameter
subgroups. The two characters therefore agree on $B^\circ$. Since
$[B:B^\circ]$ is finite, the preceding lemma applies. $\square$

The Lean proofs corresponding to these last statements are drafts.
All remaining assertions in the selected algebraic category now have
complete proof drafts, and coordinated verification is underway.

**Proposition (compact conjugacy of split Cartans for a fixed involution).**
Let $G$ be a finite-dimensional real Lie group with a smooth Cartan
involution $\theta$ and compact fixed subgroup $K$. Suppose that $G$
has a faithful smooth real representation satisfying the
inverse-transpose Cartan identity. Let $\mathfrak a$ and
$\mathfrak b$ be abelian split Cartan subalgebras of the reductive Lie
algebra $\mathfrak g=\operatorname{Lie}(G)$, both negated by
$d\theta$. Then there exists $u\in K^\circ$ such that
$\operatorname{Ad}(u)\mathfrak a=\mathfrak b$.

**Proof.** Choose $H\in\mathfrak a$ and $J\in\mathfrak b$ with
$Z_{\mathfrak g}(H)=\mathfrak a$ and
$Z_{\mathfrak g}(J)=\mathfrak b$. Such elements exist by the split
root decomposition. The compact adjoint orbit theorem gives
$u\in K^\circ$ such that $\operatorname{Ad}(u)H\in\mathfrak b$.
Since $\mathfrak b$ is abelian, every element of $\mathfrak b$
centralizes $\operatorname{Ad}(u)H$. Therefore
$$
\mathfrak b\subseteq
Z_{\mathfrak g}(\operatorname{Ad}(u)H)
=\operatorname{Ad}(u)\mathfrak a.
$$
Interchanging $\mathfrak a$ and $\mathfrak b$ gives an element
$v\in K^\circ$ with
$\mathfrak a\subseteq\operatorname{Ad}(v)\mathfrak b$.
These inclusions imply both dimension inequalities. The first inclusion
is consequently an equality. $\square$

**Lemma (the positive product and its logarithm).** Let
$\mathfrak s$ be a finite-dimensional real Lie algebra with
nondegenerate Killing form $B$, and let $\theta_1,\theta_2$ be Cartan
involutions. Put $T=\theta_1\circ\theta_2$. Then $T$ has a real
eigenbasis with strictly positive eigenvalues. The linear operator
$D=\log T$, defined on the $\lambda$-eigenspace by multiplication by
$\log\lambda$, is a derivation. There exists $X\in\mathfrak s$
such that $D=\operatorname{ad}X$.

**Proof.** Write
$B_i(Y,Z)=-B(Y,\theta_i Z)$ for $i\in\{1,2\}$. The forms $B_i$
are positive definite and symmetric, and involutivity gives
$$
B_1(Y,TZ)=B_2(Y,Z).
$$
Thus $T$ is symmetric for $B_1$. The real spectral theorem supplies a
$B_1$-orthonormal eigenbasis. For a nonzero eigenvector $Y$ with
eigenvalue $\lambda$, the preceding identity yields
$$
\lambda B_1(Y,Y)=B_2(Y,Y)>0.
$$
Hence $\lambda>0$.

If $TY=\lambda Y$ and $TZ=\mu Z$, bracket preservation gives
$T[Y,Z]=\lambda\mu[Y,Z]$. Consequently
$$
D[Y,Z]=\log(\lambda\mu)[Y,Z]
=[DY,Z]+[Y,DZ].
$$
The equality remains valid when $[Y,Z]=0$. Bilinearity and expansion in
the eigenbasis prove the derivation identity for arbitrary $Y,Z$.
Every derivation of a finite-dimensional Lie algebra with nondegenerate
Killing form is inner. Applying that theorem to $D$ gives the asserted
element $X$. $\square$

**Proposition (inner conjugacy on the original Killing ideal).**
Let $G$ be a finite-dimensional real Lie group, and let
$\mathfrak q\subseteq\operatorname{Lie}(G)$ be an ideal with
nondegenerate Killing form. Suppose that $G$ has a smooth
finite-dimensional linear representation with injective differential.
For every two Cartan involutions $\theta_1,\theta_2$ of
$\mathfrak q$, there exists $Y\in\mathfrak q$ such that the
restriction $A=\operatorname{Ad}(\exp Y)|_{\mathfrak q}$ is a Lie
automorphism and
$$
A\circ\theta_2=\theta_1\circ A.
$$
Moreover, $\exp Y$ belongs to the identity component of $G$.

**Proof.** Let $T=\theta_1\circ\theta_2$. By the preceding lemma,
$\log T=\operatorname{ad}X$ for some $X\in\mathfrak q$.
Put $Y=X/2$. If $TZ=\lambda Z$, then
$[Y,Z]=(\log\lambda)Z/2$. Exponential naturality for the original
linear representation, together with its injective differential,
gives
$$
\operatorname{Ad}(\exp Y)Z=
\exp\bigl(\tfrac12\log\lambda\bigr)Z.
$$
This formula on the eigenbasis shows that the ambient adjoint action
restricts to an invertible endomorphism of $\mathfrak q$. Ambient
bracket preservation makes that restriction a Lie automorphism.

The identity $T\theta_1T=\theta_1$ implies
$T(\theta_1 Z)=\lambda^{-1}\theta_1 Z$. Also
$\theta_2 Z=\lambda\theta_1 Z$. Therefore
$$
\begin{aligned}
A\theta_2 Z
&=\lambda\exp\bigl(-\tfrac12\log\lambda\bigr)\theta_1 Z\\
&=\exp\bigl(\tfrac12\log\lambda\bigr)\theta_1 Z
=\theta_1 A Z.
\end{aligned}
$$
Expansion in the eigenbasis proves the asserted intertwining identity
on $\mathfrak q$. The path $t\mapsto\exp(tY)$ joins the identity to
$\exp Y$, so $\exp Y\in G^\circ$. $\square$

**Proposition (simultaneous compatibility of the original involutions and Cartans).**
Let $\mathfrak g_1,\mathfrak g_2$ be finite-dimensional reductive real
Lie algebras, and let $\mathfrak g_2=\operatorname{Lie}(G_2)$ for a
real Lie group $G_2$. Let $\theta_i$ be involutions of
$\mathfrak g_i$ whose restrictions to the derived ideals are Cartan
involutions. Let $\mathfrak a_i$ be abelian split Cartan subalgebras
with $\theta_i|_{\mathfrak a_i}=-1$. Suppose that $\theta_2$ is the
differential of a smooth group involution $\Theta_2$ with compact
fixed subgroup $K_2$, and that $G_2$ has a faithful smooth real
representation satisfying the inverse-transpose identity for
$\Theta_2$. For every Lie algebra isomorphism
$L:\mathfrak g_1\to\mathfrak g_2$, there exists $g\in G_2^\circ$
such that $L'=\operatorname{Ad}(g)\circ L$ satisfies
$$
L'\theta_1=\theta_2L',\qquad L'(\mathfrak a_1)=\mathfrak a_2.
$$

**Proof.** Every Cartan subalgebra contains the centre. Thus each
$\theta_i$ negates the full centre of $\mathfrak g_i$. Transport
$\theta_1$ through $L$, obtaining
$\eta=L\theta_1L^{-1}$. The original Lie isomorphism restricts to
an isomorphism of the original derived ideals and preserves their
Killing forms. Hence $\eta$ restricts to a Cartan involution on the
derived ideal of $\mathfrak g_2$ and negates its full centre.

The preceding inner conjugacy proposition, applied to the derived
ideal, gives $Y\in[\mathfrak g_2,\mathfrak g_2]$ such that
$C=\operatorname{Ad}(\exp Y)$ satisfies $C\theta_2=\eta C$ on
that ideal. The operator $C$ fixes the centre pointwise, and both
involutions negate the centre. Since a reductive Lie algebra is the
sum of its centre and derived ideal, the same identity holds on all
of $\mathfrak g_2$. Therefore $L_0=C^{-1}L$ intertwines
$\theta_1$ and $\theta_2$.

The image $L_0(\mathfrak a_1)$ is abelian and negated by
$\theta_2$. If $H\in\mathfrak a_1$ has centralizer
$\mathfrak a_1$, then $L_0H$ has centralizer
$L_0(\mathfrak a_1)$. The regular-element form of compact Cartan
conjugacy therefore gives $u\in K_2^\circ$ with
$\operatorname{Ad}(u)L_0(\mathfrak a_1)=\mathfrak a_2$.
Because $\Theta_2(u)=u$, the operator $\operatorname{Ad}(u)$
commutes with $\theta_2$. Consequently
$L'=\operatorname{Ad}(u)L_0$ satisfies both required identities.
Take $g=u(\exp Y)^{-1}$. Both factors belong to $G_2^\circ$, so
$g\in G_2^\circ$. $\square$

**Proposition (connectedness of the original compact inverse image).**
Let $p:E\to G$ be a covering homomorphism of topological groups. Let
$B,K,M\leq G$, let $m:B\to M$ be a continuous homomorphism, and
suppose that $\ker m$ is simply connected and locally path connected.
Suppose that continuous maps $b:G\to B$ and $k:G\to K$ satisfy
$$
g=b(g)k(g),\qquad m(b(g))=1\quad(g\in G),
$$
and $b(x)=1$ for every $x\in K$. Then $p^{-1}(K)$ is a retract of
$E$. In particular, if $E$ is connected, then $p^{-1}(K)$ is connected.

**Proof.** Restrict the covering first to $B$ and then to $\ker m$.
The identity-preserving lifting theorem for a simply connected
topological group gives a continuous homomorphic section. Composing
that section with the original inclusions gives a continuous map
$s:\ker m\to E$ satisfying $s(1)=1$ and $p(s(x))=x$.

For $e\in E$, put
$$
r(e)=s(b(p(e)))^{-1}e.
$$
The assumption $m(b(p(e)))=1$ makes this expression defined. The
original factorization gives
$$
p(r(e))=b(p(e))^{-1}p(e)=k(p(e))\in K.
$$
Thus $r$ is a continuous map from $E$ to the original subgroup
$p^{-1}(K)$. If $e\in p^{-1}(K)$, then $b(p(e))=1$, so $r(e)=e$.
Hence $r$ is a retraction. Its image is all of $p^{-1}(K)$, and the
continuous image of a connected space is connected. $\square$

**Lemma (the original Lie algebra of a covering inverse image).**
Let $p:E\to G$ be a covering homomorphism and local diffeomorphism of
finite-dimensional real Lie groups. Let $S\leq G$ have a Lie group
structure with its inherited topology and smooth inclusion
$i:S\hookrightarrow G$. Give $\widehat S=p^{-1}(S)$ the charts
pulled back through the original restricted covering
$q:\widehat S\to S$. Its original group operations are smooth, its
original inclusion $j:\widehat S\hookrightarrow E$ is smooth, and
$$
dp\circ dj=di\circ dq,\qquad
\operatorname{im}(dj)=(dp)^{-1}(\operatorname{im}(di)).
$$

**Proof.** The local covering charts pull back the original smooth
multiplication and inversion on $S$. They make $q$ a local
diffeomorphism. The identity $p\circ j=i\circ q$ and the local
smooth inverses of $p$ prove that the original inclusion $j$ is smooth.
Differentiating that identity gives the first displayed equality.
Both $dp$ and $dq$ are isomorphisms. The equality therefore implies
the stated identity of images. $\square$

**Corollary (equality of connected original inverse images).**
Let $p_i:E\to G_i$ be covering homomorphisms and local
diffeomorphisms of finite-dimensional real Lie groups. Let
$S_i\leq G_i$ have their inherited topologies and smooth Lie group
inclusions $j_i:S_i\hookrightarrow G_i$. Suppose that each
$p_i^{-1}(S_i)$ is connected and
$$
(dp_1)^{-1}(\operatorname{im}(dj_1))
=(dp_2)^{-1}(\operatorname{im}(dj_2)).
$$
Then $p_1^{-1}(S_1)=p_2^{-1}(S_2)$ as subgroups of the original
group $E$.

**Proof.** Give each original inverse image its pulled-back Lie
structure. The preceding lemma identifies its original inclusion
image at the Lie algebra level with the corresponding displayed
subspace. A connected Lie subgroup is generated by the exponentials
of that inclusion image. The two original inclusion ranges therefore
coincide, which is precisely the asserted subgroup equality. $\square$

**Corollary (the same original compact subgroup on the common covering).**
Let $p_i:E\to G_i$ be covering homomorphisms and local
diffeomorphisms, with $E$ connected. For each $i$, let $\Theta_i$ be
a smooth automorphism of $G_i$ with smooth inverse, and put
$K_i=G_i^{\Theta_i}$. Suppose that the original global factors for
$(G_i,K_i)$ satisfy the hypotheses of the compact retraction
proposition. Suppose that the original inclusions of $K_i$ are
smooth for their inherited Lie group structures. If a Lie algebra
isomorphism $L:\mathfrak g_1\to\mathfrak g_2$ satisfies
$$
dp_2=L\circ dp_1,\qquad L\circ d\Theta_1=d\Theta_2\circ L,
$$
then $p_1^{-1}(K_1)=p_2^{-1}(K_2)$.

**Proof.** The original global factors and original simply connected
inducing kernels make both inverse images connected. The actual Lie
image of $K_i\hookrightarrow G_i$ is the fixed subspace of
$d\Theta_i$. Since $L$ is injective and intertwines the original
involutions, the displayed identities give
$$
dp_1(X)\in\mathfrak g_1^{d\Theta_1}
\quad\Longleftrightarrow\quad
dp_2(X)\in\mathfrak g_2^{d\Theta_2}.
$$
The preceding connected inverse-image comparison proves the equality
of the original subgroups. $\square$

**Lemma (positive translates under a compact reflection action).**
Let $N$ be a compact topological group, let $V$ be a finite-dimensional
real vector space, and let $\sigma:N\to\operatorname{GL}(V)$ be a
representation for which every orbit map is continuous. Let $J$ be an
index set. For every $j\in J$, fix $\alpha_j\in V^*$ and
$H_j\in V$. Suppose that a linear functional $q\in V^*$ satisfies
$q(H_j)>0$ for every $j\in J$, and that for every $j\in J$ there
exists $s_j\in N$ with
$$
\sigma(s_j)Y=Y-\alpha_j(Y)H_j\qquad(Y\in V).
$$
Let $X\in V$ satisfy
$\alpha_j(\sigma(n)X)\ne0$ for every $n\in N$ and $j\in J$.
Then there exists $u\in N$ such that
$\alpha_j(\sigma(u)X)>0$ for every $j\in J$.

**Proof.** The continuous function $n\mapsto q(\sigma(n)X)$ attains
a maximum at some $u\in N$. Put $Y=\sigma(u)X$. For each $j\in J$,
comparison with $s_ju$ gives
$$
q(Y)-\alpha_j(Y)q(H_j)
=q(\sigma(s_ju)X)\leq q(Y).
$$
It follows that $\alpha_j(Y)q(H_j)\geq0$. Since $q(H_j)>0$,
$\alpha_j(Y)\geq0$. The assumed nonvanishing makes the inequality
strict. $\square$

**Corollary.** In the preceding lemma, suppose that the functionals
are taken from a family $(\alpha_i)_{i\in\Phi}$ and that for every
$n\in N$ there is a permutation $\pi_n$ of $\Phi$ satisfying
$$
\alpha_i(\sigma(n)Y)=\alpha_{\pi_n(i)}(Y)
\qquad(i\in\Phi,\ Y\in V).
$$
If $\alpha_i(X)\ne0$ for every $i\in\Phi$, then the required
nonvanishing holds for every selected subfamily. The positive-translate
conclusion consequently holds for that subfamily whenever its
reflection and coroot-positivity hypotheses hold.

**Proof.** Each value $\alpha_i(\sigma(n)X)$ is a member of the
original nonzero family of values at $X$. Apply the lemma. $\square$

**Lemma (the actual adjoint comparison).** Let $p_i:E\to G_i$ be
smooth homomorphisms of real Lie groups. Suppose that $dp_1$ is
surjective and that a Lie algebra isomorphism
$L:\mathfrak g_1\to\mathfrak g_2$ satisfies $dp_2=L\circ dp_1$.
Then, for every $x\in E$,
$$
L\circ\operatorname{Ad}(p_1x)
=\operatorname{Ad}(p_2x)\circ L.
$$

**Proof.** For $Y\in\mathfrak g_1$, choose $X\in\operatorname{Lie}(E)$
with $dp_1(X)=Y$. Naturality of the actual adjoint action gives
$$
\begin{aligned}
L\operatorname{Ad}(p_1x)Y
&=Ldp_1(\operatorname{Ad}(x)X)\\
&=dp_2(\operatorname{Ad}(x)X)
=\operatorname{Ad}(p_2x)dp_2(X)
=\operatorname{Ad}(p_2x)LY.
\end{aligned}
$$
This proves the identity. $\square$

**Proposition (inverse images of subgroups characterized by Lie normalizers).**
Under the preceding hypotheses, let
$\mathfrak b_i\subseteq\mathfrak g_i$ be Lie subalgebras with
$L(\mathfrak b_1)=\mathfrak b_2$. Suppose that $B_i\leq G_i$
satisfies
$$
g\in B_i\quad\Longleftrightarrow\quad
\operatorname{Ad}(g)\mathfrak b_i=\mathfrak b_i
\qquad(g\in G_i).
$$
Then $p_1^{-1}(B_1)=p_2^{-1}(B_2)$ as original subgroups of $E$.

**Proof.** The preceding adjoint identity gives
$$
L\bigl(\operatorname{Ad}(p_1x)\mathfrak b_1\bigr)
=\operatorname{Ad}(p_2x)\mathfrak b_2.
$$
Since $L$ is an isomorphism, the first adjoint image equals
$\mathfrak b_1$ if and only if the second equals $\mathfrak b_2$.
The two original subgroup characterizations therefore give
$p_1x\in B_1$ if and only if $p_2x\in B_2$ for every $x\in E$.
This is precisely the asserted equality. $\square$

**Definition.** A subset $S$ of a Hausdorff topological space is
relatively compact if its closure is compact.

**Lemma (properness of the original finite covering).** Let
$p:E\to G$ be a surjective covering homomorphism of topological
groups. If $\ker p$ is finite, then $p$ is proper.

**Proof.** For every subset $S\subseteq E$,
$$
p^{-1}(p(S))=\bigcup_{z\in\ker p}zS.
$$
If $S$ is closed, every translate $zS$ is closed, and this finite union
is closed. A surjective covering map is a quotient map, so $p(S)$ is
closed. Thus $p$ is closed. Each fibre is a translate of the finite
kernel and is compact. A continuous closed map with compact fibres is
proper. $\square$

**Lemma (compact closures under proper maps).** Let $p:E\to G$ be
a proper map of Hausdorff spaces. For every subset $S\subseteq E$,
$S$ is relatively compact if and only if $p(S)$ is relatively compact.

**Proof.** If $\overline S$ is compact, its image under $p$ is
compact and hence closed. This image contains $p(S)$, and therefore
contains $\overline{p(S)}$. The latter closed subset is compact.
Conversely, if $\overline{p(S)}$ is compact, properness makes
$p^{-1}(\overline{p(S)})$ compact. This set is closed and contains
$S$, so it contains $\overline S$. The latter closed subset is
compact. $\square$

**Proposition (full inverse images from the original contraction curves).**
Let $p_i:E\to G_i$ be surjective finite covering homomorphisms and
local diffeomorphisms of Hausdorff real Lie groups. Fix
$H\in\operatorname{Lie}(E)$ and put $H_i=dp_i(H)$. Suppose that
$B_i\leq G_i$ satisfies the original contraction criterion
$$
g\in B_i\quad\Longleftrightarrow\quad
\{\exp(-tH_i)g\exp(tH_i):t\geq0\}
\text{ is relatively compact in }G_i.
$$
Then $p_1^{-1}(B_1)=p_2^{-1}(B_2)$ as full original subgroups of $E$.

**Proof.** Fix $x\in E$ and consider the original curve
$\gamma_x(t)=\exp(-tH)x\exp(tH)$ for $t\geq0$. Exponential
naturality gives
$$
p_i(\gamma_x(t))=\exp(-tH_i)p_i(x)\exp(tH_i).
$$
Each $p_i$ is proper by the finite covering lemma. The compact-closure
lemma implies that the first projected range is relatively compact
if and only if the original range of $\gamma_x$ is relatively compact,
and this is equivalent to relative compactness of the second projected
range. The two original contraction criteria give
$p_1(x)\in B_1$ if and only if $p_2(x)\in B_2$. Since $x$ was
arbitrary, the full inverse images are equal. $\square$

**Lemma (matrix contraction and the original triangular entries).**
Let $w_1,\ldots,w_n\in\mathbb R$, let
$X\in\operatorname{GL}_n(\mathbb R)$, and put
$$
D(t)=\operatorname{diag}(e^{tw_1},\ldots,e^{tw_n}),\qquad
\gamma(t)=D(-t)XD(t)\quad(t\geq0).
$$
If $X_{ij}=(X^{-1})_{ij}=0$ whenever $w_i<w_j$, then the range of
$\gamma$ has compact closure in $\operatorname{GL}_n(\mathbb R)$.
Conversely, compactness of that closure implies $X_{ij}=0$ whenever
$w_i<w_j$.

**Proof.** The original entries are
$$
\gamma(t)_{ij}=e^{t(w_j-w_i)}X_{ij},\qquad
\gamma(t)^{-1}_{ij}=e^{t(w_j-w_i)}(X^{-1})_{ij}.
$$
Under the triangular-entry assumptions, a forbidden entry is zero.
For every remaining entry, $w_j-w_i\leq0$, so its exponential factor
belongs to $(0,1]$. Thus each entry of $\gamma(t)$ is bounded in
absolute value by $|X_{ij}|$, and each entry of its inverse is bounded
by $|(X^{-1})_{ij}|$.

The map $A\mapsto(A,A^{-1})$ identifies the general linear group
with the closed subset defined by $AB=BA=1$ in
$M_n(\mathbb R)\times M_n(\mathbb R)$. The two entrywise bounds
therefore place the original curve in the inverse image of two compact
matrix boxes under this closed embedding. That inverse image is
compact and contains the closure of the curve.

Conversely, compact closure makes every original matrix entry bounded.
If $w_i<w_j$ and $X_{ij}\ne0$, then
$e^{t(w_j-w_i)}|X_{ij}|$ is unbounded for $t\geq0$, a contradiction.
For completeness, if a bound $C$ existed, take
$$
t=\frac{\max\{0,\log((|C|+1)/|X_{ij}|)\}}{w_j-w_i}.
$$
This $t$ is nonnegative and gives an absolute entry at least
$|C|+1>C$. Hence every forbidden original entry is zero. $\square$

**Proposition (the contraction criterion for the original matrix filtration).**
Let $G$ be a Hausdorff real Lie group, let
$R:G\to\operatorname{GL}_n(\mathbb R)$ be a smooth homomorphism
which is a closed embedding, and let $H\in\operatorname{Lie}(G)$.
Suppose that $w_1,\ldots,w_n\in\mathbb R$ satisfy
$$
R(\exp(tH))=\operatorname{diag}(e^{tw_1},\ldots,e^{tw_n})
\qquad(t\in\mathbb R).
$$
Let $B\leq G$ be the original subgroup characterized by
$$
g\in B\quad\Longleftrightarrow\quad
R(g)_{ij}=0\text{ whenever }w_i<w_j.
$$
Then
$$
g\in B\quad\Longleftrightarrow\quad
\{\exp(-tH)g\exp(tH):t\geq0\}
\text{ is relatively compact in }G.
$$

**Proof.** The original homomorphism sends this contraction curve to
the matrix contraction of the preceding lemma. If $g\in B$, then
$g^{-1}\in B$, so the original filtration criterion gives the
triangular-entry conditions for both $R(g)$ and its inverse. The
matrix contraction therefore has compact closure. The closed embedding
$R$ is proper, so the original group curve also has compact closure.
Conversely, compact closure of the original curve implies compact
closure of its matrix image. The preceding lemma forces its forbidden
entries to vanish. The original subgroup criterion then gives
$g\in B$. $\square$

**Lemma (the original trace pairing with a normalized coroot).**
Let $\mathfrak g$ be a real Lie algebra, let
$D:\mathfrak g\hookrightarrow M_n(\mathbb R)$ be an injective Lie
homomorphism, and let $\mathfrak a\subseteq\mathfrak g$ be an
abelian subalgebra. Suppose that $E,F,H_\alpha\in\mathfrak g$
satisfy $E\ne0$, $[E,F]=H_\alpha$,
$D(F)=D(E)^{\mathsf T}$, and
$$
[X,E]=\alpha(X)E\qquad(X\in\mathfrak a)
$$
for a real linear functional $\alpha$ on $\mathfrak a$. Then
$$
\operatorname{tr}(D(X)D(H_\alpha))
=c_\alpha\alpha(X),\qquad
c_\alpha=\operatorname{tr}(D(E)D(E)^{\mathsf T})>0.
$$

**Proof.** Invariance of the matrix trace gives
$$
\begin{aligned}
\operatorname{tr}(D(X)D(H_\alpha))
&=\operatorname{tr}(D(X)[D(E),D(F)])\\
&=\operatorname{tr}([D(X),D(E)]D(F))\\
&=\alpha(X)\operatorname{tr}(D(E)D(E)^{\mathsf T}).
\end{aligned}
$$
The last trace is the sum of the squares of all entries of $D(E)$.
Injectivity of $D$ and $E\ne0$ imply $D(E)\ne0$, so at least one
square is strictly positive. Hence $c_\alpha>0$. $\square$

**Corollary.** Suppose that the preceding data are given for every
member of a selected family of roots. If $H_0\in\mathfrak a$
satisfies $\alpha(H_0)>0$ for every selected root, then
$$
q(X)=\operatorname{tr}(D(H_0)D(X))
$$
is a real linear functional with $q(H_\alpha)>0$ for every selected
coroot.

**Proof.** The preceding lemma gives
$q(H_\alpha)=c_\alpha\alpha(H_0)>0$. $\square$

**Lemma (the original negative root matrix is the transpose).**
Let $R:G\to\operatorname{GL}_n(\mathbb R)$ be a smooth faithful
real representation satisfying the inverse-transpose identity for a
smooth involution $\Theta$. Let
$\phi:\mathfrak{sl}_2(\mathbb R)\to\operatorname{Lie}(G)$ be a
Lie homomorphism intertwining negative transpose with $d\Theta$.
For the standard root generators $e,f\in\mathfrak{sl}_2(\mathbb R)$,
$$
dR(\phi(f))=dR(\phi(e))^{\mathsf T}.
$$

**Proof.** Differentiating the original Cartan identity gives
$dR(d\Theta X)=-dR(X)^{\mathsf T}$. Since negative transpose sends
$e$ to $-f$, the intertwining hypothesis gives
$d\Theta\phi(e)=-\phi(f)$. Substitute this identity and cancel
the two negative signs. $\square$

**Definition (the real group normalizer of a Lie subalgebra).**
Let $G$ be a real Lie group and let
$\mathfrak a\subseteq\operatorname{Lie}(G)$ be a Lie subalgebra.
Its normalizer in $G$ is
$$
N_G(\mathfrak a)=\{g\in G:
\operatorname{Ad}(g)\mathfrak a=\mathfrak a\}.
$$
For a subgroup $K\leq G$, put
$N_K(\mathfrak a)=K\cap N_G(\mathfrak a)$.

**Lemma.** Suppose that $G$ is finite dimensional and every original
adjoint orbit map is continuous. Then $N_G(\mathfrak a)$ is a
closed subgroup. If $K$ is compact, then $N_K(\mathfrak a)$ is
compact. Restriction of the original adjoint action defines a linear
action of $N_K(\mathfrak a)$ on the original space $\mathfrak a$,
with continuous orbit maps.

**Proof.** The identity and the product and inverse laws for the
actual adjoint equivalences show that the normalizer is a subgroup.
An injective endomorphism of a finite-dimensional vector space has
image of the same dimension. Consequently
$$
g\in N_G(\mathfrak a)
\quad\Longleftrightarrow\quad
\operatorname{Ad}(g)X\in\mathfrak a
\text{ for every }X\in\mathfrak a.
$$
The subspace $\mathfrak a$ is closed. The normalizer is therefore
the intersection, over $X\in\mathfrak a$, of the closed inverse
images of $\mathfrak a$ under the continuous maps
$g\mapsto\operatorname{Ad}(g)X$. This proves closedness. Its
intersection with the compact subgroup $K$ is compact. The restrictions
of the original adjoint maps are invertible linear maps of
$\mathfrak a$ and satisfy the original action laws. Their orbit maps
are continuous because $\mathfrak a$ has the original subspace
topology. $\square$

**Lemma (nonvanishing along the original normalizer orbit).**
Let $\mathfrak a$ be an abelian subalgebra of a real Lie algebra
$\mathfrak g$, and let $H\in\mathfrak a$ satisfy
$Z_{\mathfrak g}(H)=\mathfrak a$. Suppose that
$A\in\operatorname{Aut}(\mathfrak g)$ preserves $\mathfrak a$.
Let $\alpha\in\mathfrak a^*$ be nonzero, and let $E\ne0$ satisfy
$[X,E]=\alpha(X)E$ for every $X\in\mathfrak a$.
Then $\alpha(AH)\ne0$.

**Proof.** Suppose that $\alpha(AH)=0$. The original root equation
gives $[AH,E]=0$. Applying $A^{-1}$ yields $[H,A^{-1}E]=0$.
The original centralizer identity implies $A^{-1}E\in\mathfrak a$,
and invariance under $A$ then gives $E\in\mathfrak a$. Abelianity
and the root equation now give $0=\alpha(X)E$ for every
$X\in\mathfrak a$. Since $E\ne0$, the functional $\alpha$ is
zero, a contradiction. $\square$

**Proposition (the original compact normalizer gives a positive translate).**
Let $G$ be a finite-dimensional real Lie group, let $K\leq G$ be
compact, and let $\mathfrak a\subseteq\operatorname{Lie}(G)$ be
abelian. Suppose that the original adjoint orbit maps are continuous,
and that an injective real matrix Lie homomorphism $D$ and original
root data $(\alpha_i,E_i,F_i,H_i)_{i\in\Phi}$ satisfy the
trace-pairing lemma. Suppose that each original reflection is
represented by $r_i\in K$ with
$$
\operatorname{Ad}(r_i)X=X-\alpha_i(X)H_i
\qquad(X\in\mathfrak a).
$$
If $H_0\in\mathfrak a$ satisfies $\alpha_i(H_0)>0$ for every
$i\in\Phi$, and $H\in\mathfrak a$ satisfies
$Z_{\mathfrak g}(H)=\mathfrak a$, then there exists
$u\in N_K(\mathfrak a)$ such that
$\alpha_i(\operatorname{Ad}(u)H)>0$ for every $i\in\Phi$.

**Proof.** The original reflection formulas and finite dimension put
each $r_i$ in $N_K(\mathfrak a)$. The preceding normalizer lemma
makes that group compact and gives its continuous action on
$\mathfrak a$. The original trace-pairing corollary constructs a
linear functional strictly positive on the original $H_i$. The
preceding regularity lemma proves nonvanishing of every original
selected root on the entire normalizer orbit of $H$. Apply the compact
reflection maximum lemma to these original objects. $\square$

**Theorem (positive comparison for the original normalized root family).**
Let $G$ be a finite-dimensional real Lie group with a smooth involution
$\Theta$, compact fixed subgroup $K$, and an original faithful smooth
real matrix representation satisfying the inverse-transpose Cartan
identity. Let $\mathfrak a\subseteq\operatorname{Lie}(G)$ be an
abelian split Cartan negated by $d\Theta$. For every original root
$\alpha$, suppose that its prescribed normalized homomorphism
$\phi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\operatorname{Lie}(G)$,
prescribed compact rotation, and prescribed real $\operatorname{SL}_2$
homomorphism satisfy the original normalization conditions. Let $P$
be any set of selected roots, and let $H_0\in\mathfrak a$ satisfy
$\alpha(H_0)>0$ for every $\alpha\in P$. If
$Z_{\mathfrak g}(H)=\mathfrak a$, then there exists $u\in K^\circ$
such that
$$
\operatorname{Ad}(u)\mathfrak a=\mathfrak a,\qquad
\alpha(\operatorname{Ad}(u)H)>0\quad(\alpha\in P).
$$

**Proof.** The actual differential of the faithful original real
representation is injective. It gives continuity of the original
adjoint orbit maps. The original Cartan identity and normalized root
involution identity give the transpose relation for the original
positive and negative root matrices. The original
$\mathfrak{sl}_2$ relations give their nonzero root vectors and their
original diagonal brackets.

Each prescribed quarter rotation is joined to the identity by its
prescribed compact rotation curve. It therefore belongs to
$K^\circ$. Its actual adjoint action on $\mathfrak a$ is the
original root reflection. The image of $K^\circ$ in $G$ is compact.
Apply the preceding compact-normalizer proposition to that original
compact subgroup, the original trace root data and the original quarter
rotations. The resulting element lies in $K^\circ$, preserves the
original Cartan, and satisfies every required strict inequality.
$\square$

**Lemma (the covering map into the original ambient group).** Let $G$
be a finite-dimensional real Lie group and let $p:E\to G^\circ$ be
a surjective covering homomorphism with finite kernel. Equip $G^\circ$
with its original open-subgroup Lie group structure. If $p$ is a
local diffeomorphism, then the composite $P:E\to G^\circ\hookrightarrow G$
is a covering map, a local diffeomorphism, and a proper map. Its kernel
is $\ker p$, and its range is exactly $G^\circ$.

**Proof.** The identity component of a finite-dimensional Lie group is
both open and closed. At a point of $G^\circ$, an evenly covered
neighborhood for $p$ is also open in $G$ and is evenly covered by
$P$. A point outside $G^\circ$ has the open complement of $G^\circ$
as a neighborhood with empty inverse image. This proves the covering
assertion, allowing empty fibers outside $G^\circ$. The original open
inclusion is a local diffeomorphism, so its composite with $p$ is one
as well. The original finite covering is proper, and the closed
inclusion is proper. Injectivity of the inclusion identifies the two
kernels. Surjectivity of $p$ gives the stated range. $\square$

**Proposition (transport of generalized root spaces).** Let
$\mathfrak g_1$ and $\mathfrak g_2$ be finite-dimensional real Lie
algebras, let $\mathfrak a_i$ be Cartan subalgebras, and let
$F:\mathfrak g_1\longrightarrow\mathfrak g_2$ be a Lie algebra
isomorphism such that $F(\mathfrak a_1)=\mathfrak a_2$. Denote the
restriction of $F$ by $f:\mathfrak a_1\longrightarrow\mathfrak a_2$.
For a function $\chi:\mathfrak a_2\longrightarrow\mathbb R$, define
its generalized root space by
$$
\mathfrak g_{2,\chi}=
\{Y:\text{for every }A\in\mathfrak a_2\text{ there is }r\geq0
\text{ with }(\operatorname{ad}A-\chi(A))^rY=0\}.
$$
Define $\mathfrak g_{1,\chi\circ f}$ in the same manner. Then
$$
F(\mathfrak g_{1,\chi\circ f})=\mathfrak g_{2,\chi}.
$$
Consequently $\alpha\mapsto\alpha\circ f^{-1}$ is a bijection
between the nonzero roots. For every $H\in\mathfrak a_1$, this
bijection identifies the sums of root spaces whose roots are positive
at $H$ and $f(H)$, respectively.

**Proof.** For $A\in\mathfrak a_1$, $X\in\mathfrak g_1$,
$c\in\mathbb R$, and every integer $r\geq0$, induction on $r$ gives
$$
F\bigl((\operatorname{ad}A-c)^rX\bigr)
=(\operatorname{ad}f(A)-c)^rF(X).
$$
The case $r=0$ is immediate. The induction step follows from
$F([A,X]-cX)=[f(A),F(X)]-cF(X)$. Since $F$ is injective and $f$
is surjective, the defining vanishing conditions for the two
generalized root spaces are equivalent. Their nonvanishing conditions
are therefore equivalent as well. Applying the same argument to
$F^{-1}$ proves bijectivity on nonzero roots. Finally,
$(\alpha\circ f^{-1})(f(H))=\alpha(H)$, so the bijection preserves
the specified strict inequalities. Linear images preserve sums of
subspaces, which proves the last assertion. $\square$

**Lemma (opposite roots and root signs).** Let $\mathfrak g$ be a
finite-dimensional real Lie algebra, let $\mathfrak a$ be a Cartan
subalgebra, and let $\vartheta$ be a Lie algebra automorphism satisfying
$\vartheta(A)=-A$ for every $A\in\mathfrak a$. For every nonzero root
$\alpha$ there is a nonzero root $\beta$ satisfying
$\beta(A)=-\alpha(A)$ for every $A\in\mathfrak a$.

Let $H_0\in\mathfrak a$ satisfy $\alpha(H_0)\ne0$ for every nonzero
root $\alpha$. If $H\in\mathfrak a$ satisfies
$$
\alpha(H_0)>0\quad\Longrightarrow\quad\alpha(H)>0
$$
for every nonzero root $\alpha$, then $H$ is regular and
$$
\alpha(H)>0\quad\Longleftrightarrow\quad\alpha(H_0)>0
$$
for every nonzero root $\alpha$. In particular, the corresponding sums
of positive root spaces are equal.

**Proof.** Negation preserves $\mathfrak a$, so the preceding
proposition applies to $\vartheta$. The root corresponding to $\alpha$
is $\beta=\alpha\circ(-1)$, which is the required opposite root.
Fix $\alpha$. If $\alpha(H_0)>0$, the asserted positivity follows
from the hypothesis. Otherwise regularity of $H_0$ gives
$\alpha(H_0)<0$. Apply the hypothesis to the opposite root to obtain
$-\alpha(H)>0$. Thus $\alpha(H)<0$. Both the equivalence and
regularity of $H$ follow. The equality of the sums follows because
the two sets of root indices are equal. $\square$

**Corollary (the original compact translate preserves the prescribed
positive system).** Under the hypotheses of the proposition on the
original normalized root family, suppose that $H_0$ is regular. There
exists $u\in K^\circ$ normalizing $\mathfrak a$ such that, for every
nonzero root $\alpha$,
$$
\alpha(\operatorname{Ad}(u)H)>0
\quad\Longleftrightarrow\quad\alpha(H_0)>0.
$$
Moreover, $\operatorname{Ad}(u)H$ is regular.

**Proof.** In that proposition take the selected roots to be precisely
the roots positive at $H_0$. Apply the preceding lemma with the
original Cartan involution and the resulting Cartan direction
$\operatorname{Ad}(u)H$. $\square$

**Proposition (contraction for a prescribed regular direction).** Let
$\mathbf G$ be a smooth geometrically connected affine real algebraic
group, let $\mathbf B$ be a smooth geometrically connected geometric
Borel subgroup, and let $\mathbf T\subseteq\mathbf B$ be a split
torus whose inclusion differential has image a splitting Cartan
subalgebra $\mathfrak a$ of $\mathfrak g=\operatorname{Lie}(\mathbf G)$.
Let $H\in\mathfrak a$ be regular. Suppose that
$$
\operatorname{Lie}(\mathbf B)\subseteq
\mathfrak a+\sum_{\alpha(H)>0}\mathfrak g_\alpha,
$$
where every Lie algebra is regarded as its image in $\mathfrak g$.
Then, for every $g\in\mathbf G(\mathbb R)$,
$$
g\in\mathbf B(\mathbb R)
\quad\Longleftrightarrow\quad
\overline{\{\exp(-tH)g\exp(tH):t\geq0\}}
\text{ is compact in }\mathbf G(\mathbb R).
$$

**Proof.** The regular-Cartan filtration theorem gives a smooth
geometrically connected closed subgroup $\mathbf P$ with
$$
\operatorname{Lie}(\mathbf P)=
\mathfrak a+\sum_{\alpha(H)>0}\mathfrak g_\alpha.
$$
The inclusion of Lie algebras implies $\mathbf B\subseteq\mathbf P$
by the comparison theorem for smooth geometrically connected closed
subgroups. The same filtration theorem makes the complex points of
$\mathbf P$ solvable. Geometric maximal solvability of $\mathbf B$
therefore gives $\mathbf P=\mathbf B$. In the faithful algebraic
matrix representation supplied by that theorem, $\exp(tH)$ is
diagonal and $\mathbf P$ is its ordered cocharacter filtration. Apply
the preceding matrix-filtration contraction criterion. $\square$

**Lemma (restriction through a proper homomorphism).** Let $p:E\to G$
be a proper smooth homomorphism of finite-dimensional real Lie groups,
let $H\in\operatorname{Lie}(E)$, and let $B$ be a subgroup of $G$.
If membership in $B$ is characterized by compact closure of the
conjugation curve for $dp(H)$, then membership in $p^{-1}(B)$ is
characterized by compact closure of the conjugation curve for $H$.
In particular, the criterion restricts to the actual identity
component of $G$.

**Proof.** Smooth homomorphisms commute with exponential maps, so
$$
p\bigl(\exp(-tH)x\exp(tH)\bigr)
=\exp(-t\,dp(H))p(x)\exp(t\,dp(H)).
$$
Properness preserves and reflects compactness of the closure of the
range of this curve. This proves the first assertion. The identity
component is closed, its inclusion is proper, and its Lie group
structure is the one induced by its open inclusion. Apply the first
assertion to that inclusion. $\square$

**Corollary (proper comparison in the original ambient groups).** Let
$E,G_1,G_2$ be finite-dimensional real Lie groups, let $p_i:E\to G_i$
be proper smooth homomorphisms, and let $H\in\operatorname{Lie}(E)$.
Suppose that each subgroup $B_i\subseteq G_i$ is characterized by
compact closure of the conjugation curve for $dp_i(H)$. Then
$p_1^{-1}(B_1)=p_2^{-1}(B_2)$. Each composite of a surjective finite
covering of $G_i^\circ$ with the inclusion $G_i^\circ\hookrightarrow G_i$
is proper.

**Proof.** By the preceding lemma, membership in either inverse image
is equivalent to compact closure of
$\{\exp(-tH)x\exp(tH):t\geq0\}$ in $E$. This proves equality. A
surjective finite covering homomorphism is proper by the preceding
finite-covering proposition. The inclusion of an identity component is
proper because that component is closed. Their composite is proper.
$\square$

**Lemma (finiteness of the inducing component quotient).** Let $B$ be
a topological group and let $m:B\to M$ be a homomorphism to a finite
group. Suppose that $\ker m$, with its subspace topology, is connected.
Then $B/B^\circ$ is finite.

**Proof.** The inclusion of $\ker m$ into $B$ is continuous and sends
the identity to the identity. Connectedness therefore gives
$\ker m\subseteq B^\circ$. The first isomorphism theorem identifies
$B/\ker m$ with the finite subgroup $m(B)$ of $M$. The canonical
surjection $B/\ker m\to B/B^\circ$ proves the assertion. $\square$

**Corollary.** Let $\mathbf G$ be a smooth affine geometrically connected group
over $\mathbb R$, and let $\mathbf T\subseteq\mathbf B$ be a split maximal
torus contained in a geometric Borel subgroup. Let $\vartheta$ be an algebraic
involution such that $\{z\in\mathbf G(\mathbb C)\mid
\vartheta(z)=\overline z\}$ is compact and
$\mathbf B(\mathbb R)\cap\vartheta(\mathbf B(\mathbb R))=
\mathbf T(\mathbb R)$. Then $\mathbf B(\mathbb R)$ admits a real Lie group
structure in its original topology and has finitely many connected
components. The subgroup $\mathbf G(\mathbb R)^\vartheta$ is compact.

**Proof.** The original geometric spherical construction supplies the
Lie group structure, compactness, and the retraction of
$\mathbf B(\mathbb R)$ to its finite compact Cartan subgroup. The kernel
of this retraction is simply connected. The preceding lemma gives the
finiteness of the component quotient. $\square$

**Proposition (uniqueness of smooth vector characters).** Let $B$ be a
finite-dimensional real Lie group with finitely many connected
components, and let $V$ be a real normed vector space. A smooth
homomorphism $\ell:B\to(V,+)$ satisfies
$$
\ell(\exp X)=d\ell_1(X)
\qquad(X\in\operatorname{Lie}(B)).
$$
Consequently two such homomorphisms with equal differentials are equal.
The same conclusion holds after any specified real linear equivalence
between their respective target spaces.

**Proof.** Fix $X$. The map $t\mapsto\ell(\exp(tX))$ is continuous
and additive, so it is real linear. Its value at one equals its
derivative at zero. The chain rule and the defining derivative of the
exponential line identify this derivative with $d\ell_1(X)$. Equality
of differentials thus gives equality on every exponential. Exponentials
generate $B^\circ$, so the two characters agree there. For $b\in B$,
finiteness of $B/B^\circ$ gives an integer $n>0$ with $b^n\in B^\circ$.
Hence $n\ell_1(b)=n\ell_2(b)$; scalar division by $n$ proves equality
at $b$. Composition with a specified real linear equivalence gives the
last assertion. $\square$

**Lemma (vanishing of vector-character differentials).** Let $B$ be a
finite-dimensional real Lie group admitting a smooth homomorphism to
the unit group of a complete normed real algebra whose differential is
injective. Let $\ell:B\to(V,+)$ be a smooth vector character and put
$D=d\ell_1$. Then
$$
D(\operatorname{Ad}(b)X)=D(X),\qquad D([Y,X])=0
$$
for all $b\in B$ and $X,Y\in\operatorname{Lie}(B)$.

More generally, let $D:\mathfrak b\to V$ be a real linear map
annihilating all brackets. If $c\ne0$ and
$(\operatorname{ad}Y-c)^rX=0$ for some integer $r\geq0$, then
$D(X)=0$. Thus, through an injective Lie homomorphism, $D$ vanishes
on every generalized root space having a nonzero value at an element
in the image of that homomorphism.

**Proof.** The exponential character formula and exponential
naturality give
$$
D(\operatorname{Ad}(b)X)
=\ell(b\exp(X)b^{-1})=\ell(\exp X)=D(X).
$$
Differentiate this identity at $b=\exp(tY)$ and $t=0$. The derivative
of the adjoint curve is $[Y,X]$, while the right-hand side is constant;
hence $D([Y,X])=0$.

For the general assertion, induction on $r$ gives
$$
D\bigl((\operatorname{ad}Y-c)^rX\bigr)=(-c)^rD(X).
$$
The left-hand side is zero by hypothesis, and $(-c)^r\ne0$.
Therefore $D(X)=0$. An injective Lie homomorphism commutes with the
shifted adjoint powers, so a generalized-root vanishing identity in
the ambient Lie algebra gives the same identity in $\mathfrak b$.
Apply the assertion already proved. $\square$

**Proposition (comparison of the original Borel logarithms).** Let $B$
be a finite-dimensional real Lie group with finitely many connected
components and with a smooth linear representation whose differential
is injective. Let $j:\mathfrak b\hookrightarrow\mathfrak g$ be an
injective Lie homomorphism into a finite-dimensional real Lie algebra.
Let $\mathfrak a$ be a Cartan subalgebra of $\mathfrak g$, and let
$H\in\mathfrak a$. Suppose that
$$
j(\mathfrak b)=\mathfrak a+
\sum_{\alpha(H)>0}\mathfrak g_\alpha.
$$
Let $\ell_1:B\to(V_1,+)$ and $\ell_2:B\to(V_2,+)$ be smooth
homomorphisms, and let $e:V_2\to V_1$ be a continuous real linear
isomorphism. If
$$
d\ell_{1,1}(X)=e\bigl(d\ell_{2,1}(X)\bigr)
\quad\text{whenever }j(X)\in\mathfrak a,
$$
then $\ell_1=e\circ\ell_2$ on the whole group $B$.

**Proof.** Put $D=d\ell_{1,1}-e\circ d\ell_{2,1}$. By the preceding
lemma, $D$ annihilates brackets. The hypothesis gives vanishing on
$j^{-1}(\mathfrak a)$. Choose $Y\in\mathfrak b$ with $j(Y)=H$;
such $Y$ exists by the displayed image equality. For every positive
root $\alpha$ and every $X\in\mathfrak b$ with
$j(X)\in\mathfrak g_\alpha$, that lemma applies with
$c=\alpha(H)>0$ and gives $D(X)=0$. Thus
$j(\ker D)$ contains $\mathfrak a$ and all the indicated positive
root spaces. The displayed image equality implies
$j(\mathfrak b)\subseteq j(\ker D)$. Injectivity of $j$ yields
$\ker D=\mathfrak b$, so the two differentials agree everywhere.
Apply uniqueness of smooth vector characters on a group with finitely
many components. $\square$

**Theorem (comparison of the original geometric Borel inverse images).**
For $i=1,2$, let $\mathbf G_i$ be a smooth geometrically connected
affine real algebraic group, let $\mathbf B_i$ be a smooth
geometrically connected geometric Borel subgroup, and let
$\mathbf T_i$ be a split torus with inclusion differential image a
splitting Cartan subalgebra $\mathfrak a_i$. Suppose that
$H_i\in\mathfrak a_i$ and
$$
\operatorname{Lie}(\mathbf B_i)\subseteq
\mathfrak a_i+\sum_{\alpha(H_i)>0}\mathfrak g_{i,\alpha},
$$
where $H_1$ is regular. Let
$F:\mathfrak g_1\to\mathfrak g_2$ be a Lie algebra isomorphism
carrying $\mathfrak a_1$ onto $\mathfrak a_2$, and denote its
restriction by $f$. Suppose that
$$
\beta(f(H_1))>0\quad\Longleftrightarrow\quad\beta(H_2)>0
$$
for every nonzero root $\beta$ of $\mathfrak a_2$.

Let $E$ be a finite-dimensional real Lie group, and let
$p_i:E\to\mathbf G_i(\mathbb R)$ be proper smooth homomorphisms.
If $dp_1$ is surjective and $F\circ dp_1=dp_2$, then
$$
p_1^{-1}(\mathbf B_1(\mathbb R))
=p_2^{-1}(\mathbf B_2(\mathbb R)).
$$

**Proof.** The root bijection induced by $F$ satisfies
$(\alpha\circ f^{-1})(f(H_1))=\alpha(H_1)$. Regularity of $H_1$
therefore implies regularity of $f(H_1)$. The equality of signs
identifies its positive-root sum with the sum specified by $H_2$.
The prescribed-direction proposition consequently gives the
contraction criteria for $\mathbf B_1(\mathbb R)$ at $H_1$ and
$\mathbf B_2(\mathbb R)$ at $f(H_1)$.

Surjectivity of $dp_1$ gives $\widehat H\in\operatorname{Lie}(E)$
with $dp_1(\widehat H)=H_1$. The differential identity gives
$dp_2(\widehat H)=F(H_1)=f(H_1)$. The proper comparison corollary
applies to this same $\widehat H$ and proves equality of the full
inverse-image subgroups. $\square$

**Proposition (a regular direction in the prescribed positive system).**
Assume the hypotheses concerning the original normalized root family,
and suppose that the original Cartan is splitting. Let
$H_0\in\mathfrak a$ be regular. There exists $H\in\mathfrak a$ such
that its centralizer in the full original Lie algebra is exactly
$\mathfrak a$ and, for every nonzero root $\alpha$,
$$
\alpha(H)\ne0,\qquad
\alpha(H)>0\quad\Longleftrightarrow\quad\alpha(H_0)>0.
$$

**Proof.** The original faithful inverse-transpose representation gives
positive definiteness of the Cartan form on the derived algebra. The
central radical theorem therefore applies to the full original Lie
algebra. Since $\mathfrak a$ is abelian and splitting, the regular
centralizer theorem supplies $J\in\mathfrak a$ with centralizer
$\mathfrak a$. Apply the original normalized positive-system theorem
to $J$ and $H_0$. The resulting $u\in K^\circ$ normalizes
$\mathfrak a$ and gives all the stated root signs for
$H=\operatorname{Ad}(u)J$. A Lie algebra isomorphism carries the
centralizer of a vector onto the centralizer of its image. Thus the
centralizer of $H$ is still $\mathfrak a$. $\square$

**Proposition (compatible Cartans and compatible positive systems).**
Let $F:\mathfrak g_1\to\mathfrak g_2$ be a Lie algebra isomorphism
intertwining the original Cartan involutions and carrying
$\mathfrak a_1$ onto $\mathfrak a_2$. Suppose that the target group
has the original faithful Cartan realization and normalized root
family. Let $H\in\mathfrak a_1$ have centralizer $\mathfrak a_1$,
and prescribe a regular $H_0\in\mathfrak a_2$. Then there exists
$u\in K_2^\circ$ normalizing $\mathfrak a_2$ such that
$$
F'=\operatorname{Ad}(u)\circ F
$$
still intertwines both involutions, still carries $\mathfrak a_1$
onto $\mathfrak a_2$, and satisfies
$$
\beta(F'(H))>0\quad\Longleftrightarrow\quad\beta(H_0)>0
$$
for every nonzero target root $\beta$. The element $F'(H)$ is regular.

**Proof.** The centralizer of $F(H)$ is $\mathfrak a_2$ by transport
of centralizers through $F$. Apply the original normalized
positive-system theorem in the target to $F(H)$ and $H_0$. The
resulting adjoint map preserves $\mathfrak a_2$ and gives the stated
root inequalities and regularity. Since $u$ is fixed by the target
Cartan involution, naturality of the actual adjoint action implies
that $\operatorname{Ad}(u)$ commutes with its differential. Composing
the original intertwining identity with this adjoint map proves the
intertwining identity for $F'$. $\square$

**Proposition (the original logarithm on the full Cartan).** Let $G$
and $T$ be finite-dimensional real Lie groups. Suppose that the
exponential map of $T$ is injective. Let $C$ be a group and let
$i:C\to G$, $j:T\to G$, $s:T\to C$, and $p:C\to T$ be
homomorphisms satisfying
$$
p\circ s=\operatorname{id}_T,\qquad i\circ s=j,
$$
where $j$ is injective. Put $B=i(C)$, with its given compatible Lie
group structure and smooth inclusion into $G$. Let $M$ be a subgroup
of $G$ such that $m^2=1$ for every $m\in M$, and let $m:B\to M$
and $\ell:B\to(V,+)$ be homomorphisms. Fix a real linear
isomorphism $c:\operatorname{Lie}(T)\to V$. Suppose that, for every
$x\in C$,
$$
m(i(x))\,j\bigl(\exp_T(c^{-1}\ell(i(x)))\bigr)=j(p(x)).
$$
Then, for every $X\in\operatorname{Lie}(T)$,
$$
\ell\bigl(i(s(\exp_T X))\bigr)=c(X).
$$
Suppose in addition that $j$ is smooth, $\ell$ is smooth, and the
image of $dj$ is a specified subalgebra $\mathfrak a\subseteq
\operatorname{Lie}(G)$. If $c_0:\mathfrak a\to V$ satisfies
$c_0(dj(X))=c(X)$, then
$$
d\ell_1(Y)=c_0\bigl(d\iota_1(Y)\bigr)
$$
whenever $d\iota_1(Y)\in\mathfrak a$, where $\iota:B\hookrightarrow G$
is the original inclusion.

**Proof.** The element $\exp_T X$ is the square of
$\exp_T(X/2)$. The homomorphisms $s$, $i$, and $m$ preserve this
identity. Since every element of $M$ has square one,
$m(i(s(\exp_T X)))=1$. Apply the assumed factorization to
$x=s(\exp_T X)$. The section identity removes $p\circ s$, and
injectivity of $j$ and $\exp_T$ gives
$c^{-1}\ell(i(s(\exp_T X)))=X$. This proves the first assertion.

For the second assertion, choose $X$ with $dj(X)=d\iota_1(Y)$.
Exponential naturality for $j$ and $\iota$ gives
$$
\iota(\exp_B Y)=\exp_G(d\iota_1(Y))
=j(\exp_T X)=i(s(\exp_T X)).
$$
Equality in the original subgroup $B$ and the first assertion yield
$\ell(\exp_B Y)=c(X)$. The smooth vector-character exponential
formula identifies the left-hand side with $d\ell_1(Y)$, while the
coordinate identity gives $c(X)=c_0(d\iota_1(Y))$. $\square$

**Proposition (the literal positive-root sets in Cartan coordinates).**
Let $F:\mathfrak g_1\to\mathfrak g_2$ carry the Cartan subalgebra
$\mathfrak a_1$ onto $\mathfrak a_2$, and let $f$ be its restriction.
Let $c_i:\mathfrak a_i\to V_i$ be real linear isomorphisms. For
$H_i\in\mathfrak a_i$, define the finite set
$$
\Sigma_i^+=\{\alpha\circ c_i^{-1}:\alpha\text{ is a nonzero root of }
\mathfrak a_i,\ \alpha(H_i)>0\}.
$$
Suppose that $\beta(f(H_1))>0$ if and only if $\beta(H_2)>0$
for every nonzero target root $\beta$. Put
$q=c_1\circ f^{-1}\circ c_2^{-1}:V_2\to V_1$. Then
$$
\Sigma_2^+=\{\lambda\circ q:\lambda\in\Sigma_1^+\}.
$$
Moreover, the inverse image under $F$ of
$\mathfrak a_2+\sum_{\beta(f(H_1))>0}\mathfrak g_{2,\beta}$ is
$\mathfrak a_1+\sum_{\alpha(H_1)>0}\mathfrak g_{1,\alpha}$.

**Proof.** The original root bijection sends $\alpha$ to
$\beta=\alpha\circ f^{-1}$. Its evaluation at $f(H_1)$ is
$\alpha(H_1)$, so the sign hypothesis identifies the two positive
root index sets. In coordinates,
$$
\beta\circ c_2^{-1}
=(\alpha\circ c_1^{-1})\circ
(c_1\circ f^{-1}\circ c_2^{-1}).
$$
This proves equality of the stated finite sets. The earlier
root-space transport proposition gives equality of the corresponding
linear images of the Cartan plus root-space sums. Taking inverse
images under the injective map $F$ proves the final assertion.
$\square$

**Theorem (the original logarithms on the common Borel).** Let
$p_i:E\to G_i$ be smooth homomorphisms of finite-dimensional real Lie
groups. Let $\widehat B\subseteq E$ and $B_i\subseteq G_i$ have their
given compatible Lie group structures, and suppose that
$p_i(\widehat B)\subseteq B_i$ with smooth restricted maps
$q_i:\widehat B\to B_i$. Denote the original inclusions by
$\widehat\iota$ and $\iota_i$. Let $\widehat{\mathfrak a}$ be a Cartan
subalgebra of $\operatorname{Lie}(E)$, and suppose that
$$
d\widehat\iota(\operatorname{Lie}(\widehat B))
=\widehat{\mathfrak a}+
\sum_{\alpha(\widehat H)>0}\operatorname{Lie}(E)_\alpha
$$
for some $\widehat H\in\widehat{\mathfrak a}$. Assume that
$\widehat B$ has finitely many components and $E$ has a smooth linear
representation with injective differential.

For $i=1,2$, let $c_i:\mathfrak a_i\to V_i$ and
$a_i:\widehat{\mathfrak a}\to V_i$ be real linear isomorphisms with
$$
dp_i(X)=c_i^{-1}(a_i(X))
\qquad(X\in\widehat{\mathfrak a}).
$$
Let $\ell_i:B_i\to(V_i,+)$ be smooth homomorphisms whose full-Cartan
differentials satisfy the conclusion of the preceding original-torus
section proposition. Then, on every component of $\widehat B$,
$$
\ell_1\circ q_1=(a_1\circ a_2^{-1})\circ\ell_2\circ q_2.
$$

**Proof.** Restrict the given linear representation of $E$ to
$\widehat B$. Its differential is injective because the original
subgroup inclusion has injective differential. The commuting squares
$\iota_i\circ q_i=p_i\circ\widehat\iota$ give
$$
d\iota_i\circ dq_i=dp_i\circ d\widehat\iota.
$$
If $Y\in\operatorname{Lie}(\widehat B)$ and
$X=d\widehat\iota(Y)\in\widehat{\mathfrak a}$, the full-Cartan
identities and the chain rule yield
$$
d(\ell_i\circ q_i)_1(Y)=c_i(dp_i(X))=a_i(X).
$$
Consequently the two pulled-back differentials agree on the full
common Cartan after composition with $a_1\circ a_2^{-1}$. Apply the
Borel logarithm comparison proposition to $\widehat B$, its original
inclusion, and its displayed positive-root differential image. This
gives the asserted global equality. $\square$

**Proposition (components of the full original Borel inverse image).**
Let $p:E\to G$ be a covering homomorphism of topological groups with
finite kernel. Let $M\subseteq B\subseteq G$ be subgroups with $M$
finite, and let $m:B\to M$ be a continuous retraction. Suppose that
$\ker m$ is simply connected and locally path connected. Then
$p^{-1}(B)$ has finitely many connected components.

**Proof.** First, the inverse image of any finite subgroup under a
homomorphism with finite kernel is finite. Indeed, choose one
representative over each point in the actual image of that inverse
image. Every element of the inverse image is the product of one of
these finitely many representatives with an element of the finite
kernel.

Restrict $p$ to $p^{-1}(B)$. The original lifted-retraction theorem
gives a continuous retraction onto $p^{-1}(M)$ whose kernel is the
image of the identity-preserving section of the original $\ker m$.
This lifted kernel is connected because that section is continuous
and $\ker m$ is connected. The target $p^{-1}(M)$ is finite by the
first assertion. The component-quotient lemma now implies that
$p^{-1}(B)/(p^{-1}(B))^\circ$ is finite. $\square$

**Corollary (the full-Cartan differential for the original geometric
Borel).** Retain the original smooth affine real algebraic group,
closed Borel subgroup, closed split torus, Cartan involution, and
torus intersection from the geometric Borel construction. Retain the
same algebraic section and projection and the same finite Cartan
factor and logarithm in its factorization formula. Suppose that the
original torus inclusion differential has image $\mathfrak a$. Then
there exists a real linear isomorphism
$c_0:\mathfrak a\to\operatorname{Lie}(\mathbf T)$, in the original
torus tangent coordinates, for which the actual original logarithm
differential on the full Cartan is $c_0$. This coordinate map is
inverse to the original inclusion differential in the prescribed
torus tangent coordinates.

**Proof.** The original closed torus inclusion is injective on real
points. Its actual differential is injective: if that differential
annihilates $X$, exponential naturality and injectivity of the original
split-torus exponential imply $X=0$. Restrict the original differential
to its specified range $\mathfrak a$ and take its inverse to obtain
$c_0$. The original algebraic section and projection induce the
required real-point section identities. The original compact Cartan
intersection has exponent two by the split-torus compact-subgroup
theorem. Apply the original torus-section logarithm proposition with
these same maps and its original factorization formula. $\square$

**Proposition (the same common Cartan and its exact coordinates).**
Let $d_i:\widehat{\mathfrak g}\to\mathfrak g_i$ be Lie
homomorphisms and let $F:\mathfrak g_1\to\mathfrak g_2$ be an
isomorphism with $F\circ d_1=d_2$. Suppose that
$F(\mathfrak a_1)=\mathfrak a_2$. Then
$$
d_1^{-1}(\mathfrak a_1)=d_2^{-1}(\mathfrak a_2).
$$
Write this common Lie subalgebra as $\widehat{\mathfrak a}$ and the
restriction of $F$ as $f$. Suppose that
$c_i:\mathfrak a_i\to V_i$ and
$A_i:\widehat{\mathfrak a}\to V_i$ are linear isomorphisms satisfying
$d_i(X)=c_i^{-1}(A_i(X))$. Then
$$
A_1\circ A_2^{-1}=c_1\circ f^{-1}\circ c_2^{-1}.
$$
If the original lifted logarithms $\widehat\ell_i$ satisfy
$A_i\widehat\ell_i=\ell_i\circ q_i$, the global logarithm
comparison implies $\widehat\ell_1=\widehat\ell_2$. If
$\Sigma_2^+=\{\lambda\circ A_1\circ A_2^{-1}:\lambda\in\Sigma_1^+\}$,
then
$$
\{\mu\circ A_2:\mu\in\Sigma_2^+\}
=\{\lambda\circ A_1:\lambda\in\Sigma_1^+\}.
$$

**Proof.** A vector belongs to either inverse image exactly when its
image through $d_1$ belongs to $\mathfrak a_1$, using injectivity of
$F$ and the prescribed image of $\mathfrak a_1$. This proves the
first equality. Apply $F\circ d_1=d_2$ to
$X=A_2^{-1}(v)$ and use the two coordinate identities. The resulting
identity is
$f(c_1^{-1}(A_1(A_2^{-1}(v))))=c_2^{-1}(v)$, which proves the
coordinate formula. Apply the injective map $A_1$ to the two lifted
logarithms and use the preceding global logarithm equality. The last
assertion follows by composing each functional with $A_2$ and using
$A_2^{-1}\circ A_2=\operatorname{id}$. $\square$

**Theorem (complementary series from the common normalized families).**
Let $A_i:A_0\to A_i'$ be real linear isomorphisms. For $i=1,2$,
let $\mathcal C_i$ be the complementary-series set of a specified
family of original joint compact-group and infinitesimal
representations, with parameter space $\operatorname{Hom}_{\mathbb R}
(A_i',\mathbb C)$. Suppose that the original covering comparison
identifies $\mathcal C_i$ with the inverse image, under
$\nu\mapsto\nu\circ A_i$, of the complementary-series set of its
normalized spherical family on the same group $E$, Borel subgroup
$\widehat B$, compact subgroup $\widehat K$, and Cartan $A_0$.

Retain the two original finite retractions in those normalized
families. Suppose that their original lifted logarithms agree and
their original positive-root sets satisfy
$$
\Sigma_2^+=\{\alpha\circ A_1\circ A_2^{-1}:
\alpha\in\Sigma_1^+\}.
$$
If the first original lifted family has its distinguished spherical
constituent at every parameter, then the second one does as well, and
$$
\mathcal C_1=
\{\nu:\nu\circ A_1\circ A_2^{-1}\in\mathcal C_2\}.
$$

**Proof.** The preceding finite-set identity makes the two lifted
positive-root sets on $A_0$ equal. Their original logarithms also
agree. The normalization comparison for the trivial finite Cartan
representation therefore identifies the two spherical families,
their distinguished constituents, and their invariant positive
Hermitian forms. Their complementary-series sets on the common
parameter space are equal. For a parameter $\nu$ on $A_1'$, put
$\eta=\nu\circ A_1\circ A_2^{-1}$. Then
$\eta\circ A_2=\nu\circ A_1$. Apply the two original covering
equalities to this same common parameter and use equality of the
common complementary-series sets. This proves the asserted formula.
$\square$

**Proposition (the original positive Cartan homomorphism).** Let
$\mathbf T$ be the original split real torus and let
$j:\mathbf T(\mathbb R)\to G$ be its original injective smooth
inclusion into a finite-dimensional real Lie group. Let
$c:\operatorname{Lie}(\mathbf T)\to V$ be its original tangent
coordinate isomorphism. Let $c_0:\mathfrak a\to V$ satisfy
$dj(X)=c_0^{-1}(c(X))$. Then
$$
a(v)=j\bigl(\exp_{\mathbf T}(c^{-1}(v))\bigr)
$$
is an injective homomorphism from $(V,+)$ to $G$, and
$$
a(v)=\exp_G(c_0^{-1}(v)),\qquad a(V)\subseteq G^\circ.
$$

**Proof.** The real points of the split torus form a commutative Lie
group. The product of the exponential lines of $X$ and $Y$ is a smooth
one-parameter subgroup with derivative $X+Y$. Uniqueness of the
one-parameter subgroup with a prescribed derivative gives
$\exp_{\mathbf T}(X+Y)=\exp_{\mathbf T}(X)\exp_{\mathbf T}(Y)$.
Thus $a$ is a homomorphism. It is injective by injectivity of $j$, the
original split-torus exponential, and $c^{-1}$. Exponential naturality
gives its ambient formula. The path $t\mapsto\exp_G(tc_0^{-1}(v))$
joins the identity to $a(v)$, proving the component assertion.
$\square$

**Theorem (simultaneous geometric spherical data).** Let $\mathbf G$
be a smooth geometrically connected affine real algebraic group. Let
$\mathbf T$ be a geometric maximal torus split over $\mathbb R$, let
$\mathbf B$ be a geometric Borel containing $\mathbf T$, and let
$\vartheta$ be an algebraic involution whose associated compact real
form is compact. Put $G=\mathbf G(\mathbb R)$, let $\theta$ be the
induced real-point involution, and suppose that
$B\cap\theta(B)=\mathbf T(\mathbb R)$, where
$B=\mathbf B(\mathbb R)$. Put $K=G^\theta$ and
$M=B\cap K$. All these subgroups carry their original subspace
topologies. Then the original constructions can be made simultaneously
with the following properties.

The subgroups $K$ and $B$ have compatible finite-dimensional Lie group
structures with smooth inclusions. The original torus differential
identifies $\operatorname{Lie}(\mathbf T)$ with a splitting Cartan
$\mathfrak a\subseteq\operatorname{Lie}(G)$, negated by $d\theta$.
There is an original normalized root family and its prescribed compact
rotations. There is a faithful smooth real matrix representation $R$
such that $R(\theta(g))=R(g)^{-\mathsf T}$.

There exists $H\in\mathfrak a$ whose centralizer in the full Lie
algebra is $\mathfrak a$ and such that
$$
d\iota_B(\operatorname{Lie}(B))
=\mathfrak a+\sum_{\alpha(H)>0}\mathfrak g_\alpha,
\qquad \alpha(H)\ne0
$$
for every nonzero root. The same equality holds for the original
algebraic Borel inclusion differential.

There are an algebraic section $s:\mathbf T\to\mathbf B$ and a
projection $p:\mathbf B\to\mathbf T$, with $p\circ s=\operatorname{id}$,
a continuous retraction $m:B\to M$, and a smooth vector character
$\ell:B\to V$, where $V$ is the original torus tangent coordinate
space. The group $M$ is finite of exponent two and meets every
component of $G$. The kernel of $m$ is contractible, simply connected
and locally path connected. The original factorization formula for
$p$, $m$ and $\ell$ holds. The coordinate isomorphism
$c_0:\mathfrak a\to V$, positive homomorphism $a:V\to G$, and
actual full-Cartan differential of $\ell$ satisfy the preceding
propositions.

The same maps admit smooth factors $g=b(g)k(g)$ with
$m(b(g))=1$, and restrict to $b|_K=1$, $k|_K=\operatorname{id}$.
For every scalar representation $\mu$ of $K$ trivial on $K\cap G^\circ$,
the normalized principal series defined by these same $m$ and $\ell$
satisfies the original principal-series and distinguished-constituent
restriction assertions, uniformly for every inducing parameter. Every
scalar representation of $M$ trivial on $M\cap G^\circ$ has such a
compact extension, again uniform in all inducing parameters.

**Proof.** Construct the original compact Lie structure, splitting
Cartan and normalized root family from the original maximal split
torus and compact real form. The geometric Borel predicate gives its
closedness, smoothness and geometric connectedness, hence its compatible
subgroup Lie structure. The prescribed normalized upper root vectors
belong to their original ordinary root spaces. The Cartan involution
carries them to the negatives of the lower root vectors, which therefore
belong to the opposite generalized root spaces. Nonzero differentials
make the original integrated rank-one homomorphisms nontrivial.

Apply the geometric Borel spherical construction to this same family.
It gives $s,p,m,\ell,b,k$ and a regular Borel direction $H_0$, with
all asserted section, retraction, kernel and factor identities. The
faithful Cartan realization follows from the original compact real form.
Move an exact-centralizer regular direction into the chamber of $H_0$
by the original compact-normalizer theorem. Equality of all root signs
preserves the Borel differential image. The comparison of the original
algebraic inclusion with its prescribed subgroup inclusion gives the
second differential-image equality.

Apply the original full-Cartan logarithm theorem to these same $s,p,m$
and $\ell$, and construct the positive homomorphism from the original
torus exponential. The compact split-torus theorem gives finiteness and
exponent two for $M$. The original compact component theorem, applied
to the same normalized root family, gives component meeting. Finally
apply the general Cartan-retraction restriction theorem to the same
$m,\ell,b,k$. A representation of $M$ trivial on $M\cap G^\circ$
extends through the ambient component quotient to $K$, and the same
restriction theorem applies to that extension. Every choice preceding
the inducing parameter is fixed throughout these applications.
$\square$

**Theorem (a finite common cover with the original inverse images).**
Let $G_1,G_2$ be finite-dimensional real Lie groups with the original
faithful inverse-transpose Cartan realizations, compact fixed
subgroups $K_i$, and splitting Cartans $\mathfrak a_i$ negated by
their Cartan involutions. Suppose that the target has its original
normalized root family and compact rotations. Let $B_i,M_i,m_i,b_i,k_i$
be the original retractions and factors of the preceding simultaneous
construction, with simply connected locally path-connected retraction
kernels. Fix its regular Borel directions $H_i$, with the centralizer
of $H_1$ equal to $\mathfrak a_1$. Retain the original contraction
criterion for $B_1$ at $H_1$ and for $B_2$ at every regular direction
having the root signs of $H_2$.

For every Lie algebra isomorphism $F_0:\mathfrak g_1\to\mathfrak g_2$,
there is an actual target inner correction $F$ intertwining both
Cartan involutions, carrying $\mathfrak a_1$ onto $\mathfrak a_2$,
and sending $H_1$ into the prescribed chamber of $H_2$. There is a
connected common finite central cover $E$ of $G_1^\circ$ and
$G_2^\circ$ whose original ambient projections $P_i:E\to G_i$
satisfy
$$
F\circ dP_1=dP_2,
\qquad P_1^{-1}(K_1)=P_2^{-1}(K_2),
\qquad P_1^{-1}(B_1)=P_2^{-1}(B_2),
\qquad dP_1^{-1}(\mathfrak a_1)=dP_2^{-1}(\mathfrak a_2).
$$
The correction is explicitly a product of the original target derived
exponential correction and two actual target compact conjugations.

**Proof.** The faithful Cartan realizations give positive definite
derived Cartan forms and central radicals. Apply the original
involution-and-Cartan conjugacy theorem to $F_0$. Apply the original
target compact positive-system theorem to the image of $H_1$, whose
centralizer is the target Cartan. Composition gives $F$ with its
asserted explicit adjoint formula.

Form the original finite connected graph covering for this same $F$.
The actual identity-component inclusion differentials and the graph
differential identity give $F\circ dP_1=dP_2$. The clopen-inclusion
lemma makes each $P_i$ an ambient covering map, a local
diffeomorphism and a proper map with its original finite central
kernel. Apply the original compact inverse-image theorem to these
maps and the original kernel retractions and global factors.

Lift $H_1$ through the bijective actual differential $dP_1$ to
$\widehat H$. The graph differential identity gives
$dP_2(\widehat H)=F(H_1)$. This target vector is regular and has the
prescribed target root signs. The original contraction criteria and
properness compare the two curves through the same $\widehat H$,
proving equality of the full Borel inverse images. Finally,
$F(\mathfrak a_1)=\mathfrak a_2$ and
$F\circ dP_1=dP_2$ give equality of the Cartan inverse images.
$\square$

**Proposition (the scalar and spherical families for the same maps).**
Fix the original inducing subgroups, finite retraction, logarithm, and
positive-root set in a possibly disconnected split linear group $G$.
Let $\mu$ be a scalar compact type trivial on $K\cap G^\circ$, and
let $\delta=\mu|_M$. Suppose that the original restriction assertions
hold both for $(\delta,\mu)$ and for the trivial type. Then the
complementary-series set for the original $(\delta,\mu)$ family equals
that of the original spherical family with these same inducing maps.

**Proof.** Apply the canonical identity-component equality to each
original family. The resulting restricted finite retractions have
the same ambient values, namely the restriction of the original
retraction. Equality in their original subgroups therefore makes
these retractions equal. The two original complementary-series sets
are consequently equal to the set of the same literal normalized
spherical family on $G^\circ$. $\square$

**Proposition (the full original spherical family and its cover).**
Retain the original spherical inducing maps and their identity-component
restriction assertion. Let $q:E\to G^\circ$ be a surjective smooth
covering homomorphism and local diffeomorphism. Let
$\widehat{\mathfrak a}$ be the actual inverse image of the original
Cartan under the differential of $G^\circ\hookrightarrow G$ composed
with $dq$. Then there are original lifted inducing maps and an actual
Cartan coordinate isomorphism $A:\widehat{\mathfrak a}\to V$ such
that
$$
\operatorname{CS}(1,G)
=\{\nu:\nu\circ A\in\operatorname{CS}(1,E)\}.
$$
The family on $E$ uses its actual inverse-image compact and Borel
subgroups, and its original lifted retraction and logarithm. The
distinguished spherical constituent exists at every parameter of
$\widehat{\mathfrak a}^{\ast}_{\mathbb C}$. Moreover, for the original
ambient projection $P:E\to G$,
$$
dP(X)=c_0^{-1}(A(X))
\qquad(X\in\widehat{\mathfrak a}).
$$

**Proof.** Apply the original identity-component covering theorem.
Apply the original canonical identity-component theorem to the full
spherical family. The two restricted retractions agree by their
ambient point identities. Compose the two literal complementary-series
equalities. The constituent assertion is the one supplied by the
covering theorem. Differentiating $P=\iota\circ q$ and using the
original Cartan coordinate formulas for $d\iota$ and $dq$ proves the
last identity. $\square$

**Theorem (the common-cover geometry under the original hypotheses).**
For $i=1,2$, let $\mathbf G_i$ be a smooth geometrically connected
affine real algebraic group, let $\mathbf T_i$ be a geometric maximal
torus split over $\mathbb R$, and let $\mathbf B_i$ be a geometric
Borel containing $\mathbf T_i$. Let $\vartheta_i$ be an algebraic
involution with compact associated compact real form. Write
$G_i=\mathbf G_i(\mathbb R)$, let $\theta_i$ be the induced
involution, and assume
$B_i\cap\theta_i(B_i)=\mathbf T_i(\mathbb R)$.

For every local Lie algebra isomorphism $F_0:\mathfrak g_1\to
\mathfrak g_2$, the original torus differentials give splitting Cartans
$\mathfrak a_i$ and regular Borel directions $H_i$ with the following
properties. There is an actual target inner correction $F$ of $F_0$
which intertwines the two original involutions, maps
$\mathfrak a_1$ onto $\mathfrak a_2$, and sends $H_1$ into the
positive system determined by $H_2$. There is a connected finite
central common cover of the actual identity components whose ambient
projections satisfy all four inverse-image and differential identities
in the preceding common-cover theorem. The actual torus and algebraic
Borel differential images remain the original ones.

**Proof.** Apply the simultaneous geometric spherical-data theorem to
each original group, retaining its original faithful realization,
normalized root family, Borel direction, retraction and global factors.
The original torus differential equivalence gives its prescribed
Cartan range. The original algebraic Borel differential image is its
Cartan plus positive root spaces. The prescribed-direction contraction
theorem therefore gives the first Borel contraction criterion. In the
second group, equality of root signs preserves that same positive-root
sum, so the theorem gives the contraction criterion uniformly for every
regular direction in the original target chamber.

All assumptions of the compatible finite common-cover theorem are now
conclusions of the original geometric constructions. Apply that theorem
with the same original retractions and factors and the given $F_0$.
It gives the asserted corrected equivalence and actual common cover,
including every full original subgroup inverse-image identity.
$\square$

**Theorem (common logarithms through the original base Cartan).** Let
$P_i:E\to G_i$ be smooth homomorphisms of finite-dimensional real Lie
groups. Suppose that $dP_1$ is injective and that an isomorphism
$F:\mathfrak g_1\to\mathfrak g_2$ satisfies $F\circ dP_1=dP_2$.
Let $\widehat B\subseteq E$ and $B_i\subseteq G_i$ have their
original compatible subgroup Lie structures, and let
$q_i:\widehat B\to B_i$ be the smooth original restrictions. Suppose
that $\widehat B$ has finitely many components and that $G_1$ has a
faithful smooth linear representation. Define
$$
j=dP_1\circ d\widehat\iota:
\operatorname{Lie}(\widehat B)\longrightarrow\mathfrak g_1.
$$
Let $F(\mathfrak a_1)=\mathfrak a_2$, write $f=F|_{\mathfrak a_1}$,
and suppose that
$$
j(\operatorname{Lie}(\widehat B))
=\mathfrak a_1+\sum_{\alpha(H_1)>0}\mathfrak g_{1,\alpha}.
$$
Let $\ell_i:B_i\to(V_i,+)$ be the original smooth logarithms, with
their original full-Cartan differentials given by
$c_i:\mathfrak a_i\to V_i$. Then
$$
\ell_1\circ q_1=(c_1\circ f^{-1}\circ c_2^{-1})\circ\ell_2\circ q_2.
$$

**Proof.** The map $j$ is injective because both constituent actual
differentials are injective. Restrict the original faithful first base
representation through $P_1$ and the original common Borel inclusion.
Its differential is injective for the same reason. The original
commuting inclusion squares give
$$
d\iota_1\circ dq_1=j,
\qquad d\iota_2\circ dq_2=F\circ j.
$$
For $Y$ with $X=j(Y)\in\mathfrak a_1$, the chain rule and the
original full-Cartan identities therefore give
$$
d(\ell_1\circ q_1)_1(Y)=c_1(X),\qquad
d(\ell_2\circ q_2)_1(Y)=c_2(f(X)).
$$
These differentials agree after the displayed coordinate transition.
Apply the original Borel logarithm comparison theorem to the injective
map $j$ and its stated original first-base positive-root image.
$\square$

**Proposition (the covering family in the original base coordinates).**
Under the full original spherical-covering theorem, retain the actual
covering Cartan $\widehat{\mathfrak a}$, its coordinate isomorphism
$A:\widehat{\mathfrak a}\to V$, the actual lifted retraction
$\widehat m$, and the actual lifted logarithm $\widehat\ell$. Write
$q_B:\widehat B\to B$ for the original restricted ambient projection.
The actual lifted logarithm satisfies
$A\widehat\ell=\ell\circ q_B$.

For a parameter $\nu\in\operatorname{Hom}_{\mathbb R}(V,\mathbb C)$,
the actual covering-Cartan family at $\nu\circ A$ is equivalent to
the normalized family on the same original group and subgroups with
retraction $\widehat m$, logarithm $\ell\circ q_B$, original base
positive-root set, and parameter $\nu$. This equivalence identifies
the original distinguished constituents and their unitarizability.
Consequently the full original spherical complementary-series set
equals that of this covering-coordinate realization as a literal
subset of $\operatorname{Hom}_{\mathbb R}(V,\mathbb C)$.

**Proof.** Apply the normalization comparison to the two original
logarithms and the coordinate map $A^{-1}$. Its logarithm hypothesis
is the displayed actual coordinate identity. For every root functional
$\alpha$ on $V$,
$$
(\alpha\circ A)\circ A^{-1}=\alpha.
$$
Thus the literal root Finset in the second family is precisely the
original base root Finset. The normalization theorem identifies the
distinguished constituents and real invariant Hermitian forms and
gives their existence for every base-coordinate parameter. Compose
its parameter map with the covering theorem's map
$\nu\mapsto\nu\circ A$. Their composite is the identity, proving
the literal equality of complementary-series subsets. $\square$

**Corollary (normalization on the two original subgroup expressions).**
Let two normalized spherical families on the same real Lie group use
subgroups $B_1,K_1$ and $B_2,K_2$. Suppose that $B_1=B_2$ and
$K_1=K_2$. Identify each pair by the canonical equality isomorphism.
If their original logarithms agree under a specified Cartan coordinate
isomorphism and their original positive-root sets have the corresponding
pullback relation, then the normalization theorem identifies their
distinguished constituents and gives the same dual-coordinate equality
of complementary-series sets. Existence of the distinguished constituent
for every parameter in the first family implies existence in the second.

**Proof.** Substitute the two subgroup equalities. The assertions are
then precisely those of the original normalization theorem, with the
two original finite retractions and original logarithms retained.
$\square$
**Proposition (the original projections of the common Borel).** Let
$P_i:E\to G_i$ be smooth homomorphisms of finite-dimensional real Lie
groups. Suppose that $P_1$ is a covering map and a local diffeomorphism.
Let $B_i\subseteq G_i$ be Lie subgroups with smooth original inclusions,
and suppose that $P_1^{-1}(B_1)=P_2^{-1}(B_2)$. Equip
$\widehat B=P_1^{-1}(B_1)$ with the atlas pulled back from $B_1$.
Then both original restricted projections $q_i:\widehat B\to B_i$
are smooth, the inclusion $\widehat\iota:\widehat B\to E$ is smooth,
and the two original inclusion squares commute. Moreover,
$$
\operatorname{im}(dP_1\circ d\widehat\iota)
 =\operatorname{im}(d\iota_1).
$$

**Proof.** The restricted first projection is a covering map, so its
pullback atlas makes it a local diffeomorphism. Smoothness of the
original common inclusion and its differential image follow from the
covering inverse-image theorem. The second restricted projection is
continuous by the subspace topology and the given subgroup equality.
A continuous homomorphism of finite-dimensional real Lie groups is
smooth. The inclusion squares commute on every group element. Their
differentials therefore commute. Since $dq_1$ is surjective,
$\operatorname{im}(d\iota_1\circ dq_1)=\operatorname{im}(d\iota_1)$,
which proves the assertion. $\square$



**Theorem (the two original families on the same common cover).**
Let the two full original spherical families satisfy the hypotheses of
the original covering theorem. Let $q_i:E\to G_i^0$ be surjective
covering homomorphisms and local diffeomorphisms, and set
$P_i=\iota_i\circ q_i$, where $\iota_i:G_i^0\to G_i$ is the original
inclusion. Suppose that
$$
P_1^{-1}(B_1)=P_2^{-1}(B_2),\qquad
P_1^{-1}(K_1)=P_2^{-1}(K_2).
$$
Let $F:V_2\to V_1$ be a specified real linear isomorphism. Suppose that
on the common original Borel,
$$
\ell_1\circ P_1=F\circ\ell_2\circ P_2,
$$
and that the original positive-root sets satisfy
$\Phi_2^+=\{\alpha\circ F:\alpha\in\Phi_1^+\}$.
Write $C_i\subseteq\operatorname{Hom}_{\mathbb R}(V_i,\mathbb C)$
for the complementary-series set of the full original spherical family.
Then
$$
C_1=\{\nu:\nu\circ F\in C_2\}.
$$

**Proof.** Apply the original-coordinate covering theorem to each full
original family. It identifies $C_i$ with the complementary-series
set of its original coordinate realization on $E$. Identify the two
original Borel and compact inverse images by their proved equalities.
The stated logarithm and root identities are precisely the hypotheses
of the normalization theorem. That theorem gives the displayed
parameter change for the two covering realizations, retaining their
original distinguished constituents. Combining these three set
equalities proves the assertion. $\square$


**Corollary (the logarithm identity for the original finite common cover).**
Let the original ambient common-cover homomorphisms satisfy
$e\circ dP_1=dP_2$, where $e:\mathfrak g_1\to\mathfrak g_2$ is a
real Lie algebra isomorphism carrying $\mathfrak a_1$ onto
$\mathfrak a_2$. Suppose that the original first covering has finite
kernel, the two full Borel inverse images are equal, and the first
original finite Cartan retraction has simply connected, locally path
connected kernel. Suppose also that the original first Borel Lie image
is $\mathfrak a_1$ plus its positive root spaces, and that the two
original logarithm differentials have their full-Cartan coordinate
formulas. Let $f:\mathfrak a_1\to\mathfrak a_2$ be the restriction
of $e$, and let $c_i:\mathfrak a_i\to V_i$ be the original coordinate
isomorphisms. Then on the common Borel,
$$
\ell_1(P_1b)=(c_1\circ f^{-1}\circ c_2^{-1})\ell_2(P_2b).
$$

**Proof.** The finite inverse-image component theorem gives finitely
many components of the actual common Borel. Its original pullback
atlas gives both smooth restricted projections and their original
commuting inclusion squares. The composite first differential has
exactly the first original Borel Lie image. Apply the base-Cartan
logarithm theorem with the original faithful first base representation.
Its conclusion is the asserted equality. $\square$


**Theorem (the original geometric families and the compatible Cartan map).**
Let $\mathbf G_i$ be smooth geometrically connected affine algebraic
groups over $\mathbb R$. Let $\mathbf T_i$ be geometric maximal split
tori and let $\mathbf B_i$ be geometric Borel subgroups containing
$\mathbf T_i$. Let $\vartheta_i$ be algebraic involutions with compact
real forms, and suppose that
$B_i\cap\vartheta_i(B_i)=T_i$, where $G_i=\mathbf G_i(\mathbb R)$,
$B_i=\mathbf B_i(\mathbb R)$ and $T_i=\mathbf T_i(\mathbb R)$.
Set $K_i=G_i^{\vartheta_i}$ and $M_i=B_i\cap K_i$.
Let $e_0:\mathfrak g_1\to\mathfrak g_2$ be a real Lie algebra
isomorphism. The original geometric families admit compatible original
Cartan coordinates $c_i:\mathfrak a_i\to V_i$ and a Lie algebra
isomorphism $e:\mathfrak g_1\to\mathfrak g_2$ such that
$e(\mathfrak a_1)=\mathfrak a_2$ and $e$ identifies the two prescribed
positive Borel chambers. Moreover, there exist
$Y\in[\mathfrak g_2,\mathfrak g_2]$ and $u,v\in K_2^0$ such that
$$
e=\operatorname{Ad}(v)\operatorname{Ad}(u)
  \operatorname{Ad}(\exp Y)^{-1}e_0.
$$
Write $f=e|_{\mathfrak a_1}$ and
$F=c_1\circ f^{-1}\circ c_2^{-1}$. For the same original inducing
retractions and logarithms, the full spherical complementary-series
sets satisfy
$$
C_1=\{\nu:\nu\circ F\in C_2\}.
$$
For every pair of scalar representations $\delta_i$ of $M_i$ trivial
on $M_i\cap G_i^0$, there exist compact scalar representations $\mu_i$
of $K_i$ extending $\delta_i$ and trivial on $K_i\cap G_i^0$.
The complementary-series sets of their original distinguished
constituents satisfy the same equality with this same map $F$.

**Proof.** Apply the simultaneous original geometric theorem to each
group. Retain each resulting original section, projection, finite
retraction, logarithm, Cartan coordinate isomorphism and positive Borel
direction. The original root family and faithful Cartan realization
construct the compatible corrected isomorphism $e$ and its actual
finite graph cover. On this cover the full original compact and Borel
inverse images agree. The original full-Cartan logarithm formulas,
together with the actual differential relation $e\circ dP_1=dP_2$,
give $\ell_1P_1=F\ell_2P_2$ by the original finite-cover logarithm
theorem. The original root bijection gives the literal positive-root
pullback by $F$. The common-cover family theorem now proves the stated
spherical equality for the full original groups.

For each $\delta_i$, the original compact extension theorem gives
$\mu_i$ uniformly for all inducing parameters. For the same original
retraction and logarithm, the scalar-to-spherical theorem identifies
the corresponding scalar complementary-series set with $C_i$.
Substituting these two equalities into the spherical equality proves
the last assertion. $\square$

The map in this theorem is the displayed compatible corrected Cartan
map. Identification with any separately prescribed Cartan map requires
the corresponding additional parameter-invariance theorem.


**Definition.** An algebraic complex representation $\rho:G\to
\operatorname{GL}_{\mathbb C}(V)$ is *algebraically irreducible* if
$V\ne0$ and the only $G$-invariant complex vector subspaces of $V$
are $0$ and $V$. No topology on $V$ is part of this definition.

**Proposition (finite index for algebraically irreducible representations).**
Let $G$ be a group, let $H\subseteq G$ have finite index, and let
$\rho:G\to\operatorname{GL}_{\mathbb C}(V)$ be algebraically irreducible.
The restriction $\rho|_H$ is a finite direct sum of algebraically
irreducible representations. For every nonzero $H$-invariant complex
subspace $W\subseteq V$, the following conditions are equivalent:

1. $V$ admits a $G$-invariant positive definite Hermitian scalar product.
2. $W$ admits an $H$-invariant positive definite Hermitian scalar product.

**Proof.** Apply the finite-index semisimplicity theorem to the original
$G$-action and the zero Lie algebra action. The resulting generated
operator algebra is precisely the complex algebra generated by
$\rho(H)$, because adjoining the zero operator adds no generators.
Its simple submodules are exactly the algebraically irreducible
$H$-invariant subspaces. This proves the finite decomposition without
any dimension or admissibility hypothesis.

If $V$ admits such a scalar product, its restriction to $W$ has the
required properties. Conversely, semisimplicity gives an $H$-equivariant
projection $P:V\to W$. If $b_W$ is the prescribed scalar product,
choose representatives $t$ of the right cosets $H\backslash G$ and put
$$
b(v,w)=\sum_{Ht\in H\backslash G}b_W(P\rho(t)v,P\rho(t)w).
$$
The terms are independent of the chosen representatives. Right
multiplication permutes the cosets, so $b$ is $G$-invariant. The form
is positive semidefinite and nonzero. Its radical is the intersection
of the kernels of $P\rho(t)$, hence is a proper $G$-invariant
subspace. Algebraic irreducibility makes that radical zero. Thus $b$
is positive definite. $\square$

This proposition concerns algebraic irreducibility and algebraic
invariant scalar products. It asserts no equivalence with topological
irreducibility or unitarizability relative to a prescribed topology.


**Proposition (Cartan conjugacy fixing the product fixed space).**
Let $Q$ be the original finite-dimensional real Killing ideal in a real
Lie algebra, let $\theta_1,\theta_2$ be Cartan involutions of $Q$, and
put $T=\theta_1\theta_2$. In the original ambient Lie group realization,
the inner conjugacy theorem admits the same correcting exponential
$g=\exp(Y)$ and induced Lie automorphism $S$ with both properties
$$
S\theta_2=\theta_1S,\qquad
SZ=Z\quad\text{for every }Z\in Q\text{ such that }TZ=Z.
$$

**Proof.** Choose the positive eigenbasis of $T$ and the original inner
logarithm $\operatorname{ad}(X)=\log T$, and take $Y=X/2$ as in the
inner conjugacy theorem. The actual ambient adjoint exponential acts
on an eigenvector $Z$ of eigenvalue $\mu$ by
$$
\operatorname{Ad}(\exp Y)Z
 =\exp\bigl(\tfrac12\log\mu\bigr)Z.
$$
For $TZ=Z$, substitute $\mu=1$. Since $\log1=0$, this expression is
$Z$. The original restriction identity for $S$ gives $SZ=Z$.
The original conjugacy argument gives the first identity for this same
$Y$ and $S$. $\square$


**Corollary (full reductive conjugacy fixing the common negative space).**
Let $\mathfrak g=\mathfrak z+[\mathfrak g,\mathfrak g]$ be the original
real reductive Lie algebra, where $\mathfrak z$ is its full centre.
Suppose that $\theta_1,\theta_2$ negate $\mathfrak z$ and induce
Cartan involutions on the original derived ideal. The correcting
original exponential $g$ can be chosen so that
$$
\operatorname{Ad}(g)\theta_2=\theta_1\operatorname{Ad}(g)
$$
and $\operatorname{Ad}(g)X=X$ whenever
$\theta_1X=\theta_2X=-X$.

**Proof.** Use the preceding proposition on the original derived ideal.
The actual adjoint exponential fixes the centre, since every bracket
with a central vector is zero. Write $X=Z+W$, with $Z\in\mathfrak z$
and $W\in[\mathfrak g,\mathfrak g]$. The product
$T=\theta_1\theta_2$ fixes $X$ and fixes $Z$, so $TW=W$.
The preceding proposition fixes $W$. Therefore the same original
adjoint exponential fixes $X$. Its intertwining identity holds on the
centre and on the derived ideal, hence on their sum. $\square$


**Corollary (correction preserving a prescribed Cartan restriction).**
Let $e_0:\mathfrak g_1\to\mathfrak g_2$ be a real Lie algebra
isomorphism, and let $\theta_i$ satisfy the full reductive conjugacy
hypotheses. There is an original target exponential $g\in G_2^0$ for
which $e=\operatorname{Ad}(g)^{-1}e_0$ intertwines $\theta_1$ and
$\theta_2$ and
$$
eX=e_0X\quad\text{whenever}\quad
\theta_1X=-X,\qquad \theta_2(e_0X)=-e_0X.
$$
In particular, if $e_0(\mathfrak a_1)=\mathfrak a_2$ and each
$\theta_i$ negates $\mathfrak a_i$, then
$e|_{\mathfrak a_1}=e_0|_{\mathfrak a_1}$.

**Proof.** Transport $\theta_1$ to
$\eta=e_0\theta_1e_0^{-1}$ on $\mathfrak g_2$. Apply the preceding
corollary to $\eta$ and $\theta_2$. If the displayed hypotheses on
$X$ hold, then both $\eta$ and $\theta_2$ negate $e_0X$.
Consequently $\operatorname{Ad}(g)$ fixes $e_0X$, and its inverse fixes
$e_0X$ as well. This proves the asserted pointwise identity. For
$X\in\mathfrak a_1$, both displayed hypotheses follow from the two
Cartan-negation identities and the prescribed Cartan image equality.
$\square$


**Theorem (finite common cover preserving the prescribed positive Cartan map).**
Retain the original two-group finite common-cover hypotheses. Suppose
that the prescribed Lie algebra isomorphism $e_0$ maps
$\mathfrak a_1$ onto $\mathfrak a_2$ and identifies their two original
positive systems. There is a corrected isomorphism $e$ defining the
actual finite common cover such that
$$
e|_{\mathfrak a_1}=e_0|_{\mathfrak a_1}.
$$
The full original compact, Borel and Cartan inverse images agree on
that same cover. Its original projections have finite central kernels,
are proper, and have their prescribed actual differential relation.

**Proof.** Each original involution negates its split Cartan. Apply the
preceding correction theorem to obtain an intertwining isomorphism
$e$ whose restriction to $\mathfrak a_1$ equals the prescribed
restriction of $e_0$. Consequently $e$ has the same Cartan image and
the same positive-root signs as $e_0$. The original root bijection
preserves regularity of the chosen direction. Construct the actual
finite graph cover for this $e$. The original ambient covering theorem
gives its finite central kernels, properness and differential relation.
The original compact retractions and the intertwining identity give
equality of the full compact inverse images. The same lifted regular
direction and the two original contraction criteria give equality of
the full Borel inverse images. The Cartan image and differential
relation give equality of the Cartan inverse images. $\square$


**Theorem (the original families under every prescribed positive Cartan map).**
Under the two original geometric hypotheses, the original sections,
projections, finite retractions, logarithms, Cartan coordinates and
positive directions may be chosen once with the following property.
For every prescribed real Lie algebra isomorphism $e_0$ carrying
$\mathfrak a_1$ onto $\mathfrak a_2$ and their two original positive
systems onto one another, set
$$
F_0=c_1\circ(e_0|_{\mathfrak a_1})^{-1}\circ c_2^{-1}.
$$
The full original spherical complementary-series sets satisfy
$$
C_1=\{\nu:\nu\circ F_0\in C_2\}.
$$
The same assertion holds for every pair of original scalar Cartan types
trivial on the ambient identity components, with their original compact
extensions. All these assertions use those same original inducing maps.

**Proof.** Construct the two original geometric families before choosing
$e_0$. For each such $e_0$, the preceding common-cover theorem gives an
intertwining isomorphism $e$ with
$e|_{\mathfrak a_1}=e_0|_{\mathfrak a_1}$. Thus the coordinate map in
the actual common-Borel logarithm identity is exactly $F_0$.
The original root bijection for $e_0$ gives the positive-root pullback
by this same $F_0$. Apply the original common-cover comparison theorem
to obtain the displayed equality for the full original spherical
families. The same-map scalar-to-spherical theorem and the original
parameter-uniform compact extensions give the equality for the stated
scalar types. $\square$


**Lemma (the positive system determined by the original Borel Lie image).**
Let $\mathfrak a$ be a Cartan subalgebra of a finite-dimensional real
Lie algebra $\mathfrak g$. For $H\in\mathfrak a$, put
$$
\mathfrak b_H=\mathfrak a+
 \sum_{\alpha(H)>0}\mathfrak g_\alpha,
$$
where $\mathfrak g_\alpha$ denotes the original generalized root space.
For every nonzero root $\beta$,
$$
\mathfrak g_\beta\subseteq\mathfrak b_H
 \quad\Longleftrightarrow\quad \beta(H)>0.
$$
Consequently $\mathfrak b_H=\mathfrak b_J$ implies
$\beta(H)>0\Longleftrightarrow\beta(J)>0$ for every root $\beta$.

**Proof.** The implication from right to left follows from the definition
of $\mathfrak b_H$. Suppose that $\beta(H)\le0$. The function $\beta$
is distinct from the zero weight and from every positive weight included
in $\mathfrak b_H$. Independence of the generalized weight spaces
therefore makes $\mathfrak g_\beta$ disjoint from the sum of those
weight spaces. The zero generalized root space is $\mathfrak a$,
since $\mathfrak a$ is a Cartan subalgebra. Thus
$\mathfrak g_\beta\cap\mathfrak b_H=0$. A nonzero root has a nonzero
root space, so $\mathfrak g_\beta$ cannot be contained in
$\mathfrak b_H$. This proves the equivalence. Apply it to both equal
subspaces to obtain the last assertion. $\square$

**Corollary.** Suppose that a prescribed Lie isomorphism $e_0$ maps the
two original Cartans onto one another and maps their original positive
Borel Lie images onto one another. Then its prescribed Cartan
restriction identifies the two original positive systems.

**Proof.** Transport the original positive-root-space sum through
$e_0$. It is the target sum for the image of the source direction.
The stated Borel Lie image equality and the preceding lemma identify
its positive-root signs with those of the original target direction.
$\square$


**Corollary (the prescribed comparison from the original inclusion differentials).**
Let the two groups satisfy the original geometric hypotheses, and write
$j_i:T_i\to G_i$ and $i_i:B_i\to G_i$ for the actual original algebraic
real-point inclusions. The same original families satisfy the prescribed
comparison theorem for every real Lie algebra isomorphism $e_0$ such
that
$$
e_0(\operatorname{im}dj_1)=\operatorname{im}dj_2,
\qquad e_0(\operatorname{im}di_1)=\operatorname{im}di_2.
$$
The parameter map is the dual of the actual restriction of this $e_0$
to the original Cartans, in their original torus coordinates.

**Proof.** The original torus-coordinate formulas identify
$\operatorname{im}dj_i$ with $\mathfrak a_i$. Thus the first identity
is the required original Cartan image equality. The original Borel Lie
image formulas and the second identity imply equality of the positive
systems by the preceding lemma. Apply the prescribed-positive-map
theorem to the same original inducing maps. $\square$


**Definition.** Let $R$ be a complex algebra, let $V$ be an $R$-module,
let $v\in V$, and let $\ell:V\to\mathbb C$ be complex linear with
$\ell(v)=1$. The *normalized cyclic coefficient* of $(V,v,\ell)$ is
the function $c:R\to\mathbb C$ defined by $c(r)=\ell(rv)$.

**Proposition (uniqueness from the normalized cyclic coefficient).**
Let $V,W$ be simple left modules over a complex algebra $R$. Choose
$v\in V$, $w\in W$ and complex linear functionals
$\ell_V:V\to\mathbb C$, $\ell_W:W\to\mathbb C$ with
$\ell_V(v)=\ell_W(w)=1$. Suppose that
$$
\ell_V(rv)=\ell_W(rw)\qquad\text{for every }r\in R.
$$
Then there is a unique $R$-linear isomorphism $E:V\to W$ such that
$E(rv)=rw$ for every $r\in R$. It also satisfies
$\ell_W\circ E=\ell_V$.

**Proof.** For a nonzero linear functional $\ell$ on a simple module
$U$, the subspace
$$
N_\ell=\{x\in U:\ell(sx)=0\text{ for every }s\in R\}
$$
is an $R$-submodule: for $x\in N_\ell$ and $r,s\in R$,
$\ell(s(rx))=\ell((sr)x)=0$. It is proper because $\ell\ne0$.
Simplicity therefore gives $N_\ell=0$.

The maps $p_V:R\to V$, $r\mapsto rv$, and $p_W:R\to W$,
$r\mapsto rw$, are surjective, since $v,w$ are nonzero and the modules
are simple. If $p_V(r)=0$, then for every $s\in R$,
$$
\ell_W(s(rw))=\ell_W((sr)w)=\ell_V((sr)v)=0.
$$
Thus $rw\in N_{\ell_W}=0$, so $p_W(r)=0$. Interchanging the modules
gives $\ker p_V=\ker p_W$. Their two original quotient descriptions
therefore give an $R$-linear isomorphism $E$ with $E(rv)=rw$.
Surjectivity of $p_V$ proves uniqueness. The assumed coefficient
equality on $rv$, together with the same surjectivity, gives
$\ell_W\circ E=\ell_V$. $\square$


**Definition.** Let $K$ be the original compact group and let
$\mathfrak g_{\mathbb C}$ be the original complex Lie algebra.
Let $R=\mathbb C\langle K\sqcup\mathfrak g_{\mathbb C}\rangle$ denote
the free associative unital complex algebra on their disjoint union.
For specified original actions $\rho$ and $\sigma$, let
$q_{\rho,\sigma}:R\to A_{\rho,\sigma}$ be the algebra homomorphism
sending a generator $k\in K$ to the original compact operator and a
generator $X\in\mathfrak g_{\mathbb C}$ to the original Lie operator,
where $A_{\rho,\sigma}$ is the original algebra generated by those
operators.

**Lemma.** The original homomorphism $q_{\rho,\sigma}$ is surjective.
Every original simple $A_{\rho,\sigma}$-module remains simple under
restriction along $q_{\rho,\sigma}$.

**Proof.** The range contains each original compact and Lie generator,
and contains the scalar operators. It therefore contains the complex
algebra generated by those operators, which is
$A_{\rho,\sigma}$ by its original definition. This proves surjectivity.
A subspace is stable under every element of $R$ if and only if it is
stable under every element of $A_{\rho,\sigma}$, by surjectivity.
Thus the two submodule lattices agree on the same original vector
space, and simplicity is preserved. $\square$


**Proposition (coefficient comparison of the original subquotients).**
Let $(\rho,\sigma)$ and $(\pi,\tau)$ be two actions of the same group
$K$ and complex Lie algebra $\mathfrak g_{\mathbb C}$, with original
generated algebras $A_1,A_2$. Let $P/N$ and $S/T$ be original simple
subquotients over $A_1,A_2$, respectively. Choose vectors $v,w$ and
complex linear functionals $\ell_1,\ell_2$ on these respective quotients
with $\ell_1(v)=\ell_2(w)=1$. Let $q_i:R\to A_i$ be their original
free-algebra homomorphisms. If
$$
\ell_1(q_1(r)v)=\ell_2(q_2(r)w)\qquad(r\in R),
$$
there is a complex linear isomorphism $E:P/N\to S/T$ intertwining
the original compact and complex Lie actions. Moreover,
$Ev=w$ and $\ell_2\circ E=\ell_1$.

**Proof.** Surjectivity of each $q_i$ preserves simplicity of each
original quotient under restriction to $R$. Apply normalized cyclic
coefficient uniqueness on these same original quotient spaces. The
resulting $R$-linear isomorphism intertwines the action of every free
algebra generator. Applying this to each $k\in K$ and each
$X\in\mathfrak g_{\mathbb C}$ gives precisely the two original
intertwining identities. Its remaining properties are those of the
cyclic-coefficient theorem. $\square$


**Corollary (distinguished unitarity from the original coefficients).**
Suppose the two original joint actions have distinguished spherical
constituents, represented by the original simple quotients $P/N$ and
$S/T$. Let $f:\mathbb C\to P/N$ and $f':\mathbb C\to S/T$ be their
nonzero original trivial-type intertwiners. Normalize complex linear
functionals $\ell_1,\ell_2$ by
$\ell_1(f(1))=\ell_2(f'(1))=1$. If their original cyclic coefficients
over $R$ agree, the two distinguished constituents are unitarizable
simultaneously.

**Proof.** The preceding proposition gives an isomorphism of the
original quotient spaces intertwining the compact and complex Lie
actions. Its identity on each element $1\otimes X$, with $X$ in the
original real Lie algebra, gives the real infinitesimal intertwining
identity. Pullback by this complex linear isomorphism preserves the
positivity, Hermitian symmetry, compact invariance and real infinitesimal
invariance of the original form. Apply the original independence of the
distinguished quotient representative on both sides. $\square$


**Lemma (the compact mean in the original representation).**
Let $K$ be a compact real Lie group, and let $\rho$ be a smooth locally
finite complex representation on $V$. For every $x\in V$, there exists
$a\in V^K$ such that $\ell(a)=\ell(x)$ for every $K$-invariant complex
linear functional $\ell:V\to\mathbb C$.

**Proof.** Choose a finite-dimensional smooth invariant subspace
$S\subseteq V$ containing $x$. Let $dk$ be Haar measure of total mass
one, and form
$$
a_S=\int_K\rho|_S(k)x\,dk\in S.
$$
The integrand is continuous, so the integral exists in the
finite-dimensional space $S$. For every $g\in K$, continuity of the
linear map $\rho|_S(g)$ and left invariance of Haar measure give
$$
\rho|_S(g)a_S=\int_K\rho|_S(gk)x\,dk=a_S.
$$
Thus the image $a$ of $a_S$ in the original $V$ belongs to $V^K$.
The restriction of any complex linear $\ell$ to $S$ is continuous.
If $\ell$ is $K$-invariant, then
$$
\ell(a)=\int_K\ell(\rho(k)x)\,dk=\int_K\ell(x)\,dk=\ell(x).
$$
This proves the assertion on the original vector space. $\square$


**Definition.** A complex linear functional $\ell:V\to\mathbb C$ is
$K$-invariant if $\ell(\rho(k)x)=\ell(x)$ for every $k\in K$ and
$x\in V$.

**Proposition (the normalized compact-invariant functional).**
Let $\rho$ be a smooth locally finite complex representation of a
compact real Lie group $K$. Suppose that $\dim_{\mathbb C}V^K=1$,
and fix $0\ne v\in V^K$. There is a unique $K$-invariant complex
linear functional $\ell:V\to\mathbb C$ satisfying $\ell(v)=1$.

**Proof.** Choose a complex linear functional $\ell_0$ with
$\ell_0(v)=1$, and let $dk$ be normalized Haar measure. Define
$$
\ell(x)=\int_K\ell_0(\rho(k^{-1})x)\,dk.
$$
For every $x$, the scalar integrand is continuous: restrict to an
original finite-dimensional smooth invariant subspace containing $x$,
where every linear functional is continuous. The scalar integral
therefore exists, and linearity of integration proves complex
linearity of $\ell$. For $g\in K$, the substitution $k\mapsto g^{-1}k$
and left invariance of Haar measure give
$\ell(\rho(g)x)=\ell(x)$. Since $v$ is fixed, $\ell(v)=1$.

For uniqueness, let $\ell_1,\ell_2$ be two such functionals and fix
$x\in V$. By the preceding lemma, there is $a\in V^K$ with
$\ell_i(a)=\ell_i(x)$ for both $i$. Write $a=cv$ using the prescribed
one-dimensional fixed line. Then
$\ell_1(x)=c=\ell_2(x)$. Since $x$ was arbitrary, the two original
functionals agree. $\square$


**Corollary (the normalized functional on the original spherical quotient).**
Let the original compact action on $V$ be smooth locally finite, with
$\dim V^K=1$. Let $P/N$ be any original subquotient of the joint action
algebra containing a nonzero trivial-type intertwiner
$f:\mathbb C\to P/N$. On this actual quotient there is a unique
$K$-invariant complex linear functional $\ell$ with $\ell(f(1))=1$.

**Proof.** The original inclusion and quotient maps are compact
intertwiners, so smooth local finiteness passes to $P$ and then to
$P/N$. The vector $f(1)$ is fixed and nonzero: if $f(1)=0$, complex
linearity gives $f(c)=cf(1)=0$ for every $c$, contradicting $f\ne0$.
Exactness of compact invariants, applied to these same maps, gives
$\dim(P/N)^K=1$ from the original ambient dimension and this nonzero
fixed vector. Apply the preceding proposition on this actual original
quotient. $\square$


**Proposition (naturality with the original normalization factor).**
Let $F:V\to W$ be a $K$-equivariant complex linear map. Suppose the
original representation on $V$ is smooth locally finite, with
$\dim V^K=1$, and fix $0\ne v\in V^K$. Let $\ell_V,\ell_W$ be
original $K$-invariant complex linear functionals such that
$\ell_V(v)=c\ne0$ and $\ell_W(Fv)=1$. Then
$$
\ell_W\circ F=c^{-1}\ell_V.
$$

**Proof.** Both sides are $K$-invariant complex linear functionals on
the original source representation, and both have value one at $v$.
The uniqueness theorem gives their equality. $\square$


**Theorem (the original quotient coefficient computed in the ambient representation).**
Let the original compact action on $V$ be smooth locally finite, with
$\dim V^K=1$, and let $A$ be its original joint action algebra. Fix
$0\ne v\in V^K$. Let $P/N$ be an original subquotient carrying a
nonzero original trivial-type intertwiner $f:\mathbb C\to P/N$.
Let $\ell_V$ and $\ell_Q$ be original compact-invariant functionals
normalized by $\ell_V(v)=\ell_Q(f(1))=1$. Then
$$
\ell_Q(a f(1))=\ell_V(av)\qquad\text{for every }a\in A.
$$

**Proof.** Compact exactness lifts $f$ through the original quotient
map $q:P\to P/N$ to a compact intertwiner $\widetilde f:\mathbb C\to P$.
Put $p=\widetilde f(1)$. Then $q(p)=f(1)\ne0$, so both $p$ and its
image in $V$ are nonzero fixed vectors. Since $V^K=\mathbb Cv$, that
image is $cv$ for some $c\ne0$. The inclusion into $V$ and the
nonzero fixed vector also give $\dim P^K=1$.

The restriction of $\ell_V$ to $P$ has value $c$ at $p$, whereas
$\ell_Q\circ q$ has value one there. Naturality therefore gives
$\ell_Q\circ q=c^{-1}\ell_V|_P$. Since both original maps are
$A$-linear, for every $a\in A$,
$$
\ell_Q(af(1))=\ell_Q(q(ap))
 =c^{-1}\ell_V(ap)
 =c^{-1}\ell_V(a(cv))=\ell_V(av).
$$
All coefficients are thus computed on the original ambient carrier.
$\square$


**Theorem (distinguished unitarity from the ambient spherical coefficients).**
Let $(\rho,\sigma)$ and $(\pi,\tau)$ be two original joint actions of
the same compact real Lie group and complexified real Lie algebra.
Suppose their compact actions are smooth locally finite and their fixed
spaces are one-dimensional. Choose nonzero fixed vectors $v,w$ and
compact-invariant functionals $\ell_V,\ell_W$ normalized at those
vectors. If their original ambient coefficients satisfy
$$
\ell_V(q_{\rho,\sigma}(r)v)
 =\ell_W(q_{\pi,\tau}(r)w)\qquad(r\in R),
$$
their original distinguished spherical constituents are unitarizable
simultaneously.

**Proof.** The original fixed-space and smooth local finiteness theorems
give both distinguished spherical constituents. Choose their actual
original simple quotient representatives and nonzero trivial-type
intertwiners. The normalized quotient functionals exist uniquely by
the preceding results. The ambient coefficient formula identifies their
coefficients with the two displayed original ambient coefficients.
Consequently the actual quotient coefficients agree. Apply the original
quotient coefficient comparison and transport the invariant positive
Hermitian form along its original compact and real Lie equivalence.
$\square$


**Theorem (the original spherical vector and its Haar coefficient).**
For the original normalized spherical principal series $I(\nu)$,
retain its original inducing retraction and logarithm and its original
smooth factors $G=BK$. There is a unique compact-fixed inducing
function $v_\nu$ with $v_\nu(1)=1$. There is a compact-invariant
complex linear functional $\ell_\nu$ normalized by
$\ell_\nu(v_\nu)=1$ and given, on the original inducing functions, by
$$
\ell_\nu(f)=\int_K f(k^{-1})\,dk,
$$
where $dk$ is normalized Haar measure. For every operator $a$ in the
original joint action algebra, its ambient spherical coefficient is
therefore
$$
\ell_\nu(av_\nu)=\int_K(av_\nu)(k^{-1})\,dk.
$$
The construction applies to every complex inducing parameter.

**Proof.** The original global-factor theorem gives smooth local
finiteness, a one-dimensional fixed space and the original distinguished
spherical constituent. If a compact-fixed inducing function vanishes
at the identity, compact invariance makes it vanish on $K$.
Its original covariance and $G=BK$ make it vanish on $G$.
Thus evaluation at the identity is injective on the original fixed line.
A nonzero vector on that line has nonzero value there, so scaling gives
the unique $v_\nu$ with the stated normalization.

Apply the explicit Haar-average theorem to the original evaluation
functional $f\mapsto f(1)$. Right translation by $k^{-1}$ evaluates at
$k^{-1}$, giving exactly the displayed integral on the original
inducing functions. It is normalized because $v_\nu$ is compact fixed
and has value one at the identity. Substitute $av_\nu$ for $f$ to
obtain the coefficient formula. $\square$


**Lemma (extension from all positive odd integral parameters).**
Let $p,q\in\mathbb C[z]$. If $p(2n+1)=q(2n+1)$ for every
$n\in\mathbb N$, then $p=q$. Consequently, if two complex-valued
functions are polynomial in $z$ and agree at every $2n+1$, they agree
at every complex $z$.

**Proof.** The map $n\mapsto2n+1$ is injective into $\mathbb C$, so its
image is infinite. A nonzero complex polynomial has only finitely many
roots. Apply this fact to $p-q$. The functional assertion follows by
substituting the two polynomial expressions. $\square$

For the subsequent rank-one argument, the parameter $2n+1$ has compact
kernel $\sin^{2n}(t)$ on $[0,\pi]$. Thus the identities required for
the extension can be established by ordinary integration by parts on
a compact interval. Equality for the original principal-series
coefficients still requires the original action formulas.


**Lemma (the compact rank-one identities at positive odd parameters).**
For $n\in\mathbb N$, put $w_n(t)=\sin^{2n}t$ for $0\le t\le\pi$.
Let $F:\mathbb R\to\mathbb C$ be continuously differentiable. Then
$$
\begin{aligned}
\int_0^\pi w_n(t)\bigl((2n+2)\cos(2t)F(t)
  +\sin(2t)F'(t)\bigr)\,dt
 &=-2n\int_0^\pi w_n(t)F(t)\,dt,\\
\int_0^\pi w_n(t)\bigl((n+1)\sin(2t)F(t)
  +\sin^2(t)F'(t)\bigr)\,dt&=0.
\end{aligned}
$$
Moreover, $c_n=\int_0^\pi w_n(t)\,dt$ is strictly positive.

**Proof.** The double-angle identities and
$\sin^2t+\cos^2t=1$ give
$$
\begin{aligned}
\frac{d}{dt}\bigl(2\sin^{2n+1}t\cos t\,F(t)\bigr)
 &=w_n(t)\bigl(((2n+2)\cos(2t)+2n)F(t)
     +\sin(2t)F'(t)\bigr),\\
\frac{d}{dt}\bigl(\sin^{2n+2}t\,F(t)\bigr)
 &=w_n(t)\bigl((n+1)\sin(2t)F(t)+\sin^2(t)F'(t)\bigr).
\end{aligned}
$$
Both primitive functions vanish at $0$ and $\pi$. Integrate these two
identities and rearrange the first one. Finally $w_n$ is continuous,
nonnegative, and has value one at $\pi/2$, so its integral is positive.
$\square$

The Cartan and root expressions above are those needed for the
rank-one compact intertwiner at parameter $2n+1$. The remaining
parameter extension uses the preceding polynomial identity lemma,
after polynomial dependence and the original action identities have
been proved.


**Proposition (polynomial dependence of the cyclic coefficient).**
Let $V$ be a complex vector space and let $I$ be a set of generators.
Suppose that the operator assigned to each $i\in I$ at parameter
$z\in\mathbb C$ is $A_i+zB_i$, where $A_i,B_i\in\operatorname{End}_{\mathbb C}V$.
Let $T_z:\mathbb C\langle I\rangle\to\operatorname{End}_{\mathbb C}V$
be the resulting algebra homomorphism. For every $r$ in this free
algebra, $v\in V$ and complex linear $\ell:V\to\mathbb C$, the
function $z\mapsto\ell(T_z(r)v)$ is a complex polynomial.

**Proof.** Put $D=\operatorname{End}_{\mathbb C}V$ and lift each generator
to $A_i+XB_i\in D[X]$. Evaluation at the central element $z1_D$ is
multiplicative: every coefficient in $D$ commutes with $z1_D$.
Consequently the evaluated polynomial lift equals $T_z$ on every
generator, hence on the whole free algebra. Write its value at $r$ as
$\sum_j C_jX^j$. Then
$$
\ell(T_z(r)v)=\sum_j z^j\ell(C_jv),
$$
which is the required complex polynomial. $\square$


**Proposition (coefficient equality from a nonzero spherical intertwiner).**
Let $(\rho,\sigma)$ and $(\pi,\tau)$ be two original joint actions.
Assume the source compact representation is smooth locally finite with
one-dimensional fixed space. Let $v,w$ be original nonzero fixed
vectors with normalized invariant functionals $\ell_V,\ell_W$.
Suppose $T:V\to W$ intertwines the original compact and complex Lie
actions and $Tv=cw$ for some $c\ne0$. Then for every element $r$ of
the original common free algebra,
$$
\ell_V(q_{\rho,\sigma}(r)v)
 =\ell_W(q_{\pi,\tau}(r)w).
$$

**Proof.** Intertwining of the generators implies
$Tq_{\rho,\sigma}(r)=q_{\pi,\tau}(r)T$ by free-algebra induction.
The functional $c^{-1}\ell_W\circ T$ is compact invariant and has
value one at $v$, so uniqueness gives
$c^{-1}\ell_W\circ T=\ell_V$. Therefore
$$
\ell_V(q_{\rho,\sigma}(r)v)
 =c^{-1}\ell_W(q_{\pi,\tau}(r)Tv)
 =\ell_W(q_{\pi,\tau}(r)w).
$$
No invertibility of $T$ is used. $\square$


**Theorem (reflection identity from the integral-parameter intertwiners).**
Let the compact action $\rho$, its smooth locally finite carrier $V$,
its nonzero fixed vector $v$ and its normalized invariant functional
$\ell$ be fixed, with $\dim V^K=1$. Suppose that the original complex
Lie action at parameter $z$ is affine on every generator. For every
$n\in\mathbb N$, suppose there is an original compact and Lie
intertwiner from the action at $2n+1$ to the action at $-(2n+1)$
carrying $v$ to $c_nv$, where $c_n\ne0$. Then every original ambient
coefficient is unchanged by $z\mapsto-z$, for every $z\in\mathbb C$.

**Proof.** Fix an element $r$ of the original common free algebra.
The affine-generator theorem makes its two original coefficients at
$z$ and $-z$ complex polynomials in $z$. At $z=2n+1$, the stipulated
original intertwiner is nonzero on the original spherical line, so
the two coefficients agree by the preceding proposition. The infinite
odd-parameter polynomial identity proves equality at every complex
$z$. Since $r$ was arbitrary, the assertion holds for every original
coefficient. $\square$


**Proposition (spherical constituent comparison in a simple root).** Let
$J(\nu)$ be the distinguished spherical subquotient of the original
normalized principal series. Under the smooth factorization, Borel
differential, and normalized rank-one hypotheses of the integral
comparison, $J(\nu)$ and $J(s_\alpha\nu)$ are isomorphic for the compact
group and complex Lie algebra actions for every complex $\nu$ and each
positive simple root $\alpha$.

**Proof.** Write $\nu=\nu_0+z\alpha/2$, where
$z=\nu(\alpha^\vee)$ and $\nu_0(\alpha^\vee)=0$. The reflection sends
$z$ to $-z$. At $z=2n+1$ the compact integral intertwines both actions
and multiplies the restriction of the spherical vector to the compact
group by $\int_0^\pi\sin^{2n}(t)\,dt$. This scalar is nonzero, and
restriction to the compact group is injective by Borel covariance and
the product decomposition. The comparison of distinguished compact-type
subquotients along the affine line therefore gives the asserted
isomorphism at $z$ and $-z$. $\square$


**Lemma (differentiation of the compact-interval integral).**
Let $F,F_1:\mathbb R^2\to\mathbb C$ be continuous, and suppose
$\partial_xF(x,t)=F_1(x,t)$ for all $x,t\in\mathbb R$. For real
$a,b,x_0$,
$$
\left.\frac{d}{dx}\right|_{x=x_0}\int_a^b F(x,t)\,dt
 =\int_a^b F_1(x_0,t)\,dt.
$$

**Proof.** The continuous derivative $F_1$ is bounded on the compact
rectangle $[x_0-1,x_0+1]\times[\min(a,b),\max(a,b)]$.
This bound is integrable on the compact integration interval.
The integrand and derivative are measurable, and the original
integrand at $x_0$ is integrable by continuity. The dominated
differentiation theorem therefore applies at $x_0$. $\square$


**Definition.** For $n\in\mathbb N$ and $F:\mathbb R\to\mathbb C$,
define the compact rank-one convolution by
$$
(T_nF)(\theta)=\int_0^\pi\sin^{2n}t\,F(\theta+t)\,dt.
$$
For a complex parameter $s$, define the scalar differential expressions
$$
H_sF(\theta)=(s+1)\cos(2\theta)F(\theta)
 +\sin(2\theta)F'(\theta),\qquad
X_sF(\theta)=(s+1)\sin(2\theta)F(\theta)
 -\cos(2\theta)F'(\theta).
$$

**Proposition (the compact rank-one differential identities).**
If $F$ is continuously differentiable, then $T_nF$ is differentiable and
$(T_nF)'=T_nF'$. With $s=2n+1$,
$$
T_n(H_sF)=H_{-s}(T_nF),\qquad
T_n(X_sF)=X_{-s}(T_nF).
$$

**Proof.** The compact-interval differentiation lemma gives the
asserted derivative formula. The preceding root identity and
$\cos(2t)=1-2\sin^2t$ give
$$
\int_0^\pi w_n(t)X_sF(t)\,dt
 =-\int_0^\pi w_n(t)F'(t)\,dt.
$$
For fixed $\theta$, apply this identity and the preceding Cartan
identity to $F_\theta(t)=F(\theta+t)$. The addition formulas give
$$
H_sF(\theta+t)=\cos(2\theta)H_sF_\theta(t)
 -\sin(2\theta)X_sF_\theta(t),
$$
and the analogous expression for $X_s$ has coefficients
$\sin(2\theta)$ and $\cos(2\theta)$ with a plus sign.
Integrate these two equalities. Their right sides become exactly
$H_{-s}(T_nF)(\theta)$ and $X_{-s}(T_nF)(\theta)$, using the derivative
formula already proved. $\square$


**Lemma (the parameter dependence of the normalized inducing derivative).**
Let $A$ be a finite-dimensional real normed vector space, let
$\eta,\lambda:A\to\mathbb C$ be real linear, and let
$h:\mathbb R\to A$ and $F:\mathbb R\to\mathbb C$ be differentiable
at $0$, with $h(0)=0$. Write $u=h'(0)$ and $b=F'(0)$.
For every $z\in\mathbb C$,
$$
\left.\frac{d}{dt}\right|_{t=0}
 \bigl(e^{(\eta+z\lambda)(h(t))}F(t)\bigr)
 =\bigl(\eta(u)+z\lambda(u)\bigr)F(0)+b.
$$
Consequently this derivative equals its value at $z=0$ plus
$z\lambda(u)F(0)$.

**Proof.** Finite dimensionality makes both linear functionals
continuous. The chain rule gives the derivative of the exponent as
$\eta(u)+z\lambda(u)$. Since $h(0)=0$, the exponential at $0$ is one.
Apply the exponential derivative and the product rule. Subtract the
same formula at $z=0$ to obtain the last assertion. $\square$


### A common compact realization and affine parameter dependence

**Definition.** Let $G$ be a finite-dimensional real Lie group, and let
$B,K\subseteq G$ be closed Lie subgroups. Assume that $K$ is compact and
that there exist smooth maps $b:G\to B$ and $k:G\to K$ such that
$g=b(g)k(g)$ for every $g\in G$. Put $C=B\cap K$, and assume that
$c^2=1$ for every $c\in C$. Let $\mathfrak a$ be a finite-dimensional
real vector space, let $L:B\to\mathfrak a$ be a smooth homomorphism to
its additive group, and let $\rho\in\operatorname{Hom}_{\mathbb R}
(\mathfrak a,\mathbb C)$ be the prescribed half-sum of the positive roots.
For each $\nu\in\operatorname{Hom}_{\mathbb R}(\mathfrak a,\mathbb C)$,
let $I(\nu)$ denote the original space of smooth $K$-finite functions
$f:G\to\mathbb C$ satisfying
$$
f(pg)=\exp((\nu+\rho)(L(p)))f(g)
\qquad(p\in B,\ g\in G).
$$
Here $K$-finite means that the right translates of $f$ span a
finite-dimensional complex vector space. Let $\mathcal C$ be the space of
smooth $K$-finite functions $F:K\to\mathbb C$ satisfying
$F(cu)=F(u)$ for all $c\in C$ and $u\in K$.

**Proposition.** For every complex parameter $\nu$, restriction gives a
$K$-equivariant linear isomorphism
$$
E_\nu:I(\nu)\longrightarrow\mathcal C.
$$
The inverse is given by
$$
(E_\nu^{-1}F)(g)
=\exp((\nu+\rho)(L(b(g))))F(k(g)).
$$
Moreover, $L(b(u))=0$ for every $u\in K$.

**Proof.** If $c\in C$, then $2L(c)=L(c^2)=0$; hence $L(c)=0$.
Thus the original inducing character restricts trivially to $C$ for
every $\nu$. The smooth compact realization of induction therefore
identifies restriction with the asserted isomorphism on the same
parameter-independent space $\mathcal C$. The inverse formula follows
from the original equivariance relation and $g=b(g)k(g)$. If $u\in K$,
then $b(u)=u k(u)^{-1}$ belongs to $B\cap K$, and consequently
$L(b(u))=0$. This completes the proof. $\square$

**Proposition.** Write $d\pi_\nu$ for the original complexified
differentiated right-translation action on $I(\nu)$, and put
$$
D_\nu(X)=E_\nu\,d\pi_\nu(X)\,E_\nu^{-1}
\qquad(X\in\mathfrak g_{\mathbb C}).
$$
For all $\nu_0,\lambda\in\operatorname{Hom}_{\mathbb R}
(\mathfrak a,\mathbb C)$, all $z\in\mathbb C$, and all
$X\in\mathfrak g_{\mathbb C}$, one has
$$
D_{\nu_0+z\lambda}(X)
=D_{\nu_0}(X)
+z\bigl(D_{\nu_0+\lambda}(X)-D_{\nu_0}(X)\bigr).
$$

**Proof.** Fix $F\in\mathcal C$ and $u\in K$. Put
$h(g)=L(b(g))$ and $\widetilde F(g)=F(k(g))$. The preceding proposition
gives $h(u)=0$ and
$$
(E_{\nu_0+z\lambda}^{-1}F)(g)
=\exp((\nu_0+\rho+z\lambda)(h(g)))\widetilde F(g).
$$
For every real tangent vector $Y\in T_uG$, the chain rule and product
rule give
$$
d(E_{\nu_0+z\lambda}^{-1}F)_u(Y)
=d\widetilde F_u(Y)
+\bigl((\nu_0+\rho)(dh_u(Y))+z\lambda(dh_u(Y))\bigr)
  \widetilde F(u).
$$
Subtracting the formula for $z=0$ and comparing with the formula for
$z=1$ proves the required identity for the value at $u$ of the original
real infinitesimal action. Since $u$ and $F$ were arbitrary, the identity
holds as an operator identity for every real Lie algebra vector.
Complex linearity extends it to $\mathfrak g_{\mathbb C}$. This completes
the proof. $\square$

**Lemma.** Let $f:K\to\mathbb C$ be smooth and $K$-finite, let
$r:\mathbb R\to K$ be continuous, let $w:\mathbb R\to\mathbb C$ be
continuous, and let $a,b\in\mathbb R$. Then
$$
(Tf)(u)=\int_a^b w(t)f(r(t)u)\,dt
$$
is smooth and $K$-finite.

**Proof.** Let $S$ be a finite-dimensional right-translation invariant
subspace of smooth functions containing $f$, and write $\tau$ for its
right-translation action. The formula
$$
\ell(v)=\int_a^b w(t)v(r(t))\,dt\qquad(v\in S)
$$
defines a complex linear functional on $S$: every integrand is continuous
on the compact interval, and linearity follows from linearity of the
integral. For every $u\in K$, one has
$(Tf)(u)=\ell(\tau(u)f)$. The orbit map $u\mapsto\tau(u)f$ is smooth,
so this matrix coefficient is smooth. The linear map
$v\mapsto(u\mapsto\ell(\tau(u)v))$ intertwines right translations;
its image has dimension at most $\dim_{\mathbb C}S$ and contains $Tf$.
Hence $Tf$ is $K$-finite. This completes the proof. $\square$

These statements do not yet assert that the rank-one convolution maps
the original inducing space into its reflected inducing space. That
assertion additionally requires the original left equivariance and
the original differentiated intertwining identities.


**Lemma.** Let $n\in\mathbb N$, and let $F:\mathbb R\to\mathbb C$
satisfy $F(t+\pi)=F(t)$ for all $t\in\mathbb R$. Then
$$
\int_0^\pi \sin^{2n}(t)F(-t)\,dt
=\int_0^\pi \sin^{2n}(t)F(t)\,dt.
$$

**Proof.** The function $q(t)=\sin^{2n}(t)F(t)$ has period $\pi$,
and $\sin^{2n}(-t)=\sin^{2n}(t)$. Substitution of $-t$ for $t$
identifies the first integral with $\int_{-\pi}^0q(t)\,dt$.
Translation by $\pi$ and the periodicity of $q$ identify that integral
with $\int_0^\pi q(t)\,dt$. This completes the proof. $\square$

**Proposition.** Let $K$ be a finite-dimensional compact Lie group,
let $C\subseteq K$ be a closed subgroup, and let $\mathcal C$ be the
space of smooth left $C$-invariant, right $K$-finite scalar functions
on $K$. Let $r:\mathbb R\to K$ be continuous, and suppose that
$r(s+t)=r(s)r(t)$ for all $s,t\in\mathbb R$ and $r(\pi)\in C$.
Assume that, for every $c\in C$, either
$$
r(t)c=cr(t)\quad\text{for every }t\in\mathbb R,
$$
or
$$
r(t)c=cr(-t)\quad\text{for every }t\in\mathbb R.
$$
For every $n\in\mathbb N$, the formula
$$
(T_nF)(u)=\int_0^\pi \sin^{2n}(t)F(r(t)u)\,dt
$$
defines a $K$-equivariant linear endomorphism of the same space
$\mathcal C$. If $v(u)=1$ for all $u\in K$, then
$$
T_nv=c_nv,\qquad
c_n=\int_0^\pi\sin^{2n}(t)\,dt>0.
$$

**Proof.** Fix $F\in\mathcal C$ and $u\in K$. Since
$r(t+\pi)=r(\pi)r(t)$ and $r(\pi)\in C$, the scalar function
$t\mapsto F(r(t)u)$ has period $\pi$. For $c\in C$, the first
conjugation identity gives $(T_nF)(cu)=(T_nF)(u)$ directly from left
$C$ invariance. Under the second conjugation identity the same
conclusion follows from the preceding lemma. Thus $T_nF$ is left
$C$-invariant. The finite-dimensional orbit argument proves that
$T_nF$ is smooth and $K$-finite. Linearity follows from linearity of
the integral, and right translation commutes with the displayed
integral, so $T_n$ is $K$-equivariant. The asserted value on $v$ follows
by substitution. The kernel is nonnegative and continuous on $[0,\pi]$
and has value one at $\pi/2$; hence $c_n>0$. This completes the proof.
$\square$

The proposition concerns compact equivariance. The required
intertwining identity for the original complexified Lie algebra
requires a further argument.


**Proposition.** Let $G$ be a real Lie group whose Lie algebra is reductive,
let $\theta$ be a Cartan involution, and let $K=G^\theta$. Let
$\mathfrak a\subseteq\mathfrak g$ be a split Cartan subalgebra negated
by $d\theta$. Suppose that $A\subseteq G$ is a Lie subgroup with Lie
algebra $\mathfrak a$. Fix a root $\alpha$ and a nonzero normalized
homomorphism $\phi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g$ for
$\alpha$, intertwining negative transpose with $d\theta$. Write
$Z=\phi(E-F)$, and let $r:\mathbb R\to K$ be its normalized
one-parameter subgroup. If $m\in K$ centralizes $A$, then either
$r(t)m=mr(t)$ for all $t\in\mathbb R$, or
$r(t)m=mr(-t)$ for all $t\in\mathbb R$.

**Proof.** Differentiation of conjugation by $m$ on $A$ shows that
$\operatorname{Ad}(m)$ fixes $\mathfrak a$ pointwise. Since
$\theta(m)=m$, the maps $\operatorname{Ad}(m)$ and $d\theta$ commute.
Consequently $\operatorname{Ad}(m)\circ\phi$ is another normalized
nonzero homomorphism for the same root $\alpha$. The uniqueness theorem
for normalized root generators gives
$\operatorname{Ad}(m)Z=Z$ or $\operatorname{Ad}(m)Z=-Z$.
The identity $r(t)=\exp(tZ)$ and naturality of the exponential give,
respectively, $mr(t)m^{-1}=r(t)$ or $mr(t)m^{-1}=r(-t)$.
In the second case replace $t$ by $-t$ and multiply by $m$ on the right.
The two asserted alternatives follow. This completes the proof. $\square$

**Corollary.** In the original geometric split linear setting, the compact
integral operator of the preceding proposition exists on the original
compact inducing space for every original normalized root rotation and
every exponent $2n$ with $n\in\mathbb N$. Its value on the constant
spherical function is the strictly positive kernel mass. The rotation
endpoint and signed conjugation hypotheses follow from the original
geometric data.

**Proof.** Retain the original algebraic coroot and its integrated
rank-one homomorphism. The original coroot endpoint theorem identifies
the rotation at $\pi$ with the coroot at $-1$, which belongs to the
original split torus and to $K$. Thus the endpoint belongs to the
original compact Cartan intersection. Every element of that
intersection centralizes the original split torus, since the split
torus is commutative. The preceding proposition gives its signed
conjugation action on the same original rotation. The compact integral
proposition now applies, including its nonzero spherical-line formula.
This completes the proof. $\square$


### The original infinitesimal intertwining criterion

**Notation.** Retain the original real Lie group $G$, its Borel subgroup
$B$, its compact subgroup $K$, and $G=BK$. Write $I(\nu)$ and $I(\eta)$
for the original smooth $K$-finite scalar principal series. Their original
compact actions and complexified Lie algebra actions are denoted by
$\pi_\nu$, $\pi_\eta$, $d\pi_\nu$, and $d\pi_\eta$. For an original
inducing function $f$, put $\operatorname{ev}_1(f)=f(1)$.

**Lemma.** Let $T:I(\nu)\to I(\eta)$ be a complex linear
$K$-intertwiner. Suppose that, for every $X\in\mathfrak g$ and every
$f\in I(\nu)$,
$$
\operatorname{ev}_1(Td\pi_\nu(X)f)
=\operatorname{ev}_1(d\pi_\eta(X)Tf).
$$
Then $Td\pi_\nu(X)=d\pi_\eta(X)T$ for every
$X\in\mathfrak g_{\mathbb C}$.

**Proof.** Fix $X\in\mathfrak g$, $f\in I(\nu)$, and $u\in K$.
Differentiated compact covariance and compact equivariance of $T$ give
$$
\begin{aligned}
(Td\pi_\nu(X)f)(u)
&=\operatorname{ev}_1\bigl(Td\pi_\nu(\operatorname{Ad}(u)X)
                         \pi_\nu(u)f\bigr)\\
&=\operatorname{ev}_1\bigl(d\pi_\eta(\operatorname{Ad}(u)X)
                         T\pi_\nu(u)f\bigr)\\
&=(d\pi_\eta(X)Tf)(u).
\end{aligned}
$$
The two functions belong to the same target inducing space. Their values
on $K$ agree, and their original left $B$ equivariance and $G=BK$ make
their values agree on $G$. This proves intertwining on $\mathfrak g$.
Complex linearity proves the assertion on $\mathfrak g_{\mathbb C}$.
This completes the proof. $\square$

**Lemma.** Every complex linear $K$-intertwiner
$T:I(\nu)\to I(\eta)$ intertwines the restrictions of the original
differentiated actions to $\mathfrak k$.

**Proof.** Let $f\in I(\nu)$ and $Y\in\mathfrak k$. Choose a
finite-dimensional smooth $K$-invariant subspace $S\subseteq I(\nu)$
containing $f$, and let $j:S\to I(\nu)$ be its actual inclusion. The
maps $j$ and $Tj$ are $K$-intertwiners from the same finite-dimensional
smooth representation. The differentiated-induction identity for
finite-dimensional intertwiners gives
$$
j(d\pi_S(Y)f)=d\pi_\nu(Y)f,
\qquad
Tj(d\pi_S(Y)f)=d\pi_\eta(Y)Tf.
$$
Applying $T$ to the first equality and using the second proves the
assertion. This completes the proof. $\square$

**Proposition.** Suppose that the sum of the original Borel and compact
inclusion differentials maps $\mathfrak b\oplus\mathfrak k$
surjectively onto $\mathfrak g$. Let $T:I(\nu)\to I(\eta)$ be a
complex linear $K$-intertwiner. It is enough for full complex Lie algebra
intertwining to prove
$$
\operatorname{ev}_1(Td\pi_\nu(Y)f)
=\operatorname{ev}_1(d\pi_\eta(Y)Tf)
\qquad(Y\in\mathfrak b,\ f\in I(\nu)),
$$
where $Y$ acts through the original Borel inclusion differential.

**Proof.** The preceding lemma gives the equality for every original
compact tangent vector. Every real Lie algebra vector is the sum of
an original Borel tangent image and an original compact tangent image.
Linearity therefore gives the equality for every real Lie algebra
vector. The identity-evaluation lemma now proves the required full
intertwining. This completes the proof. $\square$

**Proposition.** Let $L:B\to\mathfrak a$ be the original additive
Cartan logarithm, let $\rho$ be the original half-sum of positive roots,
and let $f\in I(\nu)$. For every $Y\in\mathfrak b$ and every $g\in G$,
$$
d\bigl(h\mapsto f(hg)\bigr)_1(d\iota_B(Y))
=(\nu+\rho)(dL_1(Y))f(g),
$$
where $\iota_B:B\to G$ is the original inclusion.

**Proof.** The original inducing covariance is the identity
$$
f(\iota_B(b)g)=\exp((\nu+\rho)(L(b)))f(g)
\qquad(b\in B).
$$
Since $L(1)=0$, the differential at $1$ of the right-hand side, applied
to $Y$, is $(\nu+\rho)(dL_1(Y))f(g)$ by the exponential chain rule.
The chain rule for the original inclusion identifies the differential
of the left-hand side with the asserted ambient differential.
This completes the proof. $\square$

**Lemma.** For every smooth function $f:G\to\mathbb C$, every
$X\in\mathfrak g$, and every $g\in G$, one has
$$
(dR(X)f)(g)
=d\bigl(h\mapsto f(hg)\bigr)_1(\operatorname{Ad}(g)X),
$$
where $dR(X)$ is differentiation of original right translation.
If $r:\mathbb R\to G$ is the original normalized root rotation with
generator $Z$, and $F(t)=f(r(t))$, then
$$
d\bigl(h\mapsto f(hr(t))\bigr)_1(Z)=F'(t)
\qquad(t\in\mathbb R).
$$

**Proof.** The group identity
$g\exp(sX)=\exp(s\operatorname{Ad}(g)X)g$ gives the first formula
by differentiation at $s=0$. For the second formula, use
$r(s)r(t)=r(s+t)$ and the prescribed original tangent generator of
$r$ at zero. The two chain rules identify the differential of
$s\mapsto f(r(s)r(t))$ at zero both with the left-hand side and
with $F'(t)$. This completes the proof. $\square$


### The original rank-one inducing differentials

**Notation.** Put
$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad Z=E-F.
$$
Let $G$ be a Hausdorff real Lie group whose underlying smooth manifold
has no boundary, and put $\mathfrak g=\operatorname{Lie}(G)$.
Let $\phi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g$ be the original
normalized root homomorphism. Let $r:\mathbb R\to G$ be its original
projected compact rotation, satisfying $r(0)=1$, $r(s+t)=r(s)r(t)$
for all $s,t\in\mathbb R$, and $r'(0)=\phi(Z)$.
Let $\Phi:\operatorname{SL}_2(\mathbb R)\to G$ be the original
smooth integrated homomorphism, with $d\Phi_1=\phi$ under the usual
matrix identification of the special-linear tangent Lie algebra.
The rotation convention is
$$
k(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.
$$

**Lemma.** For every $t\in\mathbb R$,
$$
\operatorname{Ad}(r(t))\phi(H)
=\cos(2t)\phi(H)-2\sin(2t)\phi(E)+\sin(2t)\phi(Z),
$$
and
$$
\operatorname{Ad}(r(t))\phi(E)
=\tfrac12\sin(2t)\phi(H)+\cos(2t)\phi(E)+\sin^2(t)\phi(Z).
$$

**Proof.** The smooth one-parameter subgroups $r$ and $\Phi\circ k$
have the same tangent generator $\phi(Z)$. Uniqueness of smooth
one-parameter subgroups therefore gives $r(t)=\Phi(k(t))$ for every
$t\in\mathbb R$. Differentiating the original special-linear matrix inclusion
after conjugation identifies its actual tangent adjoint action with
$X\mapsto k(t)Xk(t)^{-1}$. Multiplication of the displayed matrices gives
the two asserted formulas for $H$ and $E$ in
$\mathfrak{sl}_2(\mathbb R)$. Naturality of the actual original
homomorphism differential transfers those identities through $d\Phi=\phi$.
The original normalized rotation identity $r(t)=\Phi(k(t))$ gives the
formulas in $G$. This completes the proof. $\square$

**Lemma.** Suppose that $Y_H,Y_E\in\mathfrak b$ satisfy
$d\iota_B(Y_H)=\phi(H)$ and $d\iota_B(Y_E)=\phi(E)$. Then the original
additive Cartan logarithm satisfies $dL_1(Y_E)=0$.

**Proof.** The original Borel inclusion differential is injective and
preserves brackets. Since $[H,E]=2E$, it follows that
$[Y_H,Y_E]=2Y_E$. The differential of the original additive character
$L$ annihilates brackets. Therefore
$$
2dL_1(Y_E)=dL_1([Y_H,Y_E])=0.
$$
The target is a real vector space, so $dL_1(Y_E)=0$.
This completes the proof. $\square$

**Proposition.** Let $n\in\mathbb N$, and suppose that the original
normalized inducing exponent satisfies
$$(\nu+\rho)(dL_1(Y_H))=2n+2.$$
For every $f\in I(\nu)$, one has
$$
\begin{aligned}
&\int_0^\pi \sin^{2n}(t)
             (d\pi_\nu(\phi(H))f)(r(t))\,dt\\
&\qquad=-2n\int_0^\pi\sin^{2n}(t)f(r(t))\,dt,
\end{aligned}
$$
and
$$
\int_0^\pi\sin^{2n}(t)(d\pi_\nu(\phi(E))f)(r(t))\,dt=0.
$$

**Proof.** Put $U(t)=f(r(t))$. The function $U$ is smooth, and its
derivative is the original left differential in the compact generator
$\phi(Z)$. The preceding two lemmas and the original normalized left
inducing differential give
$$
(d\pi_\nu(\phi(H))f)(r(t))
=(2n+2)\cos(2t)U(t)+\sin(2t)U'(t)
$$
and
$$
(d\pi_\nu(\phi(E))f)(r(t))
=(n+1)\sin(2t)U(t)+\sin^2(t)U'(t).
$$
Substitution into the exact Cartan and upper-root kernel integral
identities proves the two conclusions. Their primitive functions are
$2\sin^{2n+1}(t)\cos(t)U(t)$ and
$\sin^{2n+2}(t)U(t)$, respectively; both vanish at both endpoints.
This completes the proof. $\square$


### Simple roots and the original half-sum

**Definition.** Let $\mathfrak a$ be the original split Cartan subalgebra,
let $R\subseteq\mathfrak a^*$ be its nonzero roots, and let
$H_0\in\mathfrak a$ satisfy $\beta(H_0)\ne0$ for every $\beta\in R$.
Put $R^+=\{\beta\in R:\beta(H_0)>0\}$. A root $\alpha\in R^+$ is
simple if there do not exist $\beta,\gamma\in R^+$ such that
$\alpha=\beta+\gamma$. Denote the set of these simple roots by $\Delta$,
and put $\rho=\tfrac12\sum_{\beta\in R^+}\beta$.

**Lemma.** In a finite reduced crystallographic real root system, a
regular real functional determines a base whose support is precisely
the indecomposable positive roots. Positivity relative to that base
equals positivity of the original functional.

**Proof.** The additive indecomposable positive roots are linearly
independent, and every positive root is a sum of those roots with
nonnegative integral coefficients. The standard root-base constructor
therefore gives a base with exactly that support. In the integral
expansion of any root relative to the base, all nonzero coefficients
have the same sign. Each support root has strictly positive value
under the prescribed functional. Consequently the value of the root
has the sign of the sum of its integral coefficients, which is its
height relative to the base. This proves the asserted equality of
the two positivity conditions. This completes the proof. $\square$

**Lemma.** Let $\alpha\in\Delta$. Its reflection permutes
$R^+\setminus\{\alpha\}$, and
$$
s_\alpha\rho=\rho-\alpha,\qquad
\rho(\alpha^\vee)=1.
$$
If $\beta\in R^+\setminus\{\alpha\}$ and $\beta+\alpha$ or
$\beta-\alpha$ is a root, then that root belongs to
$R^+\setminus\{\alpha\}$.

**Proof.** The standard simple-root reflection theorem makes
$s_\alpha\beta$ positive for every positive $\beta\ne\alpha$.
Since $s_\alpha$ is an involution and sends $\alpha$ to $-\alpha$,
its restriction to $R^+\setminus\{\alpha\}$ is a permutation.
Summing its action on $R^+$ gives
$$
s_\alpha\Bigl(\sum_{\beta\in R^+}\beta\Bigr)
=\sum_{\beta\in R^+}\beta-2\alpha.
$$
Division by two gives the first identity. Comparing that identity with
$s_\alpha\rho=\rho-\rho(\alpha^\vee)\alpha$ and using
$\alpha\ne0$ gives the second identity. The height of
$\beta+\alpha$ is the height of $\beta$ plus one, so it is positive
and cannot equal $\alpha$. The height of a root $\beta-\alpha$ is the
height of $\beta$ minus one. It is nonnegative and cannot be zero,
since a root has nonzero height. If $\beta-\alpha=\alpha$, then
$\beta=2\alpha$, contradicting reducedness. This completes the proof.
$\square$

**Proposition.** Let the original real Lie algebra be reductive, and let
$\phi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g$ be the
original normalized root homomorphisms. Put
$H_\alpha=\phi_\alpha(H)\in\mathfrak a$. For every original simple
root $\alpha\in\Delta$,
$$
\rho(H_\alpha)=1,
\qquad
\rho\bigl(X-\alpha(X)H_\alpha\bigr)=\rho(X)-\alpha(X)
\quad(X\in\mathfrak a).
$$
The preceding root-shift conclusions hold for the original roots and
the original positive direction $H_0$.

**Proof.** Use the existing comparison with the intersection of the
original Cartan and the actual derived ideal. It identifies the span
of the original roots with the dual of the derived Cartan, identifies
the original roots bijectively with its roots, and identifies each
original normalized $H_\alpha$ with the canonical coroot of the
restricted root. The reduced crystallographic root system on the
original root span therefore has the same original positive roots,
the same indecomposable positive roots, and those same original coroot
evaluations. The two preceding lemmas give the first equality and all
root-shift conclusions. The second equality follows by linearity from
the first. All formulas are on the original Cartan; the original roots
vanish on its central subspace. This completes the proof. $\square$

**Proposition.** Fix $\alpha\in\Delta$, and put
$$
\mathfrak n_\alpha
=\sum_{\beta\in R^+\setminus\{\alpha\}}\mathfrak g_\beta.
$$
The original compact root generator
$Z_\alpha=\phi_\alpha(E)-\phi_\alpha(F)$ satisfies
$[Z_\alpha,\mathfrak n_\alpha]\subseteq\mathfrak n_\alpha$.

**Proof.** Fix $\beta\in R^+\setminus\{\alpha\}$ and
$X\in\mathfrak g_\beta$. The upper-root bracket belongs to
$\mathfrak g_{\beta+\alpha}$. If that bracket is nonzero, then
$\beta+\alpha$ is an original root, and the preceding proposition
makes it positive and different from $\alpha$. Hence the bracket
belongs to $\mathfrak n_\alpha$. The same argument applies to the
lower-root bracket in $\mathfrak g_{\beta-\alpha}$; the shifted
functional is nonzero since $\beta\ne\alpha$. Thus both brackets
belong to $\mathfrak n_\alpha$, including when a bracket is zero.
Their difference and linearity on the sum prove the assertion.
This completes the proof. $\square$

**Proposition.** For every $X\in\mathfrak a$ with $\alpha(X)=0$ and
every $t\in\mathbb R$, the actual original normalized root rotation
satisfies $\operatorname{Ad}(r_\alpha(t))X=X$.

**Proof.** The original upper-root equation gives
$[X,\phi_\alpha(E)]=0$. Applying the original Cartan involution,
which negates $X$ and carries $\phi_\alpha(E)$ to
$-\phi_\alpha(F)$, gives $[X,\phi_\alpha(F)]=0$. Consequently
$[X,Z_\alpha]=0$. The actual original normalized rotation equals
$\exp(tZ_\alpha)$. Exponential naturality in the original faithful
linear realization shows that its adjoint action fixes every vector
commuting with $Z_\alpha$, and therefore fixes $X$. This completes
the proof. $\square$


**Lemma.** Let $V$ be a finite-dimensional real normed vector space,
let $A\in\operatorname{End}_{\mathbb R}(V)$, and let $S\subseteq V$
be a linear subspace with $A(S)\subseteq S$. Then
$\exp(tA)S\subseteq S$ for every $t\in\mathbb R$.

**Proof.** Every power of $tA$ preserves $S$, and so does each term of
its convergent exponential series. The subspace $S$ is closed because
$V$ is finite-dimensional. Applying the continuous evaluation map at
any $X\in S$ to that series shows that $\exp(tA)X\in S$.
This completes the proof. $\square$

**Proposition.** For the original faithfully linear real Lie group,
every $Z,X\in\mathfrak g$ and $t\in\mathbb R$ satisfy
$$
\operatorname{Ad}(\exp(tZ))X=\exp(t\operatorname{ad}Z)X.
$$
Consequently, if a linear subspace $S\subseteq\mathfrak g$ satisfies
$[Z,S]\subseteq S$, then $\operatorname{Ad}(\exp(tZ))S\subseteq S$
for every $t\in\mathbb R$.

**Proof.** Put $u(t)=\operatorname{Ad}(\exp(tZ))X$. The original
adjoint first-variation theorem gives the derivative at zero. The
original exponential addition identity and adjoint multiplication
transport that derivative to every $t$, giving
$u'(t)=(\operatorname{ad}Z)u(t)$. Therefore
$$
\frac{d}{dt}\bigl(\exp(-t\operatorname{ad}Z)u(t)\bigr)=0.
$$
The expression is constant, and its value at zero is $X$.
Multiplication by $\exp(t\operatorname{ad}Z)$ proves the first
identity. The preceding lemma proves the preservation assertion.
This completes the proof. $\square$

**Corollary.** The original normalized rotation associated to an
original simple root $\alpha$ satisfies
$$
\operatorname{Ad}(r_\alpha(t))\mathfrak n_\alpha
\subseteq\mathfrak n_\alpha
\qquad(t\in\mathbb R).
$$

**Proof.** The original simple-root generator preserves
$\mathfrak n_\alpha$ by the preceding root-space proposition, and
$r_\alpha(t)=\exp(tZ_\alpha)$ is the actual original normalized
one-parameter subgroup. Apply the adjoint-exponential proposition.
This completes the proof. $\square$


**Proposition.** Assume the original Borel inclusion differential has
image $\mathfrak a+\sum_{\beta\in R^+}\mathfrak g_\beta$. Fix an
original simple root $\alpha$, and retain its actual original normalized
rotation $r_\alpha$. For every original inducing parameter $\nu$, every
$f\in I(\nu)$, every $X\in\mathfrak n_\alpha$, and every
$n\in\mathbb N$,
$$
\int_0^\pi\sin^{2n}(t)
  (d\pi_\nu(X)f)(r_\alpha(t))\,dt=0.
$$

**Proof.** Let $D=dL_1:\mathfrak b\to\mathfrak a$ be the actual
original logarithm differential. It annihilates brackets. Choose
$Y_0\in\mathfrak b$ whose original tangent image is $H_0$.
If $Y\in\mathfrak b$ has tangent image in $\mathfrak g_\beta$ for
$\beta\in R^+$, its generalized root equation and injectivity of the
original inclusion differential give, for some $k\in\mathbb N$,
$$
(\operatorname{ad}Y_0-\beta(H_0))^kY=0.
$$
Since $D$ annihilates brackets, application of $D$ gives
$(-\beta(H_0))^kD(Y)=0$. The scalar $\beta(H_0)$ is nonzero, so
$D(Y)=0$. The original normalized left inducing differential therefore
vanishes on every original positive-root space, and hence on
$\mathfrak n_\alpha$, at every original group point.

By the preceding corollary,
$\operatorname{Ad}(r_\alpha(t))X\in\mathfrak n_\alpha$ for every
$t\in\mathbb R$. The original right derivative is the original left
differential in that adjoint direction, so
$(d\pi_\nu(X)f)(r_\alpha(t))=0$ for every $t$. The displayed integral
is therefore zero. This completes the proof. $\square$


### The original source-to-reflected integral

**Proposition.** For any original inducing parameters $\nu,\eta$ and
any $n\in\mathbb N$, the original common compact restriction maps and
the compact root kernel give a $K$-intertwiner
$T_{n,\eta,\nu}:I(\nu)\to I(\eta)$ satisfying
$$
(T_{n,\eta,\nu}f)(u)
=\int_0^\pi\sin^{2n}(t)f(r_\alpha(t)u)\,dt
\qquad(u\in K).
$$
If $v_\nu$ and $v_\eta$ are the original compact-fixed inducing
functions normalized at the identity, then
$T_{n,\eta,\nu}v_\nu=c_nv_\eta$, where
$c_n=\int_0^\pi\sin^{2n}(t)\,dt\ne0$.

**Proof.** Compose restriction at $\nu$, the actual compact kernel
operator, and inverse restriction at $\eta$. The literal restriction
formulas give the displayed integral. The normalized original fixed
functions both restrict to the constant function one. The compact
kernel maps that function to $c_n$ times itself. Restriction is
injective, so the asserted identity holds on the original inducing
spaces. The kernel mass is strictly positive. This completes the proof.
$\square$

**Proposition.** Let $c:\mathfrak a\to A$ be the original Cartan
coordinate isomorphism. For a simple root $\alpha$, put
$h_\alpha=c(H_\alpha)$ and
$\alpha_A=\alpha\circ c^{-1}$. The original coordinate half-sum
$\rho_A$ satisfies
$$
\alpha_A(h_\alpha)=2,\qquad \rho_A(h_\alpha)=1.
$$
Let $s_\alpha$ be the ordinary reflection
$X\mapsto X-\alpha_A(X)h_\alpha$ on $A$. For every original parameter
$\nu$, its reflected parameter is
$$
\nu\circ s_\alpha=\nu-\nu(h_\alpha)\alpha_A.
$$
In this formula a real root functional is viewed as complex valued
through the canonical inclusion $\mathbb R\subseteq\mathbb C$.
If $\lambda=\alpha_A/2$ and $\nu_0(h_\alpha)=0$, then
$$
(\nu_0+z\lambda)\circ s_\alpha=\nu_0-z\lambda
\qquad(z\in\mathbb C).
$$
At $z=2n+1$, the original normalized inducing exponents on
$h_\alpha$ are $2n+2$ and $-2n$, respectively.

**Proof.** The original normalized diagonal is the canonical coroot of
the restricted root in the actual derived Cartan. The original root
comparison therefore gives $\alpha(H_\alpha)=2$. The original
half-sum theorem gives $\rho(H_\alpha)=1$. Evaluation through $c$
and the exact finite image of the original positive roots give the
two coordinate identities. The dual reflection formula follows by
linearity from the displayed reflection on $A$. Since
$\lambda(h_\alpha)=1$ and $\nu_0(h_\alpha)=0$, substitution gives
the line-parameter identity and both normalized integral exponents.
This completes the proof. $\square$

**Theorem.** Let $\alpha$ be an original simple positive root, and let
$\nu(h_\alpha)=2n+1$ with $n\in\mathbb N$. Put
$\eta=\nu\circ s_\alpha$. The original integral
$T_{n,\eta,\nu}$ intertwines the full original complexified Lie
algebra actions and is nonzero on the original spherical line.

**Proof.** Fix $f\in I(\nu)$. The difference between evaluation at
the identity of $T_{n,\eta,\nu}d\pi_\nu(X)f$ and of
$d\pi_\eta(X)T_{n,\eta,\nu}f$ is a real linear functional of
$X\in\mathfrak g$. If $X\in\mathfrak a$ and $\alpha(X)=0$,
the original rotation fixes $X$. The original normalized left
inducing differential therefore makes the two evaluations equal,
because $\nu$ and $\eta$ agree on that root kernel. On
$H_\alpha$, equality follows from the original Cartan kernel
identity and the normalized exponents $2n+2$ and $-2n$.
Every $X\in\mathfrak a$ is the sum of a vector in the root kernel
and $\alpha(X)H_\alpha/2$, so equality holds on the whole original
Cartan.

On the selected upper root vector, the original upper-root integral
is zero, and the original target inducing differential is zero.
On every other original positive-root space, the original integral
vanishes by the preceding positive-root proposition, and the original
target identity differential also vanishes. The selected original
root space is one-dimensional and contains its actual nonzero upper
root vector. Thus the difference functional vanishes on every
positive-root space and hence on the whole original Borel
differential image. The original Borel identity-evaluation criterion
gives full complex Lie algebra intertwining. The nonzero spherical
factor follows from the preceding compact integral proposition.
This completes the proof. $\square$


### Reflection for every complex parameter

**Proposition.** Fix the original geometric split linear group, split
maximal torus, geometric Borel subgroup and Cartan involution as above.
The compact subgroup, positive Cartan coordinates, normalized root
homomorphisms, root rotations and normalized principal series may be
chosen simultaneously so that the following assertions hold for that
same choice. Every root rotation at angle $\pi$ belongs to the compact
Borel intersection. Every element of that intersection conjugates each
root rotation either to itself or to its inverse. Moreover, the sum of
the differentials of the Borel and compact subgroup inclusions is an
isomorphism of real vector spaces.

**Proof.** Retain the algebraic coroot associated with each original
normalized root homomorphism in the original split-root construction.
Its value at $-1$ is the endpoint of the corresponding compact root
rotation. This value lies in the original torus and compact subgroup,
and hence in the compact Borel intersection. Every element of that
intersection belongs to the same split torus and therefore centralizes
that torus. Its adjoint action fixes the original Cartan pointwise and
commutes with the Cartan involution. The normalized generator of a
given compact root rotation is consequently carried to itself or its
negative. Uniqueness of the corresponding one-parameter subgroup gives
the asserted conjugation identity. Finally, the differential image of
the original Borel is the sum of the original Cartan and positive root
spaces. The Cartan involution identifies its complementary subspace
with the differential image of the compact subgroup. Both inclusion
differentials are injective. Their sum is therefore an isomorphism.
This completes the proof. $\square$

**Theorem.** Let $\alpha$ be a simple root for the original positive
system. Write $h_\alpha$ for its original coroot in the full inducing
Cartan coordinate space $A$, and write $\alpha_A$ for its real root
functional on $A$. For every real-linear map $\nu:A\to\mathbb C$,
the original distinguished spherical constituent at parameter $\nu$
is unitarizable if and only if the original distinguished spherical
constituent at parameter $\nu\circ s_\alpha$ is unitarizable, where
$$
s_\alpha(X)=X-\alpha_A(X)h_\alpha\qquad(X\in A).
$$
This assertion includes singular complex parameters and the full
central subspace of $A$.

**Proof.** Put $\lambda=\alpha_A/2$, regarding the real root as
complex valued, and put $z=\nu(h_\alpha)$ and
$\nu_0=\nu-z\lambda$. Then $\lambda(h_\alpha)=1$,
$\nu_0(h_\alpha)=0$, and $\nu=\nu_0+z\lambda$.
The original dual reflection sends $\nu_0+w\lambda$ to
$\nu_0-w\lambda$ for every $w\in\mathbb C$.

Restrict all these original inducing spaces to their common compact
realization. Their compact action, normalized fixed vector and
normalized compact-invariant functional are independent of $w$.
Every transported Lie generator is affine in $w$. Hence the scalar
coefficient obtained by applying any fixed element of the free
associative algebra on the compact and complexified Lie generators
to the fixed vector, followed by the invariant functional, is a
polynomial in $w$.

For every $n\in\mathbb N$, the original integral at
$w=2n+1$ intertwines the full compact and complexified Lie actions
and multiplies the normalized fixed vector by
$c_n=\int_0^\pi\sin^{2n}(t)\,dt\ne0$.
Uniqueness of the normalized compact-invariant functional identifies
the coefficients at $2n+1$ and $-(2n+1)$. Thus the difference of
the two coefficient polynomials vanishes at infinitely many distinct
complex numbers and is zero. The coefficients at $w$ and $-w$
are equal for every complex $w$.

Pulling the fixed vector and invariant functional back through the
original restriction equivalences gives equality of the coefficients
on the original inducing spaces. The preceding theorem on original
distinguished spherical subquotients therefore identifies their
unitarizability predicates. Apply this conclusion at the specified
value $w=z$. Every reflection fixes the central directions, so no
central parameter has been omitted. This completes the proof.
$\square$


### A correction by the specified simple reflections

**Lemma.** Let $\Phi$ be a finite reduced crystallographic root system
with a chosen set $\Phi^+$ of positive roots and corresponding set
$\Delta$ of simple roots. Let $V$ be a real vector space on which the
roots are real linear functionals and the coroot reflections act by
$s_\alpha(X)=X-\alpha(X)H_\alpha$. Suppose that the usual root
reflection identities hold on $V$. For every $H\in V$ satisfying
$\beta(H)\ne0$ for all $\beta\in\Phi$, there is a finite product
$w$ of the reflections $s_\alpha$, $\alpha\in\Delta$, such that
$\beta(wH)>0$ for all $\beta\in\Phi^+$.

**Proof.** Put
$N(H)=|\{\beta\in\Phi^+:\beta(H)<0\}|$.
If every simple root is positive on $H$, the nonnegative integral
expansion of a positive root in the simple roots shows that every
positive root is positive on $H$. The empty product has the required
property. Otherwise there exists $\alpha\in\Delta$ with
$\alpha(H)<0$, since $H$ is regular. The reflection $s_\alpha$
permutes $\Phi^+\setminus\{\alpha\}$, whereas
$\alpha(s_\alpha H)=-\alpha(H)>0$. Consequently
$$
N(s_\alpha H)=N(H)-1.
$$
The reflected vector remains regular because reflection permutes all
roots. Induction on the nonnegative integer $N(H)$ gives a product
of the specified simple reflections taking $s_\alpha H$ into the
positive chamber. Composing with $s_\alpha$ gives the required
product for $H$. This completes the proof. $\square$

**Proposition.** In the original geometric split linear setting, the
product in the preceding lemma is the Cartan restriction of a product
of the corresponding original compact root rotations at angle
$\pi/2$. This product belongs to the identity component of the
original compact subgroup and normalizes the original Cartan.

**Proof.** For each original simple root, the original faithful
adjoint formula identifies the Cartan action of its rotation at
$\pi/2$ with its coroot reflection. Each such rotation is joined
to the identity by its original rotation curve and normalizes the
original Cartan by the displayed reflection formula. Products retain
both properties. The adjoint action of a product is the composition
of the adjoint actions of its factors. Induction on the finite list
therefore identifies the Cartan restriction with exactly the product
of reflections furnished by the preceding lemma. This completes the
proof. $\square$


### The originally prescribed Cartan identification

**Lemma.** Let $V$ and $A$ be real vector spaces, let $c:V\to A$
be a linear isomorphism, and let $s_i(X)=X-\alpha_i(X)H_i$ be
specified coroot reflections on $V$. Let $\mathcal U$ be a predicate
on the real-linear maps $A\to\mathbb C$. Suppose that
$$
\mathcal U(\nu)\Longleftrightarrow
\mathcal U\bigl(\nu-\nu(cH_i)(\alpha_i\circ c^{-1})\bigr)
$$
for every $i$ and every $\nu$, with real roots viewed as complex
valued. If $w$ is a finite product of the $s_i$, then
$$
\mathcal U(\nu)\Longleftrightarrow
\mathcal U(\nu\circ cwc^{-1})\Longleftrightarrow
\mathcal U(\nu\circ cw^{-1}c^{-1})
\qquad(\nu:A\to\mathbb C).
$$

**Proof.** The assumed reflection formula is exactly invariance under
pullback by $cs_ic^{-1}$. Compose these equivalences, applying each
successive equivalence to the parameter already obtained. Induction
on the finite list of factors gives invariance under pullback by
$cwc^{-1}$. Apply this result to
$\nu\circ cw^{-1}c^{-1}$ and cancel the mutually inverse
linear maps. This gives inverse invariance as well. This completes
the proof. $\square$

**Theorem.** Let $G_1$ and $G_2$ be the original split linear groups
with finitely many connected components, equipped with the original
geometric split maximal tori, geometric Borel subgroups and Cartan
involutions satisfying the hypotheses above. Choose the original
normalized spherical principal-series families simultaneously with
their original Cartan coordinates $c_j:\mathfrak a_j\to A_j$.
Let $e_0:\mathfrak g_1\to\mathfrak g_2$ be any prescribed Lie
algebra isomorphism carrying $\mathfrak a_1$ onto
$\mathfrak a_2$, and let $f_0$ denote its Cartan restriction.
Put $F_0=c_1f_0^{-1}c_2^{-1}:A_2\to A_1$.
For the original spherical complementary-series sets
$\mathcal C_1$ and $\mathcal C_2$, one has
$$
\mathcal C_1
=\{\nu:A_1\to\mathbb C:\nu\circ F_0\in\mathcal C_2\}.
$$
The same equality holds for the original scalar compact types
trivial on the ambient identity components, with their associated
original distinguished principal-series constituents. No compatibility
between the prescribed Cartan isomorphism and the chosen positive
systems is required.

**Proof.** Let $H_j\in\mathfrak a_j$ be the chosen original
regular positive directions. Root-space transport shows that
$f_0H_1$ is regular. The preceding finite-descent proposition gives
a product $u$ of the specified original target simple quarter
rotations such that its Cartan action $w$ carries $f_0H_1$ into
the target positive chamber. Thus $e_+=\operatorname{Ad}(u)e_0$
is positive-compatible on the original Cartans. Apply the original
positive-compatible common-cover comparison to $e_+$, using the
same original inducing families. The resulting coordinate map is
$$
F_+=c_1f_0^{-1}w^{-1}c_2^{-1}
   =F_0\circ(c_2w^{-1}c_2^{-1}).
$$
For every original source parameter $\nu$, the target parameters
$\nu\circ F_+$ and $\nu\circ F_0$ therefore differ by
pullback under the inverse of that specified target reflection
product. The original simple-reflection theorem and the preceding
lemma identify their distinguished unitarizability predicates.
Substitution in the positive-compatible equality gives precisely
the asserted equality under $F_0$.

Each original scalar-type complementary-series set agrees with the
spherical set for the same original inducing maps, by the original
identity-component restriction theorem. Applying this equality on
both groups gives the scalar-type assertion. All coordinate maps
act on the original full Cartans, so the central parameters remain
unchanged throughout. This completes the proof. $\square$

To evaluate $F_0$ at the coordinates of a target Cartan basis,
apply the inverse of the prescribed Cartan isomorphism to the
corresponding tangent vectors. By linearity, equality of a
transported parameter with a specified target parameter is
equivalent to equality of their values on these basis vectors.

## Historical analytic alternatives

The following assertions are retained as separate, unverified analytic
alternatives. They are outside the selected algebraic assertion and
are not outstanding obligations for that assertion.

### Finite-index averaging in the prescribed norm topology

**Proposition.** Let $G$ be a group, let $H\subseteq G$ be a subgroup
of finite index, and let $V$ be a complex normed vector space. Let
$\pi:G\to\operatorname{GL}(V)$ be a representation by bounded
linear operators. Suppose that $b$ is an $H$-invariant Hermitian
form on $V$ and that there exist real constants $a,B>0$ such that
$$
a\|v\|^2\le b(v,v)\le B\|v\|^2\qquad(v\in V).
$$
Then $V$ admits a $G$-invariant Hermitian form $b_G$ and a real
constant $B_G>0$ satisfying
$$
a\|v\|^2\le b_G(v,v)\le B_G\|v\|^2\qquad(v\in V).
$$
In particular the norm defined by $b_G$ has the prescribed topology;
if $V$ is complete, the new norm is complete as well.

**Proof.** For a left coset $q=gH$, set
$$
b_q(v,w)=b(\pi(g^{-1})v,\pi(g^{-1})w).
$$
Replacing $g$ by $gh$, $h\in H$, does not change $b_q$, by
$H$-invariance. Thus
$b_G=\sum_{q\in G/H}b_q$ is well defined and Hermitian.
For $x\in G$, the relation
$b_q(\pi(x)v,\pi(x)w)=b_{x^{-1}q}(v,w)$ shows that
$b_G$ is $G$-invariant.

Every term is nonnegative on the diagonal. The identity coset
contributes exactly $b(v,v)$, giving the stated lower bound.
Choose one representative $g_q$ of each coset. Boundedness gives
$$
b_G(v,v)\le
B\sum_{q\in G/H}\|\pi(g_q^{-1})\|^2\|v\|^2.
$$
One may take
$B_G=1+B\sum_q\|\pi(g_q^{-1})\|^2$.
Both constants in the two-sided norm comparison are strictly
positive, so the new norm and the prescribed norm are equivalent.
Equivalent norms have the same Cauchy sequences and completeness.
This completes the proof. $\square$


### Closed ranges of the original continuous intertwiners

**Definition.** A representation by bounded operators on a complex
normed vector space is topologically irreducible if its only closed
invariant complex linear subspaces are zero and the whole space.

**Lemma.** Let $V$ and $U$ be complex Banach spaces carrying
representations $\pi$ and $\sigma$ by bounded operators. Suppose
that $\pi$ is topologically irreducible. Let $F:V\to U$ and
$L:U\to V$ be bounded equivariant linear maps. If $FL$ has a
nonzero eigenvalue $\lambda$, then $F$ is injective, its range is
closed, and $F$ is a continuous linear isomorphism from $V$ onto
its range with the induced topology.

**Proof.** Let $E=\ker(FL-\lambda\operatorname{id}_U)$. This is
a nonzero closed $\sigma$-invariant subspace. For every $y\in E$,
$$
y=F(\lambda^{-1}Ly),
$$
so $E\subseteq F(V)$. Therefore $F^{-1}(E)$ is a nonzero closed
$\pi$-invariant subspace, and topological irreducibility gives
$F^{-1}(E)=V$. It follows that $F(V)=E$, which is closed.
The kernel of $F$ is also closed and invariant. Since $F(V)$ is
nonzero, this kernel is proper and hence zero. The Banach open
mapping theorem now gives continuity of the inverse on the original
closed range. This completes the proof. $\square$

**Proposition.** In the preceding lemma, suppose that $U$ is a Hilbert
space and that $\sigma$ is unitary. Then $V$ admits a
$G$-invariant Hermitian form $b$ and positive constants $a,B$ such
that
$$
a\|v\|^2\le b(v,v)\le B\|v\|^2\qquad(v\in V).
$$

**Proof.** Put $b(v,w)=\langle Fv,Fw\rangle_U$. Equivariance of
$F$ and unitarity of $\sigma$ give invariance. Let $e:V\to F(V)$
be the continuous linear isomorphism given by the preceding lemma,
and put $D=1+\|e^{-1}\|$. For every $v\in V$,
$$
\|v\|\le D\|Fv\|,
\qquad \|Fv\|\le\|F\|\|v\|.
$$
Thus one may take $a=D^{-2}$ and $B=1+\|F\|^2$.
These bounds retain the prescribed norm topology. This completes
the proof. $\square$

**Lemma.** Let $U$ be a complex vector space, let
$\mathcal A\subseteq\operatorname{End}_{\mathbb C}(U)$ be a
finite-dimensional unital subalgebra, and let $A\in\mathcal A$.
Let $\ell_A:\mathcal A\to\mathcal A$ denote left multiplication
by $A$. If $\operatorname{tr}(\ell_A)\ne0$, then $A$, acting on
the original space $U$, has a nonzero eigenvalue.

**Proof.** The characteristic polynomial of $\ell_A$ splits over
$\mathbb C$, and its roots counted with multiplicity sum to
$\operatorname{tr}(\ell_A)$. Hence one root $\lambda$ is
nonzero. Choose a nonzero eigenvector $T\in\mathcal A$ with
$AT=\lambda T$. Since $T$ is a nonzero endomorphism of the
original space $U$, there exists $u\in U$ such that $Tu\ne0$.
Then $A(Tu)=\lambda Tu$, so $Tu$ is the required original
eigenvector. This completes the proof. $\square$


### The original finite-index coinduced Hilbert representation

**Definition.** For a subgroup $H\subseteq G$ and a complex
representation $\tau$ of $H$ on $W$, its coinduced representation
has underlying vector space
$$
\operatorname{Coind}_H^G(W)
=\{f:G\to W:f(hg)=\tau(h)f(g)\text{ for all }h\in H,\ g\in G\},
$$
with $G$-action $(\sigma(x)f)(g)=f(gx)$.

**Lemma.** Choose a representative $r_q\in G$ of each left coset
$q\in G/H$. The map
$$
f\longmapsto (f(r_q^{-1}))_{q\in G/H}
$$
is a complex linear isomorphism from this coinduced representation
space to $\prod_{q\in G/H}W$.

**Proof.** For $g\in G$, put $q_g=g^{-1}H$. Then
$h_g=gr_{q_g}$ belongs to $H$, and the inverse map sends
$(w_q)_q$ to $f(g)=\tau(h_g)w_{q_g}$.
For $h\in H$, one has $q_{hg}=q_g$ and $h_{hg}=hh_g$.
Thus the resulting function satisfies the required original
covariance. Conversely, that covariance gives
$f(g)=\tau(h_g)f(r_{q_g}^{-1})$ for every original coinduced
function. At $g=r_q^{-1}$, one has $q_g=q$ and $h_g=1$.
The two displayed maps are therefore mutually inverse and linear.
This completes the proof. $\square$

**Proposition.** Suppose that $H$ has finite index and that $W$ is
a Hilbert space on which $\tau$ is unitary. The original coinduced
representation is equivalent to a unitary representation on the
finite Hilbert direct sum $\bigoplus_{q\in G/H}W$. Under this
equivalence its original functions have inner product
$$
\langle f_1,f_2\rangle
=\sum_{q\in G/H}\langle f_1(r_q^{-1}),f_2(r_q^{-1})\rangle_W.
$$

**Proof.** The preceding isomorphism identifies the original
coinduced carrier with this finite Hilbert sum. If $r_q$ is
replaced by $r_qh$, $h\in H$, both function values in the
corresponding summand are multiplied by $\tau(h^{-1})$.
Unitarity makes the summand independent of the representative.
For $x\in G$, right translation of the original functions changes
the left coset $q$ to $x^{-1}q$. This permutes the finite summands,
so the inner product is invariant. The resulting linear operators
are isometries and are therefore bounded. This completes the proof.
$\square$


### The continuous maps supplied by the original summand

**Proposition.** Let $\pi$ be a representation by bounded operators
on a complex Banach space $V$, let $H\subseteq G$ have finite
index, and let $\tau$ be a unitary representation of $H$ on a
Hilbert space $W$. Suppose there are bounded $H$-equivariant maps
$P:V\to W$ and $J:W\to V$ with $PJ=\operatorname{id}_W$.
Let $U=\bigoplus_{q\in G/H}W$ carry the preceding original
unitary coinduced realization. There are bounded $G$-equivariant
maps $F:V\to U$ and $L:U\to V$ with
$$
(Fv)_q=P\pi(r_q^{-1})v,
\qquad Lu=\sum_{q\in G/H}\pi(r_q)J(u_q).
$$
For every $q$ and $w\in W$, let $\iota_qw\in U$ be the vector
whose $q$-coordinate is $w$ and whose other coordinates vanish.
Then
$$
(FL\iota_qw)_q=w.
$$

**Proof.** The forward formula is the original coinduced function
$g\mapsto P\pi(g)v$ in its literal coset coordinates.
$H$-equivariance of $P$ gives the original inducing covariance;
right translation gives $G$-equivariance. Each coordinate operator
is bounded, so $F$ is bounded on the finite Hilbert sum. The
reverse map is a finite sum of bounded maps and is therefore bounded.

For $g\in G$ and $q\in G/H$, put $q'=g^{-1}q$ and
$h=r_q^{-1}gr_{q'}\in H$. The original coinduced covariance gives
$(\sigma(g)u)_q=\tau(h)u_{q'}$. Since $J$ intertwines the
original $H$-actions,
$$
\pi(r_q)J((\sigma(g)u)_q)
=\pi(r_qh)J(u_{q'})
=\pi(g)\pi(r_{q'})J(u_{q'}).
$$
Summing and using the permutation $q\mapsto g^{-1}q$ gives
$L\sigma(g)=\pi(g)L$. Finally,
$L\iota_qw=\pi(r_q)Jw$, and hence
$$
(FL\iota_qw)_q
=P\pi(r_q^{-1})\pi(r_q)Jw=PJw=w.
$$
This completes the proof. $\square$


### The normal subgroup restriction and continuous Schur lemma

**Lemma.** Suppose $H$ is normal in $G$. In the preceding original
coinduced Hilbert realization, for every $h\in H$, $u\in U$ and
$q\in G/H$ one has
$$
(\sigma(h)u)_q=\tau(r_q^{-1}hr_q)u_q.
$$
Thus the restriction is the finite Hilbert sum of the original
inducing representation composed with these conjugations of $H$.

**Proof.** For an original coinduced function $f$, covariance gives
$$
f(r_q^{-1}h)
=f((r_q^{-1}hr_q)r_q^{-1})
=\tau(r_q^{-1}hr_q)f(r_q^{-1}).
$$
Normality places $r_q^{-1}hr_q$ in the same original subgroup.
The literal evaluation formula for the original equivalence and its
equivariance give the asserted coordinate action. This completes
the proof. $\square$

**Lemma.** Let $\rho$ be a topologically irreducible representation
by bounded operators on a nonzero complex Hilbert space $E$. Every
bounded selfadjoint operator $A$ commuting with $\rho$ is a real
scalar multiple of the identity.

**Proof.** Every nonzero bounded operator $D$ commuting with
$\rho$ is injective: its kernel is a closed invariant proper
subspace. For a selfadjoint commuting operator $B$, its positive
and negative parts $B_+$ and $B_-$ also commute with $\rho$,
and $B_+B_-=0$. If $B_+\ne0$, injectivity of $B_+$ gives
$B_-=0$. Consequently either $B\ge0$ or $B\le0$.

Choose $v\ne0$ and set
$c=\operatorname{Re}\langle Av,v\rangle/\|v\|^2$.
Then $B=A-c\operatorname{id}$ is selfadjoint, commutes with
$\rho$, and satisfies
$\operatorname{Re}\langle Bv,v\rangle=0$.
If $B\ge0$, its positive square root gives
$$
\|B^{1/2}v\|^2
=\operatorname{Re}\langle Bv,v\rangle=0,
$$
so $Bv=0$. If $B\le0$, apply the same argument to $-B$.
Since $v\ne0$, injectivity forces $B=0$ in either case.
Therefore $A=c\operatorname{id}$. This completes the proof.
$\square$

**Theorem.** Let $\rho$ be a topologically irreducible unitary
representation on a nonzero complex Hilbert space. Every bounded
operator commuting with $\rho$ is a complex scalar multiple of
the identity.

**Proof.** For every $g$, unitarity gives
$\rho(g)^*=\rho(g^{-1})$. Taking adjoints of the commutation
equation at $g^{-1}$ shows that $T^*$ commutes with $\rho$
whenever $T$ does. The bounded selfadjoint operators
$(T+T^*)/2$ and $(T-T^*)/(2i)$ therefore commute with $\rho$.
By the preceding lemma they are real scalar operators. Recombining
these two operators makes $T$ a complex scalar operator. This
completes the proof. $\square$

**Corollary.** Let $\rho_1$ and $\rho_2$ be topologically
irreducible unitary representations on nonzero complex Hilbert
spaces. Every nonzero bounded intertwiner $S$ between them has a
bounded inverse, and every bounded intertwiner $T$ between them
is a complex scalar multiple of $S$.

**Proof.** The adjoint $S^*$ intertwines in the reverse direction.
The preceding theorem gives $S^*S=a\operatorname{id}$ and
$SS^*=b\operatorname{id}$. Positivity and $S\ne0$ imply
$a,b>0$. The identity $S(S^*S)=(SS^*)S$ gives $a=b$.
Thus $a^{-1}S^*$ is a bounded inverse of $S$.
The bounded operator $S^{-1}T$ commutes with $\rho_1$ and hence
is scalar. Multiplication by $S$ gives the asserted expression for
$T$. This completes the proof. $\square$


### The finite commutant and its original multiplication trace

**Proposition.** Let $I$ be a finite nonempty set, and let
$\kappa_i$ be topologically irreducible unitary representations of
a group $H$ on nonzero Hilbert spaces $W_i$. Put
$U=\bigoplus_{i\in I}W_i$ and let $H$ act diagonally. Let
$\mathcal B$ be the unital subalgebra of bounded operators on
$U$ commuting with that actual diagonal action. Then the matrix
block map is a complex linear isomorphism
$$
\mathcal B\longrightarrow
\prod_{(i,j)\in I\times I}
\operatorname{Hom}^{\mathrm{bd}}_H(W_j,W_i).
$$
Here $\operatorname{Hom}^{\mathrm{bd}}_H$ denotes the vector space
of bounded complex linear equivariant maps. In particular,
$\mathcal B$ is finite dimensional.

**Proof.** Let $p_i:U\to W_i$ and $\iota_j:W_j\to U$
be the original coordinate projection and inclusion. The block of
$T\in\mathcal B$ is $T_{ij}=p_iT\iota_j$, and it intertwines
the actual coordinate actions. Conversely, a family of such blocks
defines the bounded equivariant operator
$u\mapsto\sum_{i,j}\iota_iT_{ij}p_j u$. The sums are finite.
The identities $p_i\iota_j=0$ for $i\ne j$,
$p_i\iota_i=\operatorname{id}$ and
$\sum_i\iota_ip_i=\operatorname{id}_U$ prove that these maps
are mutually inverse. The continuous Schur corollary makes each
factor zero or one dimensional. Their finite product, and hence
$\mathcal B$, is finite dimensional. This completes the proof.
$\square$

**Lemma.** Let $M=\prod_{i\in I}M_i$ be a finite product of
finite-dimensional complex vector spaces, and let $T\in
\operatorname{End}_{\mathbb C}(M)$. With the original coordinate
maps $p_i$ and $\iota_i$, one has
$$
\operatorname{tr}(T)=\sum_{i\in I}
\operatorname{tr}(p_iT\iota_i).
$$

**Proof.** Substitute
$\operatorname{id}_M=\sum_i\iota_ip_i$ into $T$, apply linearity
of trace, and use
$\operatorname{tr}((T\iota_i)p_i)
=\operatorname{tr}(p_iT\iota_i)$ on each summand. This completes
the proof. $\square$

**Proposition.** In the preceding commutant, let $A\in\mathcal B$
satisfy $p_iA\iota_i=\operatorname{id}_{W_i}$ for every $i$.
For left multiplication $\ell_A$ on the actual algebra
$\mathcal B$, one has
$$
\operatorname{tr}(\ell_A)=\dim_{\mathbb C}\mathcal B\ne0.
$$

**Proof.** In the block equivalence, place an intertwiner $S$ in
the single coordinate $(i,j)$ and put zero in all other coordinates.
The $(i,j)$-block of its left product by $A$ is
$A_{ii}S=S$. Thus the diagonal endomorphism of every original
intertwiner factor is its identity. The preceding trace formula
therefore gives the sum of the dimensions of those factors, which
is $\dim\mathcal B$. The original identity operator belongs to
$\mathcal B$ and is nonzero because $U\ne0$, so this dimension
is positive. This completes the proof. $\square$


### The original normal finite-index summand implication

**Theorem.** Let $\pi$ be a topologically irreducible representation
by bounded operators on a complex Banach space $V$. Let
$H\triangleleft G$ have finite index. Let $\tau$ be a
topologically irreducible unitary representation of $H$ on a
nonzero Hilbert space $W$. Suppose that the original restriction
has $\tau$ as a bounded direct summand: there are bounded
$H$-equivariant maps $P:V\to W$ and $J:W\to V$ satisfying
$PJ=\operatorname{id}_W$. Then there is a $G$-invariant
Hermitian form $b$ on the original space $V$ and constants
$a,B>0$ such that
$$
a\|v\|^2\le b(v,v)\le B\|v\|^2\qquad(v\in V).
$$

**Proof.** Construct the original unitary coinduced realization
$U$ and the preceding bounded equivariant maps $F:V\to U$ and
$L:U\to V$. Normality identifies the original restriction of
$U$ with the finite Hilbert sum of the conjugates of $\tau$.
Conjugation is an automorphism of the same subgroup, so every
coordinate action is topologically irreducible and unitary.
The operator $A=FL$ commutes with this actual subgroup action.

The preceding block equivalence constructs its finite-dimensional
bounded commutant $\mathcal B$. The actual diagonal identities
$(FL\iota_qw)_q=w$ give
$\operatorname{tr}(\ell_A)=\dim\mathcal B\ne0$.
Forgetting continuity identifies $\mathcal B$ algebra-isomorphically
with its actual image in the endomorphisms of the original space
$U$, and preserves this multiplication trace. The original
operator-algebra eigenvalue lemma therefore supplies a nonzero
eigenvalue of the actual operator $FL$ on $U$.

The original closed-range lemma now applies to $F,L$ and the
given topologically irreducible source. Thus $F$ is injective with
closed range and has a continuous inverse onto that range. Pull
back the original unitary inner product on $U$ through $F$.
The preceding norm-bound proposition gives the displayed positive
lower and finite upper bounds in the prescribed original norm.
This completes the proof. $\square$

The scalar rank-one comparison is applied in Proposition 8.1. [The original separate formulation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalSphericalSimpleRootReflection.lean#L29).
