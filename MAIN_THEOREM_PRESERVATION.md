# Numbered results of ABPTV

Of the 61 numbered entries, 56 have Lean references to a total of 123 distinct declarations. The paper links give the mathematical assertions and their hypotheses. The Lean links include the surrounding variables and local assumptions. Each link points to the statement in its source module.

The [assumptions](docs/knowledge/paper/admissions.md) and [proof dependencies](docs/knowledge/paper/lean-dependencies.json) record the scope of the results. An entry designated as a paper input is taken as a hypothesis. Conjectures are left open.

The reference revision `c3863ce916cae85f3bc6f228628ff3afd87627e1` is preserved in the [original modules](reduction/baseline/statement-sources.zip), [index of source locations and checksums](reduction/baseline/declarations.json), and [original assignments](reduction/baseline/numbered-entries.json). These records retain the original names and statements for comparison.

## Section 1

| Paper entry | Lean declarations |
| --- | --- |
| [Definition 1.1](docs/knowledge/paper/01.md#L5) · Pseudospherical complementary series | [`complementarySeries`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ComplementarySeries.lean#L29)<br>[`distinguishedComplementarySeries`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DistinguishedConstituentActions.lean#L108)<br>[`IsUnitarizableDistinguishedConstituent`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DistinguishedConstituentActions.lean#L68) |
| [Conjecture 1.3](docs/knowledge/paper/01.md#L13) · The unitary Shimura correspondence | Conjecture |
| [Theorem 1.4](docs/knowledge/paper/01.md#L21) · The classical injection | [`theorem14`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem14.lean#L64) |
| [Theorem 1.5](docs/knowledge/paper/01.md#L32) · Metaplectic–orthogonal unitarity equivalence | [`theorem15`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem15.lean#L52) |
| [Definition 1.6](docs/knowledge/paper/01.md#L43) · The associated group in simply laced type and type $`G_2`$ | [`isAssociatedSplitLinearGroup_iff_of_retained`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedSplitLinearGroup.lean#L171) |
| [Definition 1.7](docs/knowledge/paper/01.md#L51) · The associated group in the dual realization | [`isAssociatedSplitLinearGroup_iff_of_dual`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedSplitLinearGroup.lean#L184) |

## Section 2

| Paper entry | Lean declarations |
| --- | --- |
| [Proposition 2.2](docs/knowledge/paper/02.md#L3) · Genuine representations with prescribed central character | [`smooth_abelian_covering_central_character_spec`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SmoothCentralCharacter.lean#L158)<br>[`existsUnique_smooth_genuine_central_character`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SmoothCentralCharacter.lean#L224) |

## Section 3

| Paper entry | Lean declarations |
| --- | --- |
| [Lemma 3.5](docs/knowledge/paper/03.md#L5) · The normalized identification of roots and coroots | [`associatedDualScaling_root`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean#L227)<br>[`associatedScaling`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean#L207)<br>[`associatedDualScaling`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean#L214) |
| [Lemma 3.8](docs/knowledge/paper/03.md#L15) · The image of the centre modulo two | [`exists_original_compact_cartan_lattice_center`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCartanLatticeCenter.lean#L159) |
| [Lemma 3.10](docs/knowledge/paper/03.md#L34) · A torus commutator formula | [`exists_original_cartan_commutator_eq_realHilbertSymbol`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCartanCommutator.lean#L114) |
| [Lemma 3.12](docs/knowledge/paper/03.md#L44) · The centre in simply laced type and type $`G_2`$ | [`original_splitCartan_centers_of_simplyLaced_or_G2`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalSplitCartanCenters.lean#L237) |

## Section 4

| Paper entry | Lean declarations |
| --- | --- |
| [Definition 4.1](docs/knowledge/paper/04.md#L3) · The split linear group and its double cover | [`IsConnectedLieGroupDoubleCover`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CentralDoubleCover.lean#L140)<br>[`cartanFixedSubgroup`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Notation.lean#L19)<br>[`borelThetaIntersection`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Notation.lean#L27)<br>[`compactCartanIntersection`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Notation.lean#L34)<br>[`CompactType`](lean/LanglandsLean/RepresentationTheory/HarishChandra/KTypes/CompactTypes.lean#L50)<br>[`IsBorelPositiveSystem`](lean/LanglandsLean/RepresentationTheory/HarishChandra/RootSystems/RootParameters.lean#L99) |
| [Definition 4.4](docs/knowledge/paper/04.md#L11) · Metaplectic roots | [`IsMetaplecticRankOneMap`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RankOneCoverFactorization.lean#L178) |
| [Lemma 4.5](docs/knowledge/paper/04.md#L19) · The root-length criterion | [`exists_original_metaplectic_root_criterion`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalMetaplecticRootCriterion.lean#L57) |
| [Lemma 4.8](docs/knowledge/paper/04.md#L29) · The commutator of two coroot endpoints | [`exists_original_prescribedRootElements_commutator_of_normalized`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCartanLatticeCenter.lean#L327)<br>[`commutatorElement_original_coroots_eq_normalized`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalEndpointCommutatorAssembly.lean#L105) |
| [Definition 4.9](docs/knowledge/paper/04.md#L39) · Levels and pseudospherical types | [`HasRepresentationLevelAtMost`](lean/LanglandsLean/RepresentationTheory/HarishChandra/KTypes/CompactTypeLevel.lean#L68)<br>[`HasCompactTypeLevelAtMost`](lean/LanglandsLean/RepresentationTheory/HarishChandra/KTypes/CompactTypeLevel.lean#L182)<br>[`IsPseudosphericalMType`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean#L108)<br>[`IsPseudosphericalCompactType`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean#L119)<br>[`IsFineCompactType`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean#L127)<br>[`IsPetiteCompactType`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean#L135)<br>[`IsPseudosphericalRepresentation`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean#L168) |
| [Lemma 4.11](docs/knowledge/paper/04.md#L47) · Centrality, Weyl invariance, and the character action | [`exists_original_pseudospherical_centrality_and_weyl`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalWeylInvariance.lean#L191)<br>[`exists_original_pseudospherical_class_action`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalClassAction.lean#L55) |
| [Lemma 4.18](docs/knowledge/paper/04.md#L66) · The highest-weight test for level | [`exists_original_compact_type_highestWeight_level`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCompactTypeHighestWeight.lean#L165) |
| [Lemma 4.19](docs/knowledge/paper/04.md#L82) · Pseudospherical types of a split linear group | [`original_linear_pseudospherical_types`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalLinearPseudosphericalTypes.lean#L43) |
| [Lemma 4.20](docs/knowledge/paper/04.md#L92) · Restriction and comparison of complementary series | [`exists_original_geometric_complementarySeries_prescribed_cartan_maps`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalGeometricArbitraryCartanComplementarySeries.lean#L88)<br>[`exists_original_geometric_complementarySeries_prescribed_torus_maps`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalGeometricTorusMapComplementarySeries.lean#L54)<br>[`isUnitarizable_iff_comp_finiteIndex`](lean/LanglandsLean/RepresentationTheory/HarishChandra/HermitianForms/FiniteIndexUnitarity.lean#L219) |

## Section 5

| Paper entry | Lean declarations |
| --- | --- |
| [Lemma 5.1](docs/knowledge/paper/05.md#L5) · Central characters of the covering compact Cartan | [`exists_original_pseudospherical_global_central_character_bijection`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalCentralCharacters.lean#L331)<br>[`exists_original_spin_pseudospherical_classes`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalSpinPseudosphericalClasses.lean#L325)<br>[`exists_original_symplectic_pseudospherical_classes`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalSymplecticPseudosphericalClasses.lean#L214) |
| [Proposition 5.2](docs/knowledge/paper/05.md#L148) · Extension to the maximal compact group | [`exists_original_pseudospherical_compact_extension`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedFamilyOnSplitCartan.lean#L438) |
| [Lemma 5.4](docs/knowledge/paper/05.md#L167) · Transitivity of the real-form normalizer | [`exists_original_pseudospherical_normalizer_transitivity`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalNormalizerTransitivity.lean#L190) |
| [Definition 5.5](docs/knowledge/paper/05.md#L189) · The distinguished constituent | [`HasDistinguishedJointTypeSubquotient`](lean/LanglandsLean/RepresentationTheory/HarishChandra/Induction/DistinguishedInducedConstituent.lean#L30)<br>[`distinguishedJointConstituent`](lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/ChosenDistinguishedConstituent.lean#L89)<br>[`distinguishedJointRepresentation`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedDistinguishedHarishChandra.lean#L25)<br>[`exists_original_distinguished_constituent`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalDistinguishedConstituent.lean#L161) |
| [Proposition 5.6](docs/knowledge/paper/05.md#L197) · Pseudospherical parameters at fixed infinitesimal character | [`exists_original_pseudospherical_class_bijections`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalClassBijections.lean#L292)<br>[`exists_covering_pseudospherical_class_bijections`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveringPseudosphericalClassBijections.lean#L461) |

## Section 6

| Paper entry | Lean declarations |
| --- | --- |
| [Definition 6.1](docs/knowledge/paper/06.md#L3) · The associated root datum | [`associatedRootDatum`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean#L334)<br>[`associatedDualRootDatum`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean#L346)<br>[`IsAssociatedSplitLinearGroup`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedSplitLinearGroup.lean#L156)<br>[`associatedSplitLinearGroup`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedSplitLinearGroup.lean#L201) |
| [Lemma 6.3](docs/knowledge/paper/06.md#L11) · The image of the associated Cartan map | [`exists_original_associated_cartan_images`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalAssociatedCartanImage.lean#L152)<br>[`exists_cartanParameterPullback_equiv`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedCartanDifferential.lean#L68) |
| [Lemma 6.4](docs/knowledge/paper/06.md#L28) · The character parametrization from the associated group | [`exists_original_geometric_associated_cartan_characters`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalAssociatedCartanCharacters.lean#L859) |

## Section 7

| Paper entry | Lean declarations |
| --- | --- |
| [Conjecture 7.1](docs/knowledge/paper/07.md#L3) · Equality of the pseudospherical complementary series | Conjecture |

## Section 8

| Paper entry | Lean declarations |
| --- | --- |
| [Proposition 8.1](docs/knowledge/paper/08.md#L3) · Reduction through standard Levi subgroups | [`originalAlgebraic_proposition81`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalProposition81.lean#L66)<br>[`originalAlgebraicLevis_dominant_ambientUnitary_iff`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalAlgebraicDominantComparison.lean#L210) |

## Section 9

| Paper entry | Lean declarations |
| --- | --- |
| [Definition 9.1](docs/knowledge/paper/09.md#L3) · Petite Weyl representations | [`IsPetiteWeylRepresentation`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteWeylRepresentations.lean#L91) |
| [Proposition 9.2](docs/knowledge/paper/09.md#L11) · The classical list of petite Weyl representations | [`petiteWeylRepresentation_typeA`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalWeylCartan.lean#L94)<br>[`petiteWeylRepresentation_typeC_in_coordinates`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCWeylCoordinateClassification.lean#L26)<br>[`petiteWeylRepresentation_typeD`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalWeylCartan.lean#L511) |

## Section 10

| Paper entry | Lean declarations |
| --- | --- |
| [Lemma 10.2](docs/knowledge/paper/10.md#L3) · Normalizer representations over a fixed type | [`originalNormalizerTypeEquiv`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalNormalizerTypeCorrespondence.lean#L151)<br>[`originalCompactNormalizerWeylEquiv`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalNormalizerTypeCorrespondence.lean#L112) |
| [Definition 10.5](docs/knowledge/paper/10.md#L69) · The action on compact multiplicity spaces | [`CompactMultiplicity`](lean/LanglandsLean/RepresentationTheory/HarishChandra/KTypes/CompactMultiplicityWeylAction.lean#L31)<br>[`compactMultiplicityRepresentation`](lean/LanglandsLean/RepresentationTheory/HarishChandra/KTypes/CompactMultiplicityWeylAction.lean#L82)<br>[`exists_compactMultiplicityEquiv_normalizedPrincipalSeries`](lean/LanglandsLean/RepresentationTheory/HarishChandra/KTypes/CompactMultiplicityPrincipalSeries.lean#L93) |
| [Definition 10.7](docs/knowledge/paper/10.md#L86) · Petite compact types and their Weyl constituents | [`petiteCompactTypes`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteTypeSets.lean#L47)<br>[`petiteWeylConstituents`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteTypeSets.lean#L106)<br>[`coveredPetiteCompactTypes`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteTypeSets.lean#L179)<br>[`coveredPetiteWeylConstituents`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteTypeSets.lean#L187) |
| [Lemma 10.9](docs/knowledge/paper/10.md#L103) · Petite constituents for classical linear groups | [`exists_originalClassical_petite_classification`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalClassicalPetiteClassification.lean#L278)<br>[`exists_originalClassical_petite_iff_and_individual`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalClassicalPetiteClassification.lean#L166) |

## Section 11

| Paper entry | Lean declarations |
| --- | --- |
| [Proposition 11.1](docs/knowledge/paper/11.md#L3) · Parametrization of genuine petite types | [`exists_original_petite_compact_type_bijection`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPetiteParametrization.lean#L37) |

## Section 12

| Paper entry | Lean declarations |
| --- | --- |
| [Lemma 12.1](docs/knowledge/paper/12.md#L7) · Linear special linear groups | [`lemma12_1_proved_with_theorem13_23`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalPetiteDetection.lean#L212)<br>[`typeA_sphericalCompact_exhaustion_of_pairedPlaneRotations`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAPairedCompactExhaustion.lean#L53) |
| [Lemma 12.2](docs/knowledge/paper/12.md#L149) · The special linear double cover | [`exists_typeA_genuine_petite_compact_classification`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAGenuinePetiteClassification.lean#L124) |
| [Lemma 12.4](docs/knowledge/paper/12.md#L159) · Linear symplectic groups | [`lemma12_4_proved_with_theorem13_23`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SymplecticPetiteExhaustion.lean#L144) |
| [Lemma 12.5](docs/knowledge/paper/12.md#L171) · The metaplectic group | [`exists_original_typeC_metaplecticPetiteTable`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCOriginalGraphCartan.lean#L197)<br>[`typeCMetaplecticPetiteTable_of_coordinates`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCMetaplecticPetiteTable.lean#L143)<br>[`IsTypeCMetaplecticPetiteTable`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCMetaplecticPetiteTable.lean#L74) |
| [Lemma 12.7](docs/knowledge/paper/12.md#L327) · Linear split even spin groups | [`lemma12_7_proved_with_theorem13_23`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalPetiteDetection.lean#L63)<br>[`typeD_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDSphericalExteriorReduction.lean#L44) |
| [Lemma 12.8](docs/knowledge/paper/12.md#L402) · Covers of split even spin groups | [`exists_original_typeD_genuine_petite_compact_classification`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDOriginalGenuinePetite.lean#L91) |
| [Lemma 12.9](docs/knowledge/paper/12.md#L453) · Linear split odd spin groups | [`lemma12_9_proved_with_theorem13_23`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalPetiteDetection.lean#L111)<br>[`lemma12_9_rankOne_proved_with_theorem13_23`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalPetiteDetection.lean#L154)<br>[`exists_typeBOriginal_petiteTable_projection`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalPetiteTable.lean#L49) |
| [Lemma 12.10](docs/knowledge/paper/12.md#L611) · Covers of split odd spin groups | [`exists_original_typeB_lemma1210`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalLemma1210.lean#L79)<br>[`exists_typeBRankOneOriginalTable_of_algebraic_group`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalRankOneTableMultiplicities.lean#L54) |
| [Proposition 12.11](docs/knowledge/paper/12.md#L619) · The set of petite Weyl constituents | [`originalCovered_proposition1211`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCoveredPetiteConstituents.lean#L62)<br>[`originalCovered_proposition1211_for_normalized_family`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCoveredPetiteConstituents.lean#L93) |

## Section 13

| Paper entry | Lean declarations |
| --- | --- |
| [Lemma 13.7](docs/knowledge/paper/13.md#L5) · Equality of the formal Weyl operators | [`associated_rational_weylWordOperator_eq`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedWeylOperators.lean#L171)<br>[`associatedDual_rational_weylWordOperator_eq`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedWeylOperators.lean#L188)<br>[`associated_complex_weylWordOperator_eq`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedWeylOperators.lean#L125)<br>[`associatedDual_complex_weylWordOperator_eq`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedWeylOperators.lean#L143) |
| [Theorem 13.10](docs/knowledge/paper/13.md#L57) · The invariant Hermitian form on the distinguished quotient | Paper input |
| [Definition 13.11](docs/knowledge/paper/13.md#L76) · Detection of unitarity | [`DetectsUnitarity`](lean/LanglandsLean/RepresentationTheory/HarishChandra/HermitianForms/PrincipalSeriesUnitarityDetection.lean#L62)<br>[`DetectsSphericalUnitarity`](lean/LanglandsLean/RepresentationTheory/HarishChandra/HermitianForms/PrincipalSeriesUnitarityDetection.lean#L78)<br>[`IsNormalizedHermitianForm`](lean/LanglandsLean/RepresentationTheory/HarishChandra/HermitianForms/CompactUnitarityDetection.lean#L47) |
| [Lemma 13.13](docs/knowledge/paper/13.md#L90) · The normalized rank-one scalars | [`exists_original_rankOne_intertwiner_and_scalar_continuation`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalRankOneScalarFamily.lean#L35)<br>[`isNormalizedRankOneMultiplicityFamily_of_original_integrals`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalStandardRankOneFamily.lean#L25)<br>[`normalizedRankOneFamily_absoluteWeight_ordinary_formula`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/StandardRankOneMultiplicityFamily.lean#L75) |
| [Proposition 13.18](docs/knowledge/paper/13.md#L156) · Simple intertwiners on petite types | [`original_petite_simple_intertwiner`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPetiteSimpleIntertwiner.lean#L28)<br>[`associated_compact_petite_simple_intertwiner_ordinary`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedPetiteSimpleFactors.lean#L84)<br>[`associated_compact_petite_simple_intertwiner_ordinary_of_extension`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedPetiteSimpleFactors.lean#L128) |
| [Corollary 13.19](docs/knowledge/paper/13.md#L166) · Intertwiners on petite multiplicity spaces | [`original_petite_intertwiner_product`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteIntertwinerProducts.lean#L139)<br>[`compact_petite_intertwiner_product`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteIntertwinerProducts.lean#L47)<br>[`linear_petite_intertwiner_product`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteIntertwinerProducts.lean#L97) |
| [Proposition 13.21](docs/knowledge/paper/13.md#L213) · Transfer of positivity on petite types | [`original_petite_positivity_transfer`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPetitePositivityTransfer.lean#L199)<br>[`petite_positivity_transfer`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetitePositivityTransfer.lean#L176) |
| [Corollary 13.22](docs/knowledge/paper/13.md#L261) · Both inclusions under detection | [`corollary1322_real`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalComplementaryInclusion.lean#L186)<br>[`corollary1322`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalComplementaryInclusion.lean#L105) |
| [Theorem 13.23](docs/knowledge/paper/13.md#L271) · Spherical unitarity detection for classical groups | Paper input |
| [Theorem 13.24](docs/knowledge/paper/13.md#L281) · Classical complementary series inclusion | [`theorem1324`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalComplementaryInclusion.lean#L201)<br>[`theorem1324_unitarizable`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalComplementaryInclusion.lean#L212)<br>[`theorem1324_injOn`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalComplementaryInclusion.lean#L224) |

## Section 14

| Paper entry | Lean declarations |
| --- | --- |
| [Lemma 14.1](docs/knowledge/paper/14.md#L5) · Identification of the theta partner | Paper input |
| [Theorem 14.2](docs/knowledge/paper/14.md#L20) · Equality of the complementary series | [`theorem142_original_unitarizable`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ThetaOriginalMetaplecticUnitarity.lean#L321)<br>[`theorem142_original`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ThetaOriginalMetaplecticUnitarity.lean#L336)<br>[`theorem142_unitarizable_of_metaplectic_bound`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ThetaMetaplecticUnitarity.lean#L73) |
| [Lemma 14.6](docs/knowledge/paper/14.md#L95) · An orthogonal bound on real coordinates | [`lemma146_original_orthogonal`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Lemma146Original.lean#L174)<br>[`h146`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Lemma146Original.lean#L186) |
| [Lemma 14.8](docs/knowledge/paper/14.md#L142) · A metaplectic bound on real coordinates | [`lemma148_original_metaplectic`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticPrincipalSeriesBound.lean#L156)<br>[`lemma148_original_first_real_coordinate_le`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticPrincipalSeriesBound.lean#L255) |
| [Corollary 14.12](docs/knowledge/paper/14.md#L203) · Detection of metaplectic unitarity | [`corollary1412`](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticUnitarityDetection.lean#L144) |
