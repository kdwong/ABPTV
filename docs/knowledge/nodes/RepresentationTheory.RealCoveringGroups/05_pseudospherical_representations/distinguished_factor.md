---
id: unitary_shimura.distinguished_factor
title: Uniqueness of the pseudospherical constituent at fixed infinitesimal character
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_extension
- unitary_shimura.notation
- unitary_shimura.pseudospherical_types
- unitary_shimura.simply_connected_subgroup_lift
- unitary_shimura.compact_induction_multiplicity_one
- unitary_shimura.smooth_compact_realization
- unitary_shimura.smooth_cover_product_factors
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
- unitary_shimura.distinguished_induced_constituent
- unitary_shimura.joint_action_algebra
- unitary_shimura.normalized_principal_series
- unitary_shimura.differentiated_induction
- unitary_shimura.compact_intertwiner_lifting
- unitary_shimura.original_distinguished_constituent
- unitary_shimura.infinitesimal_character
- unitary_shimura.original_pseudospherical_central_character_bijection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralGenerationSimpleQuotients
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedModule
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedSmooth
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedPBW
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothSymmetricPower
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedSymbols
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedCentralGeneration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedProjection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedInvariantLifts
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPolarization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPairing
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedSymbolEvaluation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedComplement
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarTensorSymbols
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebraSurjection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.JointCentralGenerationUniqueness
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalScalarSymbols
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalInvariantSymbols
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantSymbolRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanCompactProjection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerAdjointFixed
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanSymbolRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactWeylRepresentatives
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedCompactWeyl
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanSymbolLifting
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrizationEquivariance
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanKillingSymbolRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedCartanEigenspaceAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCompactSymbolLifting
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalCentralGeneration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCompactLieInducingAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedUniqueness
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCoveringTransport
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalUniqueness
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.JointRepresentationClasses
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactOccurrenceBijection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalHarishChandraClasses
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCartanRecovery
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedOccurrenceClasses
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalFamily
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalClassBijections
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalClassBijections
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCenter
  declarations:
  - Langlands.RealCoveringGroups.nonempty_equiv_simpleQuotients_of_central_generation
  - Langlands.RealCoveringGroups.compactLieInductionRelations
  - Langlands.RealCoveringGroups.compactLieInducedModule
  - Langlands.RealCoveringGroups.compactLieInducedGenerator
  - Langlands.RealCoveringGroups.compactLieInducedGenerator_intertwines
  - Langlands.RealCoveringGroups.compactLieInducedGenerator_balanced
  - Langlands.RealCoveringGroups.compactLieInducedGenerator_span
  - Langlands.RealCoveringGroups.existsUnique_compactLieInduced_lift
  - Langlands.RealCoveringGroups.compactLieInduced_lift_surjective_of_span
  - Langlands.RealCoveringGroups.exists_envelopingAction_of_lieAutomorphisms
  - Langlands.RealCoveringGroups.exists_compactLieInduced_action
  - Langlands.RealCoveringGroups.existsUnique_compactLieInduced_joint_lift
  - Langlands.RealCoveringGroups.compactLieInduced_joint_lift_surjective_of_simple
  - Langlands.RealCoveringGroups.isSmoothLocallyFinite_compactLieInduced_action
  - Langlands.RealCoveringGroups.exists_smoothLocallyFinite_compactLieInduced_action
  - Langlands.RealCoveringGroups.compactLieInducedFiltration
  - Langlands.RealCoveringGroups.compactLieInducedFiltration_mono
  - Langlands.RealCoveringGroups.iSup_compactLieInducedFiltration
  - Langlands.RealCoveringGroups.compactLieInducedFiltration_stable
  - Langlands.RealCoveringGroups.compactLieInducedFiltrationPrevious
  - Langlands.RealCoveringGroups.exists_compactLieInduced_PBW_equiv
  - Langlands.RealCoveringGroups.exists_compactLieInduced_homogeneous_quotient
  - Langlands.RealCoveringGroups.exists_symmetricPower_representation
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_symmetricPower
  - Langlands.RealCoveringGroups.finiteRepresentationDifferential_symmetricPower
  - Langlands.RealCoveringGroups.exists_symmetricPower_complexifiedAdjoint_with_fixed_tensors
  - Langlands.RealCoveringGroups.submoduleBaseChangeEquiv
  - Langlands.RealCoveringGroups.injOn_symmetricPower_cartanRestriction_of_real_adjoint_orbits
  - Langlands.RealCoveringGroups.exists_complexifiedCartanEigenspaceAction
  - Langlands.RealCoveringGroups.complexificationLieEquiv_apply_of_eigenvalue
  - Langlands.RealCoveringGroups.cartanDifferential_lieAdjoint_commute
  - Langlands.RealCoveringGroups.exists_covering_compact_invariant_symbol_lifts
  - Langlands.RealCoveringGroups.exists_invariant_symbol_of_pseudospherical_baseChange
  - Langlands.RealCoveringGroups.exists_covering_pseudospherical_central_generation
  - Langlands.RealCoveringGroups.exists_complexified_compact_differential_equiv
  - Langlands.RealCoveringGroups.covering_compact_inducing_action_covariant
  - Langlands.RealCoveringGroups.compact_intertwiner_intertwines_covering_inducing_action
  - Langlands.RealCoveringGroups.jointActionEnvelopingHom
  - Langlands.RealCoveringGroups.exists_jointEquiv_of_compactLieInduced_central_generation
  - Langlands.RealCoveringGroups.harishChandra_covering_transported_actions
  - Langlands.RealCoveringGroups.exists_jointEquiv_of_covering_pseudospherical_type
  - Langlands.RealCoveringGroups.exists_jointEquiv_of_covering_pseudospherical_harishChandra
  - Langlands.RealCoveringGroups.JointRepresentation
  - Langlands.RealCoveringGroups.JointRepresentation.IsIsomorphic
  - Langlands.RealCoveringGroups.JointRepresentation.isomorphismSetoid
  - Langlands.RealCoveringGroups.JointRepresentation.IsomorphismClasses
  - Langlands.RealCoveringGroups.JointRepresentation.IsIsomorphic.exists_nonzero_intertwiner
  - Langlands.RealCoveringGroups.JointRepresentation.ContainsCompactType
  - Langlands.RealCoveringGroups.exists_compactOccurrence_class_equiv
  - Langlands.RealCoveringGroups.genuineHarishChandraRepresentationsContainingCompactType
  - Langlands.RealCoveringGroups.isSimpleModule_induced_jointActionAlgebra
  - Langlands.RealCoveringGroups.distinguishedJointRepresentation
  - Langlands.RealCoveringGroups.IsDistinguishedHarishChandraAtInfinitesimalCharacter
  - Langlands.RealCoveringGroups.normalized_distinguished_harishChandra_at_infinitesimalCharacter
  - Langlands.RealCoveringGroups.nonempty_equiv_inducingType_of_distinguishedJointRepresentation
  - Langlands.RealCoveringGroups.compact_occurrence_of_FDRep_iso
  - Langlands.RealCoveringGroups.exists_distinguishedOccurrence_class_equiv
  - Langlands.RealCoveringGroups.exists_covering_pseudospherical_family
  - Langlands.RealCoveringGroups.exists_covering_pseudospherical_class_bijections
  - Langlands.RealCoveringGroups.HasOriginalPseudosphericalClassBijections
  - Langlands.RealCoveringGroups.HasOriginalPseudosphericalClassBijectionsOnCartan
  - Langlands.RealCoveringGroups.exists_original_pseudospherical_class_bijections
  - Langlands.RealCoveringGroups.injOn_symmetricPower_restriction_of_real_orbits
  - Langlands.RealCoveringGroups.exists_compact_representative_of_weylGroup
  - Langlands.RealCoveringGroups.exists_compact_representative_of_complexified_weylGroup
  - Langlands.RealCoveringGroups.exists_compact_representative_of_complexified_weylGroup_of_normalized_rotations
  - Langlands.RealCoveringGroups.exists_adjointInvariant_lift_of_compactCartan_restriction
  - Langlands.RealCoveringGroups.enveloping_symmetrization_intertwines
  - Langlands.RealCoveringGroups.exists_compactLieInduced_symbol_surjection
  - Langlands.RealCoveringGroups.exists_compactLieInduced_symbol_intertwiner
  - Langlands.RealCoveringGroups.exists_intertwining_lift_of_compactLieInduced_symbol
  - Langlands.RealCoveringGroups.exists_eq_center_smul_of_homogeneous_lifts
  - Langlands.RealCoveringGroups.exists_eq_center_smul_of_equivariant_homogeneous_lifts
  - Langlands.RealCoveringGroups.compactLieInduced_word_projection_sub_mem_previous
  - Langlands.RealCoveringGroups.compactLieInduced_symbol_symmetrization_projection
  - Langlands.RealCoveringGroups.exists_central_lift_of_invariant_induced_symbol
  - Langlands.RealCoveringGroups.symmetrization_lifts_induced_symbol
  - Langlands.RealCoveringGroups.exists_eq_center_smul_of_invariant_symbol_lifts
  - Langlands.RealCoveringGroups.exists_eq_center_smul_of_fixed_invariant_symbol_lifts
  - Langlands.RealCoveringGroups.existsUnique_symmetricPower_lift
  - Langlands.RealCoveringGroups.symmetricMultilinear_eq_zero_of_diagonal_integer_combinations
  - Langlands.RealCoveringGroups.span_symmetricPower_diagonal_of_integer_submodule
  - Langlands.RealCoveringGroups.exists_symmetricPower_dual_pairing
  - Langlands.RealCoveringGroups.exists_symmetricPower_diagonal_evaluation
  - Langlands.RealCoveringGroups.symmetricPower_diagonal_evaluation_comp
  - Langlands.RealCoveringGroups.exists_complexified_symbol_evaluation
  - Langlands.RealCoveringGroups.isCompl_baseChangeSubmodules
  - Langlands.RealCoveringGroups.isCompl_complexified_cartan_eigenspaces
  - Langlands.RealCoveringGroups.exists_symmetricPower_linearEquiv
  - Langlands.RealCoveringGroups.exists_invariant_tensor_of_equivariant_linearEquiv
  - Langlands.RealCoveringGroups.tensorContractLeft
  - Langlands.RealCoveringGroups.tensorContractLeft_tmul
  - Langlands.RealCoveringGroups.tensorContractLeft_covariant
  - Langlands.RealCoveringGroups.exists_invariant_tensor_of_scalar_contractions
  - Langlands.RealCoveringGroups.exists_jointActionAlgebra_surjection
  - Langlands.RealCoveringGroups.exists_jointAction_simpleQuotient
  - Langlands.RealCoveringGroups.exists_jointEquiv_of_central_generation
  - Langlands.RealCoveringGroups.exists_scalarFunction_of_pseudospherical_cartan_restriction
  - Langlands.RealCoveringGroups.cartanAntifixedAdjoint
  - Langlands.RealCoveringGroups.exists_invariant_symbol_of_pseudospherical_cartan_restriction
  - Langlands.RealCoveringGroups.injOn_linearMap_of_orbit_evaluations
  - Langlands.RealCoveringGroups.exists_invariant_lift_of_injOn_restriction
  - Langlands.RealCoveringGroups.cartanProjection_eq_on_compact_complement
  - Langlands.RealCoveringGroups.cartanProjection_intertwines_preserving_automorphism
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 5.5 and its following discussion, p. 718; Proposition 5.6,
      pp. 718-719
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
tags:
- unitary-shimura
- abptv
---

# Uniqueness of the pseudospherical constituent at fixed infinitesimal character

**Theorem.** Retain the original Borel and connected double cover of
[[result:5.5]]. Let $\widetilde\delta$ be a genuine pseudospherical
inducing type, $\mu(\widetilde\delta)$ its compact extension, and
$\nu$ a complex parameter on the split Cartan. Write $\chi_\nu$ for the
[[node:unitary_shimura.infinitesimal_character|infinitesimal character]]
of the normalized induction. Every irreducible genuine Harish-Chandra
module with infinitesimal character $\chi_\nu$ that contains
$\mu(\widetilde\delta)$ is isomorphic, for the compact and Lie algebra
actions, to the distinguished constituent $J(\widetilde\delta,\nu)$.

**Proof.** By [[result:5.5]], the distinguished constituent is an
irreducible genuine Harish-Chandra module containing
$\mu(\widetilde\delta)$. As a subquotient of the normalized principal
series, it has infinitesimal character $\chi_\nu$. The
[[lean:Langlands.RealCoveringGroups.exists_jointEquiv_of_covering_pseudospherical_harishChandra|fixed-character uniqueness theorem]]
identifies any two such modules. In that theorem the compact type has
irreducible restriction to the covering compact Cartan, as required here
by [[result:5.2]]. The geometric and root-family hypotheses for the
original cover are supplied in the proof of
[[lean:Langlands.RealCoveringGroups.exists_original_pseudospherical_class_bijections|the original class bijections]].
$\square$
