---
id: unitary_shimura.distinguished_factor
title: Uniqueness of the pseudospherical constituent at fixed infinitesimal character
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.harish_chandra_modules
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
- harish_chandra.simple_quotients
- harish_chandra.isotypic
- unitary_shimura.original_distinguished_constituent
- unitary_shimura.infinitesimal_character
- unitary_shimura.original_pseudospherical_central_character_bijection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedUniqueness
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedModule
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedAction
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedSmooth
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedPBW
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.SmoothSymmetricPower
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedSymbols
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedCentralGeneration
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedProjection
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedInvariantLifts
  - LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.EnvelopingSymmetrization
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerPolarization
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerPairing
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.ComplexifiedSymbolEvaluation
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedComplement
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.ScalarTensorSymbols
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalInvariantSymbols
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.InvariantSymbolRestriction
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanCompactProjection
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerAdjointFixed
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingSymbolRestriction
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CompactWeylRepresentatives
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedCompactWeyl
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CompactCartanSymbolLifting
  - LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.EnvelopingSymmetrizationEquivariance
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedCartanEigenspaceAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCompactSymbolLifting
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalCentralGeneration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalUniqueness
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointRepresentationClasses
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactOccurrenceBijection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalHarishChandraClasses
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.PrincipalSeriesHarishChandra
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCartanRecovery
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.DistinguishedOccurrenceClasses
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalClassBijections
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalClassBijections
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.HarishChandraCenter
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.IrreducibleHarishChandraCharacter
  declarations:
  - Langlands.RealCoveringGroups.compactLieInductionRelations
  - Langlands.RealCoveringGroups.compactLieInducedModule
  - Langlands.RealCoveringGroups.compactLieInducedGenerator
  - Langlands.RealCoveringGroups.compactLieInducedGenerator_intertwines
  - Langlands.RealCoveringGroups.compactLieInducedGenerator_balanced
  - Langlands.RealCoveringGroups.compactLieInducedGenerator_span
  - Langlands.RealCoveringGroups.existsUnique_compactLieInduced_lift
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
  - Langlands.RealCoveringGroups.IsHarishChandraModule.finite_end
  - Langlands.RealCoveringGroups.HasInfinitesimalCharacter.of_jointActionModule
  - Langlands.RealCoveringGroups.IsHarishChandraModule.exists_infinitesimalCharacter
  - Langlands.RealCoveringGroups.commute_compact_of_commute_differential
  - Langlands.RealCoveringGroups.exists_infinitesimalCharacter_of_simple_harishChandra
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
  - Langlands.RealCoveringGroups.distinguishedJointRepresentation
  - Langlands.RealCoveringGroups.IsGenuineHarishChandraJointConstituent
  - Langlands.RealCoveringGroups.normalized_distinguished_harishChandra_at_infinitesimalCharacter
  - Langlands.RealCoveringGroups.nonempty_equiv_inducingType_of_distinguishedJointRepresentation
  - Langlands.RealCoveringGroups.compact_occurrence_of_FDRep_iso
  - Langlands.RealCoveringGroups.exists_distinguishedOccurrence_class_equiv
  - Langlands.RealCoveringGroups.exists_covering_pseudospherical_family_with_surjectivity
  - Langlands.RealCoveringGroups.exists_covering_pseudospherical_class_bijections
  - Langlands.RealCoveringGroups.HasOriginalPseudosphericalClassBijections
  - Langlands.RealCoveringGroups.HasOriginalPseudosphericalClassBijectionsOnCartan
  - Langlands.RealCoveringGroups.injOn_symmetricPower_restriction_of_real_orbits
  - Langlands.RealCoveringGroups.exists_compact_representative_of_weylGroup
  - Langlands.RealCoveringGroups.exists_compact_representative_of_complexified_weylGroup
  - Langlands.RealCoveringGroups.exists_adjointInvariant_lift_of_compactCartan_restriction
  - Langlands.RealCoveringGroups.enveloping_symmetrization_intertwines
  - Langlands.RealCoveringGroups.exists_compactLieInduced_symbol_surjection
  - Langlands.RealCoveringGroups.exists_compactLieInduced_symbol_intertwiner
  - Langlands.RealCoveringGroups.exists_intertwining_lift_of_compactLieInduced_symbol
  - Langlands.RealCoveringGroups.exists_eq_center_smul_of_equivariant_homogeneous_lifts
  - Langlands.RealCoveringGroups.compactLieInduced_word_projection_sub_mem_previous
  - Langlands.RealCoveringGroups.compactLieInduced_symbol_symmetrization_projection
  - Langlands.RealCoveringGroups.symmetrization_lifts_induced_symbol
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
  - Langlands.RealCoveringGroups.exists_scalarFunction_of_pseudospherical_cartan_restriction
  - Langlands.RealCoveringGroups.cartanAntifixedAdjoint
  - Langlands.RealCoveringGroups.exists_invariant_symbol_of_pseudospherical_cartan_restriction
  - Langlands.RealCoveringGroups.injOn_linearMap_of_orbit_evaluations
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

**Lemma.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair and $`V`$ a simple
[[node:unitary_shimura.harish_chandra_modules|Harish-Chandra module]].
Then every $`(\mathfrak g,K)`$-endomorphism of $`V`$ is scalar. If the action
of the centre $`Z`$ of $`U(\mathfrak g)`$ commutes with $`K`$, then $`V`$ has an
infinitesimal character. The commutation hypothesis holds when $`K`$ has
a connected compact real form.

**Proof.** Choose a nonzero
[[node:harish_chandra.isotypic|isotypic component]] $`V[\tau]`$ and
a nonzero vector $`v\in V[\tau]`$. Every joint endomorphism preserves
this component, since it takes a simple $`K`$-submodule to zero or to
an isomorphic submodule. Evaluation at $`v`$ gives a linear map

$$
\mathrm{End}_{(\mathfrak g,K)}(V)\longrightarrow V[\tau],
\qquad f\longmapsto f(v).
$$

This map is injective since nonzero joint endomorphisms of a simple
module are invertible. The component is finite dimensional by admissibility.
The division algebra on the left is therefore $`\mathbb C`$, since every
element satisfies a polynomial which splits over $`\mathbb C`$. If $`Z`$
commutes with $`K`$, its action thus defines a homomorphism of complex
algebras $`Z\to\mathbb C`$.

Suppose that $`C`$ is a connected compact real form. Every $`z\in Z`$ commutes
with the infinitesimal action of $`\mathrm{Lie}(C)`$. For $`v\in V`$,
take the finite-dimensional $`C`$-span $`W`$ of $`v`$ and $`zv`$. The subspace
$`\lbrace(x,y)\in W\oplus W:y=zx\rbrace`$ is stable under $`\mathrm{Lie}(C)`$
by [[node:unitary_shimura.harish_chandra_modules|differentiation on a compact type]]
applied to the two projections $`W\oplus W\to V`$. Hence it is stable under
$`C`$ by connectedness. Thus $`z(cv)=c(zv)`$ for every
$`c\in C`$. The two sides have regular matrix coefficients on $`K`$, so
Zariski density extends this identity to $`K`$. $`\square`$

**Lemma.** Let $`V`$ be a complex vector space with a $`K`$-action $`\rho`$
and a Lie algebra action $`\sigma`$ of $`\mathfrak g`$. Let $`A`$ be the
[[node:unitary_shimura.joint_action_algebra|algebra generated by both actions]].
If $`\sigma`$ has infinitesimal character $`\chi`$, then every left $`A`$-module
has infinitesimal character $`\chi`$ for the induced Lie action.

**Proof.** Let $`\psi:U(\mathfrak g)\to A`$ extend $`\sigma`$. For every
$`z\in Z(U(\mathfrak g))`$, the operators $`\psi(z)`$ and $`\chi(z)1_A`$ agree
on $`V`$. Since $`A`$ is a subalgebra of $`\mathrm{End}_{\mathbb C}(V)`$,
the equality holds in $`A`$. It therefore holds on every $`A`$-module,
in particular on every subquotient of $`V`$. $`\square`$

**Theorem.** Retain the original Borel and connected double cover of
[[result:5.5]]. Fix a complexification of the compact pair. Denote by
$`C`$ the compact covering group, by $`K`$ its complexification and by
$`r:C\hookrightarrow K`$ the inclusion. Let $`\widetilde\delta`$ be a genuine pseudospherical
inducing type, $`\mu(\widetilde\delta)`$ its compact extension, and
$`\nu`$ a complex parameter on the split Cartan. Write $`\chi_\nu`$ for the
[[node:unitary_shimura.infinitesimal_character|infinitesimal character]]
of the normalized induction. Every irreducible genuine Harish-Chandra
module with infinitesimal character $`\chi_\nu`$ that contains
$`\mu(\widetilde\delta)`$ is isomorphic, for the rational $`K`$-action and the Lie algebra
action, to the distinguished constituent $`J(\widetilde\delta,\nu)`$.

**Proof.** By [[result:5.5]], the distinguished constituent is an
irreducible genuine Harish-Chandra module containing
$`\mu(\widetilde\delta)`$. As a subquotient of the normalized principal
series, it has infinitesimal character $`\chi_\nu`$. The
[[lean:Langlands.RealCoveringGroups.exists_jointEquiv_of_covering_pseudospherical_harishChandra|fixed-character uniqueness theorem]]
identifies any two such modules. Indeed, the two copies of the type
define joint surjections from the module induced from the compact Lie
algebra. In that module each intertwiner out of the type is a central
multiple of the inducing map. Under either surjection this multiple
acts by the same scalar, obtained by applying $`\chi_\nu`$ to the
central element. The [[node:harish_chandra.simple_quotients|theorem on simple quotients]]
therefore applies. In particular, an isomorphism intertwining
the actions of $`C`$ intertwines the rational actions of $`K`$, since the two
sides of the intertwining identity have regular coefficients agreeing on
the Zariski dense subgroup $`r(C)`$. In that theorem the compact type has
irreducible restriction to the covering compact Cartan, as required here
by [[result:5.2]]. The geometric and root-family hypotheses for the
original cover are supplied in the proof of
[[lean:Langlands.RealCoveringGroups.exists_original_pseudospherical_class_bijections|the original class bijections]].
$`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/distinguished_factor.md) includes supplementary proofs for this entry.
