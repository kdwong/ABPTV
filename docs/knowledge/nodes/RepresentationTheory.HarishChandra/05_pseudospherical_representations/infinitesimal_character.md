---
id: unitary_shimura.infinitesimal_character
title: Infinitesimal character of a complex Lie-algebra module
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.harish_chandra_modules
- unitary_shimura.compact_cover_connectedness
- unitary_shimura.differentiated_induction
- unitary_shimura.finite_representation_irreducibility
- unitary_shimura.smooth_induced_compact_action
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacters
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerBilinearForm
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingProjection
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerTraceTensor
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HomogeneousRestrictionFromWeightSums
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaPBWWeights
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaSingularVectors
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.NegativeRootPBWBasis
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaHighestQuotient
  - LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.EnvelopingLocalNilpotence
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.LocallyNilpotentWeightReflection
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.WeylWeightSet
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaSimpleRootNilpotence
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.FiniteVermaQuotient
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.NilpotentConjugation
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.WeylWeightMultiplicity
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanWeightBasis
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanDominance
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.FiniteVermaWeightBasis
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.DominantVermaQuotient
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingWeyl
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HomogeneousRestrictionHighestWeights
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HomogeneousChevalleyLifting
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexifiedRootEquiv
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.OriginalCartanRootComparison
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.OriginalCartanWeyl
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.OriginalNormalizedParameterOrbit
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacterLieEquiv
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingFamilyCharacter
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.OppositeWeightWordBound
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.OppositeComplexChamber
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.OppositeHarishChandraWeyl
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.OppositeHarishChandraReflection
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.CentralEvaluationPropagation
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HarishChandraProjection
  declarations:
  - Langlands.RealCoveringGroups.HasInfinitesimalCharacter
  - Langlands.RealCoveringGroups.HasInfinitesimalCharacter.of_surjective
  - Langlands.RealCoveringGroups.HasInfinitesimalCharacter.of_injective
  - Langlands.RealCoveringGroups.centralElement_smoothFiniteCoinduced_eq_scalar_of_identity_evaluation
  - Langlands.RealCoveringGroups.exists_symmetricPower_perfect_pairing
  - Langlands.RealCoveringGroups.symmetricPower_perfect_pairing_skew
  - Langlands.RealCoveringGroups.symmetricPower_pairing_projection
  - Langlands.RealCoveringGroups.symmetricPower_pairing_diagonal
  - Langlands.RealCoveringGroups.symmetricPower_dual_eq_of_diagonal
  - Langlands.RealCoveringGroups.killingForm_restrict_cartan_nondegenerate
  - Langlands.RealCoveringGroups.killingForm_cartan_projection_adjoint
  - Langlands.RealCoveringGroups.exists_killingForm_cartan_projection
  - Langlands.RealCoveringGroups.envelopingCenterMapOfLieEquiv
  - Langlands.RealCoveringGroups.HasInfinitesimalCharacter.comp_lieEquiv
  - Langlands.RealCoveringGroups.exists_covering_inducingFamily_character
  - Langlands.RealCoveringGroups.exists_invariant_symmetricPower_trace_tensor
  - Langlands.RealCoveringGroups.exists_invariant_symmetricPower_trace_tensor_of_weight_basis
  - Langlands.RealCoveringGroups.mem_span_symmetricPower_average_diagonal
  - Langlands.RealCoveringGroups.mem_orbitSum_of_triangular_weight_sums
  - Langlands.RealCoveringGroups.exists_symmetricPower_invariant_lift_of_triangular_weight_sums
  - Langlands.RealCoveringGroups.enveloping_word_smul_eigenvalue
  - Langlands.RealCoveringGroups.exists_weight_basis_of_lie_induction_from_character
  - Langlands.RealCoveringGroups.span_lieInduced_quotient_root_words
  - Langlands.RealCoveringGroups.exists_nonnegativeRootSubalgebra_inducing_action
  - Langlands.RealCoveringGroups.enveloping_pow_smul_singular_of_rankOne
  - Langlands.RealCoveringGroups.exists_simpleRoot_singular_weight
  - Langlands.RealCoveringGroups.exists_negativeRootSubalgebra_weight_basis
  - Langlands.RealCoveringGroups.exists_root_of_nonzero_root_eigenvector
  - Langlands.RealCoveringGroups.exists_highest_coordinate_on_lieInduced_quotient_of_borel_lines
  - Langlands.RealCoveringGroups.exists_enveloping_pow_smul_eq_zero_of_ad_nilpotent
  - Langlands.RealCoveringGroups.lieInduced_quotient_span_singleton
  - Langlands.RealCoveringGroups.exists_enveloping_pow_smul_eq_zero_on_lieInduced_quotient
  - Langlands.RealCoveringGroups.exists_reflected_weight_of_locallyNilpotent_root_operators
  - Langlands.RealCoveringGroups.exists_weyl_weight_of_locallyNilpotent_simple_root_spaces
  - Langlands.RealCoveringGroups.exists_pow_zero_for_root_spaces_on_lieInduced_quotient
  - Langlands.RealCoveringGroups.moduleFinite_lieInduced_quotient_of_simple_root_powers
  - Langlands.RealCoveringGroups.nilpotent_exp_inner_eq_conjugation
  - Langlands.RealCoveringGroups.nilpotent_exp_conjugation_of_inner_cube_zero
  - Langlands.RealCoveringGroups.exists_unit_conjugating_rankOne
  - Langlands.RealCoveringGroups.exists_linearEquiv_reflecting_cartan_action
  - Langlands.RealCoveringGroups.finrank_weightSpace_weyl_invariant
  - Langlands.RealCoveringGroups.exists_basis_subfamily_of_finite_of_span_eq_top
  - Langlands.RealCoveringGroups.finrank_weightSpace_eq_card_basis_fiber
  - Langlands.RealCoveringGroups.exists_cartan_weight_basis_index_of_nonzero_weight_vector
  - Langlands.RealCoveringGroups.exists_perm_of_cartan_weight_basis_weyl
  - Langlands.RealCoveringGroups.integralCartanWeights
  - Langlands.RealCoveringGroups.root_mem_integralCartanWeights
  - Langlands.RealCoveringGroups.simple_coroot_dualBasis_mem_integralCartanWeights
  - Langlands.RealCoveringGroups.weyl_mem_integralCartanWeights
  - Langlands.RealCoveringGroups.exists_weyl_dominant_of_integralCartanWeight
  - Langlands.RealCoveringGroups.exists_height_for_dominantCartanWeights
  - Langlands.RealCoveringGroups.exists_finite_verma_quotient_weight_basis
  - Langlands.RealCoveringGroups.exists_nonzero_finite_verma_quotient_of_dominant_weight
  - Langlands.RealCoveringGroups.cartanKilling_toDual_coweightEquiv_inv
  - Langlands.RealCoveringGroups.homogeneous_chevalley_restriction
  - Langlands.RealCoveringGroups.opposite_harishChandra_surjective
  - Langlands.RealCoveringGroups.exists_rootEquiv_complexifiedSplitCartan
  - Langlands.RealCoveringGroups.coroot_comap_lieEquiv_of_root_values
  - Langlands.RealCoveringGroups.intrinsic_halfSum_eq_normalized_halfSum_on_real_cartan
  - Langlands.RealCoveringGroups.realTensorCartanInclusion
  - Langlands.RealCoveringGroups.realTensorCartanInclusion_coe
  - Langlands.RealCoveringGroups.complexifiedCartanParameterRestriction
  - Langlands.RealCoveringGroups.complexifiedCartanParameterRestriction_injective
  - Langlands.RealCoveringGroups.complexifiedCartanWeylOrbit_iff_originalParameterWeylOrbit
  - Langlands.RealCoveringGroups.original_normalized_infinitesimalCharacters_eq_iff_weylOrbit
  - Langlands.RealCoveringGroups.moduleFinite_of_spanning_weight_words_of_opposite_bound
  - Langlands.RealCoveringGroups.exists_weylGroup_negative_on_positive
  - Langlands.RealCoveringGroups.exists_complex_rootBase_of_real_functional
  - Langlands.RealCoveringGroups.exists_cartan_element_for_dominant_integral_height
  - Langlands.RealCoveringGroups.exists_complexCartan_weyl_opposite
  - Langlands.RealCoveringGroups.exists_lieCharacter_of_cartan_sup_positive
  - Langlands.RealCoveringGroups.exists_rankOne_data_of_positive_simple_root
  - Langlands.RealCoveringGroups.existsUnique_opposite_harishChandra_projection
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Discussion following Definition 5.5, p. 718; Proposition 5.6, pp. 718-719
verification:
  definition: accepted
  alignment: aligned
---

# Infinitesimal character of a complex Lie-algebra module

**Definition.** Let $`\mathfrak g`$ be a complex Lie algebra and $`V`$ a
$`\mathfrak g`$-module. Write $`U(\mathfrak g)`$ for the universal enveloping
algebra and $`Z(U(\mathfrak g))`$ for its centre. An infinitesimal character
of $`V`$ is a $`\mathbb C`$-algebra homomorphism
$`\chi:Z(U(\mathfrak g))\to\mathbb C`$ such that $`zv=\chi(z)v`$ for every
$`z\in Z(U(\mathfrak g))`$ and every $`v\in V`$.

**Lemma.** Every submodule and every quotient of a module with
infinitesimal character $`\chi`$ has infinitesimal character $`\chi`$.

**Proof.** The inclusion of a submodule and the projection to a quotient
intertwine the $`U(\mathfrak g)`$-actions. Injectivity of the inclusion and
surjectivity of the projection give the scalar identity on the respective
modules. The same argument applies to a subquotient for the joint compact
and Lie algebra actions. $`\square`$

## The normalized principal series

**Lemma.** Let $`P`$ be the smooth compact-finite induced space for a
connected compact group $`K`$, and suppose the inducing subgroup and $`K`$
multiply onto the ambient group. Let $`A`$ be a ring acting on $`P`$ by
complex-linear operators, and suppose the differentiated action of $`K`$
is induced by elements of $`A`$. Let $`z`$ be central in $`A`$. If evaluating
$`zf`$ at the identity gives $`c f(1)`$ for every $`f\in P`$, then $`zf=cf`$
on $`P`$.

**Proof.** Fix $`f\in P`$ and put $`v=zf-cf`$. On a finite-dimensional
$`K`$-invariant subspace containing $`v`$, intersect the kernels of the
linear maps $`w\mapsto(aw)(1)`$ for $`a\in A`$. Centrality of $`z`$ and the
identity evaluation hypothesis imply that $`v`$ lies in this intersection.
The differentiated action of $`K`$ preserves the intersection by the
multiplication law in $`A`$. Connectedness implies that the intersection
is invariant under $`K`$. In particular $`v`$ vanishes on $`K`$. The inducing
covariance and the product decomposition now give $`v=0`$. $`\square`$

Use the split Cartan and positive roots of the original normalized
principal series of [[result:5.5]]. Write $`\rho`$ for the half-sum of those
positive roots. Write $`p_{\mathrm{opp}}`$ for the restriction of the
opposite Harish–Chandra projection to $`Z(U(\mathfrak g))`$. Then
the series at parameter $`\nu`$ and its distinguished constituent have
infinitesimal character

$$
\chi_\nu=\mathrm{ev}_{\nu+\rho}\circ p_{\mathrm{opp}}.
$$

Here $`\mathrm{ev}_{\nu+\rho}`$ is the algebra homomorphism induced by
the linear functional $`\nu+\rho`$ on the abelian Cartan Lie algebra.

The [scalar-action theorem](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalGeometricInfinitesimalCharacter.lean#L221)
proves the formula with the prescribed compatible split torus and Borel.
The geometric construction in the proof of [[result:5.6]] supplies those
data. The [[lean:Langlands.RealCoveringGroups.homogeneous_chevalley_restriction|homogeneous restriction theorem]]
gives the invariant lifts used to prove
[[lean:Langlands.RealCoveringGroups.opposite_harishChandra_surjective|surjectivity of the shifted opposite projection onto the Weyl invariants]].
Consequently the
[[lean:Langlands.RealCoveringGroups.original_normalized_infinitesimalCharacters_eq_iff_weylOrbit|normalized parameter comparison]]
gives $`\chi_\nu=\chi_{\nu'}`$ precisely when $`\nu`$ and $`\nu'`$ belong to the
same Weyl orbit.

The earlier Lean edition contains supporting arguments in [`OriginalGeometricInfinitesimalCharacter.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalGeometricInfinitesimalCharacter.lean#L221).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/VermaHighestQuotient.lean#L140) includes supplementary proofs for this entry.
