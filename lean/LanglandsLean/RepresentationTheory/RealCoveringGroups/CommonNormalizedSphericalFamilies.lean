import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCartanNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalNormalizationComplementarySeries

/-!
# Literal complementary-series equality from the common normalizations

Both original covering comparisons have the same actual common group,
Borel, compact subgroup and Cartan. Their original retractions remain
distinct. The actual logarithm and root identities compare their literal
spherical families, original distinguished constituents and real forms.

`Multiplicative A` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The two original normalized covering families give equality of the
literal original complementary-series sets under the exact dual Cartan
transition, retaining both original finite retractions and all original
joint action algebras and distinguished constituent quotients.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem distinguishedComplementarySeries_eq_of_common_spherical_normalizations
    {EE HE E A₀ A₁ A₂ M₁ M₂ K₁ K₂ L₁ L₂ : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [FiniteDimensional ℝ EE] [TopologicalSpace HE]
    (I : ModelWithCorners ℝ EE HE)
    [Group E] [TopologicalSpace E] [ChartedSpace HE E] [LieGroup I ∞ E]
    [AddCommGroup A₀] [Module ℝ A₀]
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [Group M₁] [Group M₂] [Group K₁] [Group K₂]
    [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
    {W₁ : (A₁ →ₗ[ℝ] ℂ) → Type*} {W₂ : (A₂ →ₗ[ℝ] ℂ) → Type*}
    [∀ ν, AddCommGroup (W₁ ν)] [∀ ν, Module ℂ (W₁ ν)]
    [∀ ν, AddCommGroup (W₂ ν)] [∀ ν, Module ℂ (W₂ ν)]
    (ρ₁ : ∀ ν, Representation ℂ K₁ (W₁ ν))
    (d₁ : ∀ ν, (ℂ ⊗[ℝ] L₁) →ₗ⁅ℂ⁆ Module.End ℂ (W₁ ν))
    (ρ₂ : ∀ ν, Representation ℂ K₂ (W₂ ν))
    (d₂ : ∀ ν, (ℂ ⊗[ℝ] L₂) →ₗ⁅ℂ⁆ Module.End ℂ (W₂ ν))
    (B K : Subgroup E) (m₁ : B →* M₁) (m₂ : B →* M₂)
    (log₁ log₂ : B →* Multiplicative A₀)
    (A₁map : A₀ ≃ₗ[ℝ] A₁) (A₂map : A₀ ≃ₗ[ℝ] A₂)
    (roots₁ : Finset (A₁ →ₗ[ℝ] ℝ)) (roots₂ : Finset (A₂ →ₗ[ℝ] ℝ))
    (hlog : log₁ = log₂)
    (hroots : roots₂ = roots₁.image
      (fun α ↦ α.comp (A₂map.symm.trans A₁map).toLinearMap)) :
    let rootsHat₁ := roots₁.image (fun α ↦ α.comp A₁map.toLinearMap)
    let rootsHat₂ := roots₂.image (fun α ↦ α.comp A₂map.toLinearMap)
    let P := fun η : A₀ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m₁ log₁
      (Representation.trivial ℂ M₁ ℂ) rootsHat₁ η
    let Q := fun η : A₀ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m₂ log₂
      (Representation.trivial ℂ M₂ ℂ) rootsHat₂ η
    let : ∀ η, AddCommGroup (P η).toSubmodule :=
      fun η ↦ Submodule.addCommGroup (R := ℂ) (P η).toSubmodule
    let : ∀ η, AddCommGroup (Q η).toSubmodule :=
      fun η ↦ Submodule.addCommGroup (R := ℂ) (Q η).toSubmodule
    let dP := fun η ↦ normalizedPrincipalSeriesLieAction I B K m₁ log₁
      (Representation.trivial ℂ M₁ ℂ) rootsHat₁ η
    let dQ := fun η ↦ normalizedPrincipalSeriesLieAction I B K m₂ log₂
      (Representation.trivial ℂ M₂ ℂ) rootsHat₂ η
    (∀ η, HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
      (P η).toRepresentation (dP η)) →
    distinguishedComplementarySeries (Representation.trivial ℂ K₁ ℂ) ρ₁ d₁ =
      (fun ν : A₁ →ₗ[ℝ] ℂ ↦ ν.comp A₁map.toLinearMap) ⁻¹'
        distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
          (fun η ↦ (P η).toRepresentation) dP →
    distinguishedComplementarySeries (Representation.trivial ℂ K₂ ℂ) ρ₂ d₂ =
      (fun ν : A₂ →ₗ[ℝ] ℂ ↦ ν.comp A₂map.toLinearMap) ⁻¹'
        distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
          (fun η ↦ (Q η).toRepresentation) dQ →
    (∀ η, HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
      (Q η).toRepresentation (dQ η)) ∧
    distinguishedComplementarySeries (Representation.trivial ℂ K₁ ℂ) ρ₁ d₁ =
      (fun ν : A₁ →ₗ[ℝ] ℂ ↦ ν.comp (A₂map.symm.trans A₁map).toLinearMap) ⁻¹'
        distinguishedComplementarySeries (Representation.trivial ℂ K₂ ℂ) ρ₂ d₂ := by
  dsimp only
  let rootsHat₁ := roots₁.image (fun α ↦ α.comp A₁map.toLinearMap)
  let rootsHat₂ := roots₂.image (fun α ↦ α.comp A₂map.toLinearMap)
  have hhat : rootsHat₂ = rootsHat₁ :=
    commonCartan_positiveRoot_images_eq A₁map A₂map roots₁ roots₂ hroots
  intro hD hcover₁ hcover₂
  have hlogpoint (b : B) :
      (LinearEquiv.refl ℝ A₀) (log₂ b).toAdd = (log₁ b).toAdd := by
    rw [hlog]
    rfl
  obtain ⟨hDQ, hnorm⟩ := sphericalComplementarySeries_preimage_eq_of_equal_logarithms
    I B K m₁ m₂ log₁ log₂ (LinearEquiv.refl ℝ A₀) hlogpoint rootsHat₁ hD
  have hrootId : rootsHat₁.image
      (fun α ↦ α.comp (LinearEquiv.refl ℝ A₀).toLinearMap) = rootsHat₁ := by
    simpa only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id] using
      (Finset.image_id rootsHat₁)
  have hparamId : (fun ν : A₀ →ₗ[ℝ] ℂ ↦
      ν.comp (LinearEquiv.refl ℝ A₀).toLinearMap) = id := by
    funext ν
    ext X
    rfl
  rw [hrootId] at hDQ hnorm
  rw [hparamId, Set.preimage_id] at hnorm
  refine ⟨?_, ?_⟩
  · simpa only [← hhat] using hDQ
  · ext ν
    let η := ν.comp (A₂map.symm.trans A₁map).toLinearMap
    have hparameter : η.comp A₂map.toLinearMap = ν.comp A₁map.toLinearMap := by
      ext X
      exact congrArg (fun Y ↦ ν (A₁map Y)) (A₂map.symm_apply_apply X)
    rw [hcover₁, hcover₂]
    change ν.comp A₁map.toLinearMap ∈ _ ↔ η.comp A₂map.toLinearMap ∈ _
    rw [hparameter]
    simpa only [← hhat] using
      (Set.ext_iff.mp hnorm (ν.comp A₁map.toLinearMap))

end Langlands.RealCoveringGroups
