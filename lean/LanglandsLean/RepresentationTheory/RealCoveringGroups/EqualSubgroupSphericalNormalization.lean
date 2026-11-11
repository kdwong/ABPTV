import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalNormalizationComplementarySeries

/-!
# Normalization on the two original equal subgroup expressions

The original subgroup equalities identify the domains without changing
either original normalized family. The existing normalization theorem
then applies to their actual logarithms and original coordinate map.

`Multiplicative A` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped Classical ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance equalSubgroupSphericalNormalizationRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original normalization theorem for the two original inverse-
image subgroup expressions, identified by their proved equalities.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem sphericalComplementarySeries_eq_of_equal_subgroups_and_logarithms
    {EE HE E A₁ A₂ M₁ M₂ : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [FiniteDimensional ℝ EE] [TopologicalSpace HE]
    (I : ModelWithCorners ℝ EE HE)
    [Group E] [TopologicalSpace E] [ChartedSpace HE E] [LieGroup I ∞ E]
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [Group M₁] [Group M₂]
    (B₁ B₂ K₁ K₂ : Subgroup E) (hB : B₁ = B₂) (hK : K₁ = K₂)
    (m₁ : B₁ →* M₁) (m₂ : B₂ →* M₂)
    (log₁ : B₁ →* Multiplicative A₁) (log₂ : B₂ →* Multiplicative A₂)
    (F : A₂ ≃ₗ[ℝ] A₁)
    (hlog : ∀ b : B₁,
      F (log₂ ((MulEquiv.subgroupCongr hB) b)).toAdd = (log₁ b).toAdd)
    (roots₁ : Finset (A₁ →ₗ[ℝ] ℝ)) (roots₂ : Finset (A₂ →ₗ[ℝ] ℝ))
    (hroots : roots₂ = roots₁.image (fun α ↦ α.comp F.toLinearMap)) :
    let P := fun ν : A₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B₁ K₁ m₁ log₁
      (Representation.trivial ℂ M₁ ℂ) roots₁ ν
    let Q := fun η : A₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B₂ K₂ m₂ log₂
      (Representation.trivial ℂ M₂ ℂ) roots₂ η
    let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
      fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
    let : ∀ η, AddCommGroup (Q η).toSubmodule :=
      fun η ↦ Submodule.addCommGroup (R := ℂ) (Q η).toSubmodule
    (∀ ν, HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K₁ ℂ)
      (P ν).toRepresentation (normalizedPrincipalSeriesLieAction I B₁ K₁ m₁ log₁
        (Representation.trivial ℂ M₁ ℂ) roots₁ ν)) →
    (∀ η, HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K₂ ℂ)
      (Q η).toRepresentation (normalizedPrincipalSeriesLieAction I B₂ K₂ m₂ log₂
        (Representation.trivial ℂ M₂ ℂ) roots₂ η)) ∧
    distinguishedComplementarySeries (Representation.trivial ℂ K₁ ℂ)
        (fun ν ↦ (P ν).toRepresentation)
        (fun ν ↦ normalizedPrincipalSeriesLieAction I B₁ K₁ m₁ log₁
          (Representation.trivial ℂ M₁ ℂ) roots₁ ν) =
      (fun ν : A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
        distinguishedComplementarySeries (Representation.trivial ℂ K₂ ℂ)
          (fun η ↦ (Q η).toRepresentation)
          (fun η ↦ normalizedPrincipalSeriesLieAction I B₂ K₂ m₂ log₂
            (Representation.trivial ℂ M₂ ℂ) roots₂ η) := by
  subst B₂
  subst K₂
  subst roots₂
  dsimp only
  intro hD
  have hlog' (b : B₁) : F (log₂ b).toAdd = (log₁ b).toAdd := hlog b
  exact sphericalComplementarySeries_preimage_eq_of_equal_logarithms
    I B₁ K₁ m₁ m₂ log₁ log₂ F hlog' roots₁ hD

end Langlands.RealCoveringGroups
