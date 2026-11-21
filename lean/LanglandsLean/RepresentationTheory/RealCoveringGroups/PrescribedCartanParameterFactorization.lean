import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleReflectionWordInvariance
import Mathlib.Tactic

/-!
# The exact originally prescribed Cartan parameter map

The inverse of the positive-compatible corrected Cartan map factors
as the inverse target correction followed by the originally prescribed
inverse Cartan map. Invariance under that exact target factor removes
the correction from the literal preimage equality.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Remove the target correction from the complementary-series equality
using the exact coordinate inverse factorization. The resulting map is
the originally prescribed Cartan map itself.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem prescribed_cartan_parameter_preimage_eq_of_target_invariance
    {V₁ V₂ A₁ A₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    (c₁ : V₁ ≃ₗ[ℝ] A₁) (c₂ : V₂ ≃ₗ[ℝ] A₂)
    (f₀ : V₁ ≃ₗ[ℝ] V₂) (w : V₂ ≃ₗ[ℝ] V₂)
    (C₁ : Set (A₁ →ₗ[ℝ] ℂ)) (C₂ : Set (A₂ →ₗ[ℝ] ℂ))
    (hinvariant : ∀ ν : A₂ →ₗ[ℝ] ℂ,
      ν ∈ C₂ ↔ ν.comp (c₂.symm.trans (w.trans c₂)).symm.toLinearMap ∈ C₂)
    (hcorrected : C₁ =
      (fun ν : A₁ →ₗ[ℝ] ℂ ↦ ν.comp
        (c₂.symm.trans ((f₀.trans w).symm.trans c₁)).toLinearMap) ⁻¹' C₂) :
    C₁ = (fun ν : A₁ →ₗ[ℝ] ℂ ↦
      ν.comp (c₂.symm.trans (f₀.symm.trans c₁)).toLinearMap) ⁻¹' C₂ := by
  let F₀ := c₂.symm.trans (f₀.symm.trans c₁)
  let Fpos := c₂.symm.trans ((f₀.trans w).symm.trans c₁)
  let W := c₂.symm.trans (w.trans c₂)
  have hfactor : Fpos.toLinearMap = F₀.toLinearMap.comp W.symm.toLinearMap := by
    ext X
    change c₁ (f₀.symm (w.symm (c₂.symm X))) =
      c₁ (f₀.symm (c₂.symm (c₂ (w.symm (c₂.symm X)))))
    rw [c₂.symm_apply_apply]
  rw [hcorrected]
  ext ν
  change ν.comp Fpos.toLinearMap ∈ C₂ ↔ ν.comp F₀.toLinearMap ∈ C₂
  rw [hfactor, ← LinearMap.comp_assoc]
  exact (hinvariant (ν.comp F₀.toLinearMap)).symm

/-- Equality under the prescribed complementary-series parameter map
is determined by values on the target basis and its matched source
vectors. The matching is expressed in the Cartan tangent spaces.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem prescribed_cartan_parameter_eq_iff_of_tangent_basis
    {ι V₁ V₂ A₁ A₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    (c₁ : V₁ ≃ₗ[ℝ] A₁) (c₂ : V₂ ≃ₗ[ℝ] A₂) (f₀ : V₁ ≃ₗ[ℝ] V₂)
    (b : Module.Basis ι ℝ A₂) (v : ι → A₁)
    (h : ∀ i, f₀ (c₁.symm (v i)) = c₂.symm (b i))
    (ν₁ : A₁ →ₗ[ℝ] ℂ) (ν₂ : A₂ →ₗ[ℝ] ℂ) :
    ν₁.comp (c₂.symm.trans (f₀.symm.trans c₁)).toLinearMap = ν₂ ↔
      ∀ i, ν₁ (v i) = ν₂ (b i) := by
  let F := c₂.symm.trans (f₀.symm.trans c₁)
  have hF (i : ι) : F (b i) = v i := by
    change c₁ (f₀.symm (c₂.symm (b i))) = v i
    rw [← h i, f₀.symm_apply_apply, c₁.apply_symm_apply]
  change ν₁.comp F.toLinearMap = ν₂ ↔ _
  constructor
  · intro he i
    have hv := DFunLike.congr_fun he (b i)
    change ν₁ (F (b i)) = ν₂ (b i) at hv
    simpa only [hF] using hv
  · intro he
    apply b.ext
    intro i
    change ν₁ (F (b i)) = ν₂ (b i)
    rw [hF]
    exact he i

end Langlands.RealCoveringGroups
