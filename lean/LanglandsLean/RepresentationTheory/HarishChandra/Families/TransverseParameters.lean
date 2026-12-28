import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Generic sets on every transverse line -/

noncomputable section

namespace Langlands.HarishChandra

/-- An arbitrary nonzero wall coordinate suffices.

Blueprint: harish_chandra.transverse_parameters
-/
theorem generic_transverse {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
    {L : Module.Dual ℂ Ω} {S : Set Ω} {v : Ω} (hv : L v ≠ 0)
    (h : ∀ w, L w = 1 → IsGenericAlong w S) : IsGenericAlong v S := by
  have hg := h ((L v)⁻¹ • v) (by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv])
  intro x
  refine ((hg x).image (fun t : ℂ ↦ t * (L v)⁻¹)).mono ?_
  intro z hz
  refine ⟨z * L v,?_,?_⟩
  · change x + (z * L v) • ((L v)⁻¹ • v) ∉ S
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hv,mul_one]
    exact hz
  change (z * L v) * (L v)⁻¹ = z
  rw [mul_assoc,mul_inv_cancel₀ hv,mul_one]

end Langlands.HarishChandra
