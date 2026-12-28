import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealLinearSum
import Mathlib.LinearAlgebra.Span.Basic

/-! # Real vectors spanning a family of real weight spaces -/

noncomputable section

namespace Langlands.HarishChandra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A family closed under taking real and imaginary components is spanned by its fixed vectors.

Blueprint: harish_chandra.real_spanning_vectors
-/
theorem real_spanning_vectors (σ : V →ₗ⋆[ℂ] V) (hσ : Function.Involutive σ)
    (T : Set V) (ht : ∀ v ∈ T, v + σ v ∈ T ∧ Complex.I • (v - σ v) ∈ T) :
    Submodule.span ℂ {v ∈ T | σ v = v} = Submodule.span ℂ T := by
  refine le_antisymm (Submodule.span_mono fun _ h ↦ h.1) (Submodule.span_le.mpr ?_)
  intro v hv
  let W := Submodule.span ℂ {v ∈ T | σ v = v}
  have hx : v + σ v ∈ W := Submodule.subset_span
    ⟨(ht v hv).1,by rw [map_add,hσ,add_comm]⟩
  have hy : Complex.I • (v - σ v) ∈ W := Submodule.subset_span
    ⟨(ht v hv).2,by rw [map_smulₛₗ,map_sub,hσ,Complex.conj_I,neg_smul,← smul_neg,neg_sub]⟩
  have he := W.smul_mem (2 : ℂ)⁻¹ (W.sub_mem hx (W.smul_mem Complex.I hy))
  rw [smul_smul,Complex.I_mul_I,neg_smul,one_smul,sub_neg_eq_add,
    add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ two_ne_zero] at he
  exact he

end Langlands.HarishChandra
