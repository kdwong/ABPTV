import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealLinearSum
import Mathlib.LinearAlgebra.Span.Basic

/-! # Real points of the complex span of real vectors -/

open scoped ComplexConjugate

namespace Langlands.HarishChandra

/-- Taking real parts recovers a direction over the real numbers.

Blueprint: harish_chandra.fixed_complex_span
-/
theorem fixed_complex_span {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]
    {f : E →ₗ[ℝ] V} {σ : V →ₗ⋆[ℂ] V} (hf : ∀ x, σ (f x) = f x)
    {v : V} (hv : v ∈ Submodule.span ℂ (Set.range f)) (h : σ v = v) : ∃ x, v = f x := by
  have he : ∀ c : ℂ, ∃ w, c • v + σ (c • v) = f w := by
    clear h
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x,rfl⟩ := hu
      intro c
      refine ⟨(2 * c.re) • x,?_⟩
      rw [map_smulₛₗ,hf,← add_smul,Complex.add_conj,map_smul,Complex.coe_smul]
    | zero => exact fun _ ↦ ⟨0,by simp⟩
    | add u v _ _ hu hv =>
      intro c
      obtain ⟨x,hx⟩ := hu c
      obtain ⟨y,hy⟩ := hv c
      exact ⟨x+y,by rw [smul_add,map_add,add_add_add_comm,hx,hy,map_add]⟩
    | smul a u _ hu =>
      intro c
      rw [smul_smul]
      exact hu _
  obtain ⟨w,hw⟩ := he 1
  rw [one_smul,h,← two_smul ℝ] at hw
  exact ⟨(2 : ℝ)⁻¹ • w,by rw [map_smul,← hw,inv_smul_smul₀ two_ne_zero]⟩

end Langlands.HarishChandra
