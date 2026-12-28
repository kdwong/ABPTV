import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealLinearSum
import Mathlib.LinearAlgebra.Span.Basic

/-! # Complex span of the image of a real linear map -/

namespace Langlands.HarishChandra

/-- Every complex linear combination is the sum of a real and an imaginary combination.

Blueprint: harish_chandra.complex_span_parts
-/
theorem complex_span_parts {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℂ W] {L : V →ₗ[ℝ] W}
    {X : W} (h : X ∈ Submodule.span ℂ (Set.range L)) :
    ∃ x y, X = L x + Complex.I • L y := by
  suffices ∀ c : ℂ, ∃ x y, c • X = L x + Complex.I • L y by
    simpa only [one_smul] using this 1
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    intro c
    refine ⟨c.re • x,c.im • x,?_⟩
    rw [map_smul,map_smul,← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,
      mul_comm Complex.I,Complex.re_add_im]
  | zero => exact fun _ ↦ ⟨0,0,by simp⟩
  | add u v _ _ hu hv =>
    intro c
    obtain ⟨x,y,hx⟩ := hu c
    obtain ⟨s,t,hs⟩ := hv c
    exact ⟨x+s,y+t,by rw [smul_add,hx,hs,map_add,map_add,smul_add,add_add_add_comm]⟩
  | smul c u _ hu =>
    intro a
    rw [smul_smul]
    exact hu _

end Langlands.HarishChandra
