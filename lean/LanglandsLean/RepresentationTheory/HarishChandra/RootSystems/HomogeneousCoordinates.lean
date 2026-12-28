import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantProjection
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Counting simultaneous weights in an invariant summand -/

noncomputable section

open Module
open scoped Classical

namespace Langlands.HarishChandra.Parabolic

variable {V X I : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℝ X] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1400000 in
/-- The simultaneous weight space has the subfamily of its own weight as basis.

Blueprint: harish_chandra.homogeneous_coordinates
-/
theorem homogeneous_coordinates (D : Dual ℝ X → End ℂ V)
    (f : I → V) (r : V →ₗ[ℂ] I → ℂ) (hr : ∀ i j, r (f i) j = if i = j then 1 else 0)
    (γ : I → X) (hw : ∀ y i, D y (f i) = -(y (γ i) : ℂ) • f i)
    (a : X) (h : (⨅ y : Dual ℝ X, (D y).eigenspace (-(y a : ℂ))) ≤
      Submodule.span ℂ (Set.range f)) :
    finrank ℂ ↥(⨅ y : Dual ℝ X, (D y).eigenspace (-(y a : ℂ)) : Submodule ℂ V) =
      Fintype.card {i // γ i = a} := by
  let e := fun i : {i // γ i = a} ↦ f i.val
  have hf : LinearIndependent ℂ f := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have he := congrArg (fun v ↦ r v i) hc
    simpa [map_sum,Finset.sum_apply,hr] using he
  have he : LinearIndependent ℂ e := hf.comp _ Subtype.val_injective
  rw [← finrank_span_eq_card he]
  suffices (⨅ y : Dual ℝ X, (D y).eigenspace (-(y a : ℂ))) = Submodule.span ℂ (Set.range e) by rw [this]
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · have h₀ (y : Dual ℝ X) (j : I) :
        r (D y v) j = -(y (γ j) : ℂ) * r v j := by
      have hv' := h hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        by_cases heq : i = j <;> simp [hw,hr,heq]
      | zero => simp
      | add x y _ _ h₁ h₂ => simp only [map_add,Pi.add_apply,h₁,h₂,mul_add]
      | smul c x _ h₁ => simp only [map_smul,Pi.smul_apply,smul_eq_mul,h₁,mul_left_comm c]
    have ha (i) (hi : r v i ≠ 0) : γ i = a := by
      apply sub_eq_zero.mp
      refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun y ↦ ?_
      have hy := h₀ y i
      rw [End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv y),map_smul,
        Pi.smul_apply,smul_eq_mul] at hy
      rw [map_sub,sub_eq_zero]
      exact Complex.ofReal_injective (neg_injective (mul_right_cancel₀ hi hy.symm))
    have eq := (projected_coordinates hr v).2 (h hv)
    rw [eq]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : r v i = 0
    · rw [hi,zero_smul]; exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,ha i hi⟩,rfl⟩)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  refine (Submodule.mem_iInf _).mpr fun y ↦ End.mem_eigenspace_iff.mpr ?_
  change D y (f i.val) = _
  rw [hw,i.property]

end Langlands.HarishChandra.Parabolic
