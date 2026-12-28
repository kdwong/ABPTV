import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.SpanningGrading

/-! # Shifts of ordinary exponents on higher quotients -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V u ι : Type*} [AddCommGroup V] [Module ℂ V] [LieRing u] [LieAlgebra ℂ u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V} {B : End ℂ V} {R : Set u} {S : Finset ℝ}

set_option maxHeartbeats 580000 in
/-- Higher exponents differ from first exponents by sums of grading weights.

Blueprint: harish_chandra.shifted_factors
-/
theorem shifted_factors (hr : Submodule.span ℂ R = ⊤)
    (h : ∀ Y ∈ R, ∃ t ∈ S, ∀ v, B (σ Y v) - σ Y (B v) = (t : ℂ) • σ Y v)
    (a b : ι → ℂ) (z : ℂ)
    (ho : ∀ (μ : ℂ) (f : Dual ℂ V), f ≠ 0 → (∀ v ∈ power (Set.range σ) 1, f v = 0) →
      (∀ v, f (B v) = μ • f v) → ∃ i, μ = a i + z * b i)
    (d : ℕ) (μ : ℂ) (f : Dual ℂ V) (hf : f ≠ 0)
    (hu : ∀ v ∈ power (Set.range σ) d, f v = 0) (he : ∀ v, f (B v) = μ • f v) :
    ∃ i : ι × List ↥S, μ = (a i.1 + ((i.2.map Subtype.val).sum : ℝ)) + z * b i.1 := by
  induction d generalizing μ f with
  | zero => exact (hf (LinearMap.ext fun v ↦ hu v (by rw [power]; trivial))).elim
  | succ d ih =>
    by_cases hz : ∀ v ∈ power (Set.range σ) 1, f v = 0
    · obtain ⟨i,hi⟩ := ho μ f hf hz he
      exact ⟨(i,[]),by simpa using hi⟩
    have hw : ∃ Y ∈ R, f.comp (σ Y) ≠ 0 := by
      by_contra! hn
      apply hz
      change power (Set.range σ) 1 ≤ LinearMap.ker f
      rw [power_eq_of_span (spanning_operators σ hr)]
      refine power_le ?_
      rintro _ ⟨Y,hY,rfl⟩ v _
      exact LinearMap.congr_fun (hn Y hY) v
    obtain ⟨Y,hY,hf'⟩ := hw
    obtain ⟨t,ht,ht'⟩ := h Y hY
    have hμ (v) : f.comp (σ Y) (B v) = (μ - (t : ℂ)) • f.comp (σ Y) v := by
      have hh := congrArg f (ht' v)
      rw [map_sub,he,map_smul] at hh
      rw [LinearMap.comp_apply,LinearMap.comp_apply,sub_smul,← hh,sub_sub_cancel]
    obtain ⟨⟨i,L⟩,hi⟩ := ih _ _ hf' (fun v hv ↦ hu _ (apply_mem (Set.mem_range_self Y) hv)) hμ
    refine ⟨(i,⟨t,ht⟩::L),?_⟩
    simp only [List.map_cons,List.sum_cons,Complex.ofReal_add]
    rw [sub_eq_iff_eq_add.mp hi]
    abel

end Langlands.HarishChandra.Jacquet
