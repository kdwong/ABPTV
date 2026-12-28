import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitPerturbation

/-! # Separation of a finite set of weights within the positive chamber -/

noncomputable section

open Filter Topology Module

namespace Langlands.HarishChandra.Parabolic

variable {V I J : Type*} [AddCommGroup V] [Module ℝ V] [Finite I]

private theorem positive_avoid (γ : I → Dual ℝ V) (o : V) (ho : ∀ i, 0 < γ i o)
    (β : J → Dual ℝ V) (s : Finset J) :
    ∃ x, (∀ i, 0 < γ i x) ∧ ∀ j ∈ s, β j ≠ 0 → β j x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨o,ho,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨x,hx,hs⟩ := ih
    by_cases hj : β j x ≠ 0
    · exact ⟨x,hx,by simpa [hj] using hs⟩
    by_cases hz : β j = 0
    · exact ⟨x,hx,by simpa [hz] using hs⟩
    obtain ⟨y,hy⟩ : ∃ y, β j y ≠ 0 := by
      by_contra! hn
      exact hz (LinearMap.ext hn)
    have hc (f : Dual ℝ V) : Continuous (fun t : ℝ ↦ f (x + t • y)) := by
      simp only [map_add,map_smul,smul_eq_mul]
      fun_prop
    have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < γ i (x + t • y) := by
      rw [Filter.eventually_all]
      intro i
      exact ((hc (γ i)).continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (eventually_gt_nhds (by simpa using hx i : 0 < γ i (x + (0 : ℝ) • y)))
    have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k : s, β k ≠ 0 → β k (x + t • y) ≠ 0 := by
      rw [Filter.eventually_all]
      intro k
      by_cases hk : β k = 0
      · simp [hk]
      have hn := ((hc (β k)).continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (eventually_ne_nhds (by simpa using hs k k.property hk :
          β k (x + (0 : ℝ) • y) ≠ 0))
      exact hn.mono fun _ h _ ↦ h
    obtain ⟨t,⟨ht₁,ht₂⟩,ht⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
    refine ⟨x + t • y,ht₁,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · intro _
      rw [map_add,not_ne_iff.mp hj,zero_add,map_smul,smul_eq_mul]
      exact mul_ne_zero (ne_of_gt ht) hy
    exact ht₂ ⟨k,hk⟩

/-- One positive direction distinguishes all the distinct weights.

Blueprint: harish_chandra.separating_positive
-/
theorem separating_positive [Finite J] (γ : I → Dual ℝ V) (o : V)
    (ho : ∀ i, 0 < γ i o) (f : J → Dual ℝ V) :
    ∃ x, (∀ i, 0 < γ i x) ∧ ∀ j k, f j x = f k x → f j = f k := by
  let := Fintype.ofFinite J
  obtain ⟨x,hx,he⟩ := positive_avoid γ o ho (fun jk : J × J ↦ f jk.1 - f jk.2) Finset.univ
  refine ⟨x,hx,fun j k h ↦ sub_eq_zero.mp ?_⟩
  by_contra hn
  exact he (j,k) (Finset.mem_univ _) hn (sub_eq_zero.mpr h)

end Langlands.HarishChandra.Parabolic
