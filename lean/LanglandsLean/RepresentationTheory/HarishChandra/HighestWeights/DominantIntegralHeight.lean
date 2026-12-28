import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientWeightRoot
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanHeightElement

/-! # Absolute height on a dominant Cartan element -/

noncomputable section

open LieAlgebra LieModule Module
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

variable {s g : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [LieRing g] [LieAlgebra ℂ g] {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open RootPairing

set_option maxHeartbeats 1900000 in
/-- No regularity is required of the dominant element.

Blueprint: harish_chandra.dominant_integral_height
-/
theorem dominant_integral_height (j : s →ₗ⁅ℂ⁆ g) (hin : Function.Injective j)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (B : (IsKilling.rootSystem t).Base) (H : t)
    (hp : ∀ i ∈ B.support, 0 ≤ (i.val H).re) :
    ∃ Λ : t, ∀ X : g, X ≠ 0 → ∀ β : t → ℂ, (∀ U : t, ⁅j U,X⁆ = β U • X) →
      (β H).re ≠ 0 → ∃ n : ℤ, β Λ = (n : ℂ) ∧
        (0 < (β H).re → 0 < n) ∧ ((β H).re < 0 → n < 0) := by
  obtain ⟨Λ,hΛ,hreg,hpos⟩ := cartan_height_element t B
  let R := IsKilling.rootSystem t
  have hnn (i : t.root) (hi : B.IsPos i) : 0 ≤ (R.root i H).re := by
    refine hi.induction_on_add (fun k hk ↦ hp k hk) ?_
    intro k m n he hk hm
    change 0 ≤ ((IsKilling.rootSystem t).root n H).re
    rw [he,LinearMap.add_apply,Complex.add_re]
    exact add_nonneg hk (hp m hm)
  refine ⟨Λ,fun X hx β he hn ↦ ?_⟩
  have h₀ : β H ≠ 0 := fun h ↦ hn (by rw [h,Complex.zero_re])
  obtain ⟨α,hα⟩ := ambient_weight_root j hin hj hx he h₀
  have ha := hreg α
  rw [hΛ,Complex.intCast_re] at ha
  refine ⟨B.height α,(hα _).trans (hΛ α),?_,?_⟩
  · intro h
    have hh : B.IsPos α := by
      let _ := R.indexNeg
      rcases Base.IsPos.or_neg B α with ht|ht
      · exact ht
      have hv := hnn (-α) ht
      change 0 ≤ (R.root (R.reflectionPerm α α) H).re at hv
      rw [R.root_reflectionPerm,R.reflection_apply_self,LinearMap.neg_apply,
        Complex.neg_re,neg_nonneg] at hv
      rw [hα] at h
      exact (h.not_ge hv).elim
    have hv := (hpos α).mp hh
    rwa [hΛ,Complex.intCast_re,Int.cast_pos] at hv
  intro h
  rw [hα] at h
  have hh : ¬B.IsPos α := fun hh ↦ h.not_ge (hnn α hh)
  rw [hpos,hΛ,Complex.intCast_re,Int.cast_pos,not_lt] at hh
  exact lt_of_le_of_ne hh (by exact_mod_cast ha)

end Langlands.HarishChandra.Jacquet
