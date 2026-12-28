import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeChambers

/-! # A point in the common open face of two adjacent chambers -/

noncomputable section

open Module

namespace Langlands.RealCoveringGroups.StandardIntegral.SignChamber

variable {I V : Type*} [AddCommGroup V] [Module ℝ V]
  {γ : I → Dual ℝ V} {s t : SignChamber γ} {x y : V} {r : I}

set_option maxHeartbeats 700000 in
/-- The two chosen chamber points determine a point of the intervening wall.

Blueprint: unitary_shimura.adjacent_face
-/
theorem adjacent_face [DecidableEq I]
    (hx : ∀ i, γ i x ≠ 0) (hs : ∀ i, i ∈ s.val ↔ γ i x < 0)
    (hy : ∀ i, γ i y ≠ 0) (ht : ∀ i, i ∈ t.val ↔ γ i y < 0)
    (hst : s.val ⊆ t.val) (he : t.val \ s.val = {r}) :
    0 < γ r x ∧ γ r y < 0 ∧
      ∃ z, γ r z = 0 ∧ ∀ i, i ≠ r → 0 < γ i x * γ i z ∧ 0 < γ i y * γ i z := by
  have hr := Finset.mem_sdiff.mp (show r ∈ t.val \ s.val by rw [he];simp)
  have h₁ := lt_of_le_of_ne (not_lt.mp ((hs r).not.mp hr.2)) (Ne.symm (hx r))
  have h₂ := (ht r).mp hr.1
  refine ⟨h₁,h₂,(-γ r y) • x + γ r x • y,?_,?_⟩
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,neg_mul,mul_comm (γ r y),neg_add_cancel]
  intro i hi
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h : i ∈ s.val
  · have h₃ := (hs i).mp h
    have h₄ := (ht i).mp (hst h)
    have h₅ := add_neg (mul_neg_of_pos_of_neg (neg_pos.mpr h₂) h₃) (mul_neg_of_pos_of_neg h₁ h₄)
    exact ⟨mul_pos_of_neg_of_neg h₃ h₅,mul_pos_of_neg_of_neg h₄ h₅⟩
  have hn : i ∉ t.val := fun hh ↦ hi (Finset.mem_singleton.mp
    (he ▸ (show i ∈ t.val \ s.val from Finset.mem_sdiff.mpr ⟨hh,h⟩)))
  have h₃ := lt_of_le_of_ne (not_lt.mp ((hs i).not.mp h)) (Ne.symm (hx i))
  have h₄ := lt_of_le_of_ne (not_lt.mp ((ht i).not.mp hn)) (Ne.symm (hy i))
  have h₅ := add_pos (mul_pos (neg_pos.mpr h₂) h₃) (mul_pos h₁ h₄)
  exact ⟨mul_pos h₃ h₅,mul_pos h₄ h₅⟩

end Langlands.RealCoveringGroups.StandardIntegral.SignChamber
