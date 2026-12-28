import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower

/-! # Nilradical powers in a quotient with a different generating set -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {N : Set (End ℂ V)} {M : Set (End ℂ E)} {q : V →ₗ[ℂ] E}
  (hq : Function.Surjective q)
  (hn : ∀ X ∈ N, (∀ v, q (X v) = 0) ∨ ∃ Y ∈ M, ∀ v, q (X v) = Y (q v))
  (hm : ∀ Y ∈ M, ∃ X ∈ N, ∀ v, q (X v) = Y (q v))

include hq hn hm in
/-- Generators may have zero image or several lifts.

Blueprint: harish_chandra.preimage_powers
-/
theorem power_image (j : ℕ) : (power N j).map q = power M j := by
  induction j with
  | zero => rw [power,power,Submodule.map_top,LinearMap.range_eq_top.mpr hq]
  | succ j ih =>
    apply le_antisymm
    · apply Submodule.map_le_iff_le_comap.mpr
      refine power_le fun X hX v hv ↦ ?_
      change q (X v) ∈ power M (j+1)
      rcases hn X hX with he | ⟨Y,hY,he⟩
      · rw [he]
        exact Submodule.zero_mem _
      rw [he]
      exact apply_mem hY (ih.le (Submodule.mem_map_of_mem hv))
    refine power_le fun Y hY v hv ↦ ?_
    obtain ⟨X,hX,he⟩ := hm Y hY
    obtain ⟨w,hw,rfl⟩ := ih.ge hv
    exact ⟨_,apply_mem hX hw,he w⟩

include hq hn hm in
/-- Inverse images of the powers.

Blueprint: harish_chandra.preimage_powers
-/
theorem power_preimage (j : ℕ) :
    (power M j).comap q = LinearMap.ker q ⊔ power N j := by
  rw [← power_image hq hn hm,Submodule.comap_map_eq,sup_comm]

include hq in
/-- Lifting one more power modulo the kernel.

Blueprint: harish_chandra.preimage_powers
-/
theorem power_preimage_succ {B : Submodule ℂ V} (j : ℕ) (hk : LinearMap.ker q ≤ B)
    (h : ∀ Y ∈ M, ∃ X : End ℂ V, (∀ v, q (X v) = Y (q v)) ∧
      ∀ v, q v ∈ power M j → X v ∈ B) :
    (power M (j+1)).comap q ≤ B := by
  have he : power M (j+1) ≤ B.map q := by
    refine power_le fun Y hY v hv ↦ ?_
    obtain ⟨X,hX,hB⟩ := h Y hY
    obtain ⟨w,rfl⟩ := hq v
    exact ⟨_,hB w hv,hX w⟩
  exact (Submodule.comap_mono (f := q) he).trans (Submodule.comap_map_eq_self hk).le

end Langlands.HarishChandra.Jacquet
