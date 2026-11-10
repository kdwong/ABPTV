import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.Tactic.Module

/-!
# Short-root differences in standard type B coordinates

Home node: `root_data.short_root_differences_type_b`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module Set
open scoped Classical

namespace Langlands.RootData

variable {I ι M N : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic]

private theorem short_root_eq_signed_basis_of_rootSetB
    (B : P.RootPositiveForm ℤ) (e : Basis I ℝ M) (c : ℝ) (hc : 0 < c)
    (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)
    (hroots : Set.range P.root = rootSetB e) (α : ι)
    (hshort : ∃ j, B.rootLength α < B.rootLength j) :
    ∃ i ε, (ε = (1 : ℝ) ∨ ε = -1) ∧ P.root α = ε • e i := by
  have hmem : P.root α ∈ rootSetB e := by rw [← hroots]; exact Set.mem_range_self α
  rcases hmem with h | ⟨i, j, hij, ε, η, hε, hη, hEq⟩
  · exact h
  · have hnorm : B.form (P.root α) (P.root α) = 2 * c := by
      rw [hEq]
      rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
        simp [map_add, LinearMap.add_apply, he, hij, hij.symm] <;> ring
    obtain ⟨β, hβ⟩ := hshort
    have hlt : (B.rootLength α : ℝ) < (B.rootLength β : ℝ) := by exact_mod_cast hβ
    change algebraMap ℤ ℝ (B.rootLength α) < algebraMap ℤ ℝ (B.rootLength β) at hlt
    rw [B.algebraMap_rootLength, B.algebraMap_rootLength, hnorm] at hlt
    have hbound := form_self_le_of_mem_rootSetB B.form e c hc.le he
      (show P.root β ∈ rootSetB e by rw [← hroots]; exact Set.mem_range_self β)
    exact (not_lt_of_ge hbound hlt).elim

/-- Distinct nonopposite strictly short roots in standard B coordinates have a
difference root with Cartan integers two and one.

Blueprint: root_data.short_root_differences_type_b
-/
theorem exists_difference_root_of_short_roots_of_rootSetB
    (B : P.RootPositiveForm ℤ) (e : Basis I ℝ M) (c : ℝ) (hc : 0 < c)
    (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)
    (hroots : Set.range P.root = rootSetB e) (α β : ι)
    (hαshort : ∃ j, B.rootLength α < B.rootLength j)
    (hβshort : ∃ j, B.rootLength β < B.rootLength j)
    (hne : α ≠ β) (hneg : P.root α ≠ -P.root β) :
    ∃ δ, P.root δ = P.root α - P.root β ∧ P.pairing δ α = 2 ∧ P.pairing α δ = 1 := by
  obtain ⟨i, ε, hε, hα⟩ := short_root_eq_signed_basis_of_rootSetB P B e c hc he hroots α hαshort
  obtain ⟨j, η, hη, hβ⟩ := short_root_eq_signed_basis_of_rootSetB P B e c hc he hroots β hβshort
  have hij : i ≠ j := by
    intro hij
    subst j
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
    · exact hne (P.root.injective (hα.trans hβ.symm))
    · apply hneg
      simp [hα, hβ]
    · apply hneg
      simp [hα, hβ]
    · exact hne (P.root.injective (hα.trans hβ.symm))
  have hαnorm : B.form (P.root α) (P.root α) = c := by
    rw [hα]
    rcases hε with rfl | rfl <;> simp [he]
  have hβnorm : B.form (P.root β) (P.root β) = c := by
    rw [hβ]
    rcases hη with rfl | rfl <;> simp [he]
  have hab : B.form (P.root α) (P.root β) = 0 := by
    rw [hα, hβ]
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> simp [he, hij]
  have hba : B.form (P.root β) (P.root α) = 0 := (B.symm.eq _ _).trans hab
  have hmem : P.root α - P.root β ∈ rootSetB e := by
    refine Or.inr ⟨i, j, hij, ε, -η, hε, ?_, ?_⟩
    · rcases hη with rfl | rfl <;> norm_num
    · rw [hα, hβ]
      module
  rw [← hroots] at hmem
  obtain ⟨δ, hδ⟩ := hmem
  have hδnorm : B.form (P.root δ) (P.root δ) = 2 * c := by
    rw [hδ]
    simp only [map_sub, LinearMap.sub_apply, hαnorm, hβnorm, hab, hba]
    ring
  have hδα : B.form (P.root δ) (P.root α) = c := by
    rw [hδ]
    simp [map_sub, LinearMap.sub_apply, hαnorm, hba]
  have hαδ : B.form (P.root α) (P.root δ) = c := (B.symm.eq _ _).trans hδα
  refine ⟨δ, hδ, ?_, ?_⟩
  · have h := B.two_mul_apply_root_root δ α
    rw [hδα, hαnorm] at h
    apply mul_right_cancel₀ hc.ne'
    exact h.symm
  · have h := B.two_mul_apply_root_root α δ
    rw [hαδ, hδnorm] at h
    apply mul_right_cancel₀ (show (2 : ℝ) * c ≠ 0 by positivity)
    simpa only [one_mul] using h.symm

end Langlands.RootData
