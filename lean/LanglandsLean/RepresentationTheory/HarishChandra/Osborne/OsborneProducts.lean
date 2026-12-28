import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsbornePieceAction

/-! # Symbols of words and vanishing of a degree -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- Products of the specified length span modulo the denominator.

Blueprint: harish_chandra.osborne_products
-/
theorem filtration_words (n : ℕ) (L : Submodule ℂ V) (hr : lower σ W i n ≤ L)
    (h : ∀ l : List g, l.length = n → ∀ v ∈ W, (l.map σ).prod v ∈ L) :
    filtration σ W n ≤ L := by
  induction n generalizing L with
  | zero => exact fun v hv ↦ h [] rfl v hv
  | succ n ih =>
    refine filtration_le σ W ((previous σ W i n).trans hr) fun X ↦
      ih (L.comap (σ X)) (fun _ hv ↦ hr (act_lower σ W i X n hv)) ?_
    exact fun l hl v hv ↦ h (X::l) (by rw [List.length_cons,hl]) v hv

/-- A product of Lie operators on the generators represents the
product of their symbols on the degree-zero class.

Blueprint: harish_chandra.osborne_products
-/
theorem word_piece (l : List g) (v : W) :
    ∃ h : (l.map σ).prod v.val ∈ filtration σ W l.length,
      piece σ W i l.length ⟨(l.map σ).prod v.val,h⟩ =
        (l.map (symbol σ W i)).prod (piece σ W i 0 ⟨v.val,v.property⟩) := by
  induction l with
  | nil => exact ⟨v.property,rfl⟩
  | cons X l ih =>
    obtain ⟨hv,he⟩ := ih
    refine ⟨act_mem σ W X hv,?_⟩
    simp only [List.map_cons,List.prod_cons,End.mul_apply]
    rw [← he,symbol_piece]
    rfl

/-- Vanishing of all products on the generators gives vanishing of
the corresponding degree.

Blueprint: harish_chandra.osborne_products
-/
theorem degree_of_products (n : ℕ)
    (h : ∀ l : List g, l.length = n → ∀ v : W,
      (l.map (symbol σ W i)).prod (piece σ W i 0 ⟨v.val,v.property⟩) = 0) :
    filtration σ W n ≤ lower σ W i n := by
  refine filtration_words σ W i n _ le_rfl fun l hl v hv ↦ ?_
  subst n
  obtain ⟨h₁,h₂⟩ := word_piece σ W i l ⟨v,hv⟩
  exact (piece_zero σ W i _ ⟨_,h₁⟩).mp (h₂.trans (h l rfl _))

end Langlands.HarishChandra.Osborne
