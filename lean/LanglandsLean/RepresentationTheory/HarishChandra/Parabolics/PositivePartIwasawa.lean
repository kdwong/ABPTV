import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart
import Mathlib.Tactic.Abel

/-! # An Iwasawa sum determines the full positive radical -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {H : g} {U : Submodule ℂ g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- No positive eigenvectors are omitted by a positive subspace in an Iwasawa sum.

Blueprint: harish_chandra.positive_part_iwasawa
-/
theorem positive_part_of_sum (θ : g ≃ₗ⁅ℂ⁆ g) (ht : θ H = -H)
    (hu : U ≤ positivePart H)
    (hs : ∀ X : g, ∃ Y ∈ U, ∃ A B, ⁅H,A⁆ = 0 ∧ θ A = -A ∧ θ B = B ∧ X = Y + A + B) :
    U = positivePart H := by
  refine le_antisymm hu fun X hX ↦ ?_
  obtain ⟨Y,hY,A,B,ha,ha',hb,he⟩ := hs X
  have h := (positivePart H).sub_mem hX (hu hY)
  have h' : θ (X-Y) ∈ positivePart (θ H) := positivePart_map θ.toLieHom h
  rw [ht] at h'
  have hh : X - Y = 0 := by
    refine positivePart_disjoint h (Y := A + A) (by rw [lie_add,ha,add_zero]) ?_
    have : X - Y - (A+A) = θ (X-Y) := by
      rw [show X - Y = A + B by rw [he];abel,map_add,ha',hb]
      abel
    rw [this]
    exact h'
  exact (sub_eq_zero.mp hh).symm ▸ hY

end Langlands.HarishChandra.Parabolic
