import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart
import Mathlib.Tactic.Abel

/-! # The two intersections in an Iwasawa sum -/

noncomputable section

open Module LieAlgebra
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (θ : g ≃ₗ⁅ℂ⁆ g) {H X A Y U : g} (ht : θ H = -H)
  (ha : ⁅H,A⁆ = 0) (hr : θ A = -A) (hy : Y ∈ positivePart H) (hu : θ U = U)
  (he : X = A + Y + U)

include ht ha hr hy hu he

/-- The positive component vanishes if the negative projection centralizes the grading.

Blueprint: harish_chandra.split_and_fixed
-/
theorem vanishing_positive_component (hc : ⁅H,X - θ X⁆ = 0) : Y = 0 := by
  have hh : Y - θ Y = X - θ X - (A + A) := by
    rw [he,map_add,map_add,hr,hu]
    abel
  have hm := positivePart_map θ.toLieHom hy
  change θ Y ∈ positivePart (θ H) at hm
  rw [ht] at hm
  exact positivePart_disjoint hy (Y := Y - θ Y) (by rw [hh,lie_sub,hc,lie_add,ha,add_zero,sub_self])
    (by rw [sub_sub_cancel];exact hm)

/-- The compact term exhausts the fixed algebra and the split term the negative centralizer.

Blueprint: harish_chandra.split_and_fixed
-/
theorem split_and_fixed :
    (θ X = X → X = U) ∧ (θ X = -X → ⁅H,X⁆ = 0 → X = A) := by
  have h₀ (v : g) (h : v = -v) : v = 0 := by
    have h' : (2 : ℂ) • v = 0 := by rw [two_smul];exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp h').resolve_left two_ne_zero
  constructor
  · intro hx
    have hy' := vanishing_positive_component θ ht ha hr hy hu he (by rw [hx,sub_self,lie_zero])
    rw [hy',add_zero] at he
    rw [he,map_add,hr,hu] at hx
    rw [he,h₀ A (add_right_cancel hx.symm),zero_add]
  intro hx hc
  have hy' := vanishing_positive_component θ ht ha hr hy hu he (by
    rw [hx,lie_sub,hc,lie_neg,hc,neg_zero,sub_self])
  rw [hy',add_zero] at he
  rw [he,map_add,hr,hu,neg_add] at hx
  rw [he,h₀ U (add_left_cancel hx),add_zero]

end Langlands.HarishChandra.Parabolic
