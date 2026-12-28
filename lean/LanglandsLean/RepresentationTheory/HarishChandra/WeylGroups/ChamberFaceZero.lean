import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedInterior
import Mathlib.Tactic.Linarith

/-! # A real functional vanishing at an interior point of a face -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Finite ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem]
  {b : R.Base} {J : Set ι} {x y : Dual ℝ X}

set_option maxHeartbeats 800000 in
/-- A supporting functional of the chamber vanishes on the entire linear span of the face.

Blueprint: unitary_shimura.chamber_face_zero
-/
theorem chamber_face_zero (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hy : ∀ j ∈ J, y (R.root j) = 0)
    (f : Dual ℝ (Dual ℝ X)) (hf : ∀ z, (∀ j ∈ b.support, 0 < z (R.root j)) → 0 ≤ f z)
    (h : f x = 0) : f y = 0 := by
  obtain ⟨z,hz⟩ := restricted_interior b
  by_contra hn
  let t := (-1 - f z) / f y
  let w := z + t • y
  obtain ⟨c,hc⟩ := (Set.finite_range fun j ↦ -w (R.root j) / x (R.root j)).bddAbove
  have hp (j) (hj : j ∈ b.support) : 0 < (w + (c+1) • x) (R.root j) := by
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases he : j ∈ J
    · have hx' : x (R.root j) = 0 := hx.2.1 _ he
      simpa [w,hx',hy j he] using hz j hj
    · have hx' : 0 < x (R.root j) := hx.2.2 j hj he
      have h₀ : -w (R.root j) / x (R.root j) ≤ c := hc (Set.mem_range_self j)
      have he' := (div_lt_iff₀ hx').mp (lt_of_le_of_lt h₀ (show c < c+1 from lt_add_one c))
      linarith only [he']
  have h₀ := hf _ hp
  unfold w t at h₀
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h,mul_zero,add_zero,
    div_mul_cancel₀ _ hn] at h₀
  linarith

end Langlands.RealCoveringGroups.StandardIntegral
