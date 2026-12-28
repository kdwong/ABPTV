import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexSplitCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitCorootDual

/-! # The weight represented by the Killing functional of a real grading -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y T : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup T] [Module ℂ T] {R : RootPairing ι ℝ X Y} [R.IsRootSystem]
  {b : R.Base} {J : Set ι} {x : Dual ℝ X}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1700000 in
/-- The unique restricted weight given by the Killing form has exactly
the signs of the original grading.

Blueprint: unitary_shimura.grading_weight
-/
theorem grading_weight (Z : Dual ℝ X × Dual ℝ X → T)
    (κ : LinearMap.BilinForm ℂ T)
    (ha : ∀ y z, Z (y-z,0) = Z (y,0) - Z (z,0))
    (hc : ∀ (r : ℝ) y, Z (r • y,0) = (r : ℂ) • Z (y,0))
    (he : ∀ y z, Z (y,z) = Z (y,0) + Complex.I • Z (z,0))
    (hr : ∀ y, ∃ r : ℝ, κ (Z (x,0)) (Z (y,0)) = (r : ℂ))
    (hd : ∀ i : b.support, ∃ d : ℝ, 0 < d ∧
      2 * κ (Z (x,0)) (Z (R.coroot' i,0)) = (d : ℂ) * (x (R.root i) : ℂ))
    (hx : IsParabolicallyPositive R.flip b.flip J x) :
    ∃! ζ, IsParabolicallyPositive R b J (R.toLinearMap ζ) ∧
      ∀ y, κ (Z (x,0)) (Z y) = splitValue y ζ := by
  have : Module.Finite ℝ X := Module.Finite.of_basis b.toWeightBasis
  have h₁ (y z) : Z (y+z,0) = Z (y,0) + Z (z,0) :=
    sub_eq_iff_eq_add.mp (by rw [← ha,add_sub_cancel_right])
  let f : Dual ℝ (Dual ℝ X) :=
    { toFun := fun y ↦ (κ (Z (x,0)) (Z (y,0))).re
      map_add' := fun y z ↦ by rw [h₁,map_add,Complex.add_re]
      map_smul' := fun r y ↦ by
        rw [hc,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        rfl }
  let ζ := (Module.evalEquiv ℝ X).symm f
  have hv (y : Dual ℝ X) : κ (Z (x,0)) (Z (y,0)) = (y ζ : ℂ) := by
    unfold ζ
    rw [Module.apply_evalEquiv_symm_apply]
    change κ (Z (x,0)) (Z (y,0)) = (↑(κ (Z (x,0)) (Z (y,0))).re : ℂ)
    obtain ⟨r,h⟩ := hr y
    rw [h,Complex.ofReal_re]
  have hp (i : b.support) :
      ∃ d : ℝ, 0 < d ∧ 2 * R.toLinearMap ζ (R.coroot i) = d * x (R.root i) := by
    obtain ⟨d,hp,h⟩ := hd i
    rw [hv] at h
    refine ⟨d,hp,Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact h
  refine ⟨ζ,⟨⟨hx.1,?_,?_⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨d,_,h⟩ := hp ⟨i,hx.1 hi⟩
    have hz : x (R.root i) = 0 := hx.2.1 i hi
    change 2 * R.toLinearMap ζ (R.coroot i) = d * x (R.root i) at h
    rw [hz,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · intro i hi hj
    obtain ⟨d,hd',h⟩ := hp ⟨i,hi⟩
    have hz : 0 < x (R.root i) := hx.2.2 i hi hj
    change 2 * R.toLinearMap ζ (R.coroot i) = d * x (R.root i) at h
    linarith only [h,mul_pos hd' hz]
  · rintro ⟨y,z⟩
    rw [he y z,map_add,map_smul,hv,hv,smul_eq_mul]
    rfl
  · rintro v ⟨_,h⟩
    by_contra hn
    obtain ⟨y,hy⟩ := splitValue_separates hn
    obtain ⟨y,z⟩ := y
    apply hy
    rw [← h,he y z,map_add,map_smul,hv,hv,smul_eq_mul]
    rfl

end Langlands.RealCoveringGroups.StandardIntegral
