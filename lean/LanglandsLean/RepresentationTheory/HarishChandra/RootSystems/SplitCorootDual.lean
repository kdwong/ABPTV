import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitVariables

/-! # The Killing dual of a restricted root -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (R : RootPairing ι ℝ X Y) (i : ι)

/-- Transpose of the reflection on real split directions.

Blueprint: unitary_shimura.split_coroot_dual
-/
theorem splitPull_reflection (y : Dual ℝ X) :
    splitPull R (RootPairing.weylGroup.ofIdx R i) (y,0) =
      (y - y (R.root i) • R.coroot' i,0) := by
  apply Prod.ext
  · apply LinearMap.ext
    intro z
    change y (RootPairing.weylGroup.ofIdx R i • z) = y z - y (R.root i) * R.coroot' i z
    rw [RootPairing.weylGroup.ofIdx_smul,RootPairing.Equiv.reflection_smul,
      R.reflection_apply,map_sub,map_smul y (R.coroot' i z),smul_eq_mul,mul_comm]
  · apply LinearMap.ext
    exact fun _ ↦ rfl

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
  (Z : Dual ℝ X × Dual ℝ X → T)
  (κ : LinearMap.BilinForm ℂ T)

/-- Reflection invariance determines the form on the coroot direction.

Blueprint: unitary_shimura.split_coroot_dual
-/
theorem split_coroot_dual
    (ha : ∀ y z, Z (y-z,0) = Z (y,0) - Z (z,0))
    (hc : ∀ (r : ℝ) y, Z (r • y,0) = (r : ℂ) • Z (y,0))
    (hs : ∀ x y, κ (Z (splitPull R (RootPairing.weylGroup.ofIdx R i) (x,0)))
        (Z (splitPull R (RootPairing.weylGroup.ofIdx R i) (y,0))) =
      κ (Z (x,0)) (Z (y,0))) (y : Dual ℝ X) :
    2 * κ (Z (R.coroot' i,0)) (Z (y,0)) =
      κ (Z (R.coroot' i,0)) (Z (R.coroot' i,0)) * (y (R.root i) : ℂ) := by
  have hi : R.coroot' i (R.root i) = 2 := R.coroot_root_two i
  have he := hs (R.coroot' i) y
  simp only [splitPull_reflection,hi,ha,hc,Complex.ofReal_ofNat,map_sub,map_smul,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at he
  linear_combination -he

end Langlands.RealCoveringGroups.StandardIntegral
