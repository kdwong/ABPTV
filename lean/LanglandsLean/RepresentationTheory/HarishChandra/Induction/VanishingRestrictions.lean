import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberFaceZero
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedSimpleExpansion

/-! # A vanishing root and a face of a restricted chamber -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} {b : R.Base}
  {η T : Type*} [AddCommGroup T] [Module ℂ T]
  {Φ : RootPairing η ℂ (Dual ℂ T) T}

variable [Finite ι] [R.IsRootSystem] [Finite η] [Φ.IsCrystallographic]
  {J : Set ι} {x y : Dual ℝ X}

set_option maxHeartbeats 1550000 in
/-- Every complex root that vanishes on the grading vanishes along its restricted face.

Blueprint: unitary_shimura.vanishing_restrictions
-/
theorem vanishing_restrictions (B : Φ.Base) (Z : Dual ℝ X → T)
    (ha : ∀ y z, Z (y-z) = Z y - Z z)
    (hc : ∀ (r : ℝ) y, Z (r • y) = (r : ℂ) • Z y)
    (hp : ∀ i ∈ B.support, ∀ z : Dual ℝ X, (∀ j ∈ b.support, 0 < z (R.root j)) →
      0 ≤ (Φ.root i (Z z)).re)
    (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hy : ∀ i ∈ J, y (R.root i) = 0)
    (hr : ∀ i, ∃ r : ℝ, Φ.root i (Z y) = (r : ℂ)) (i : η) :
    Φ.root i (Z x) = 0 → Φ.root i (Z y) = 0 := by
  have h₁ (z w) : Z (z+w) = Z z + Z w :=
    sub_eq_iff_eq_add.mp (by rw [← ha,add_sub_cancel_right])
  have he (j) (hj : B.IsPos j) (h : Φ.root j (Z x) = 0) : Φ.root j (Z y) = 0 := by
    let f : Dual ℝ (Dual ℝ X) :=
      { toFun := fun v ↦ (Φ.root j (Z v)).re
        map_add' := fun v w ↦ by rw [h₁,map_add,Complex.add_re]
        map_smul' := fun r v ↦ by
          rw [hc,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
            zero_mul,sub_zero]
          rfl }
    have hf (z : Dual ℝ X) (hz : ∀ k ∈ b.support, 0 < z (R.root k)) : 0 ≤ f z := by
      change 0 ≤ (Φ.root j (Z z)).re
      refine hj.induction_on_add (fun l hl ↦ hp l hl z hz) ?_
      intro l m n hn hl hm
      rw [hn,LinearMap.add_apply,Complex.add_re]
      exact add_nonneg hl (hp m hm z hz)
    have h₀ : (Φ.root j (Z y)).re = 0 :=
      chamber_face_zero hx hy f hf (by change (Φ.root j (Z x)).re = 0; rw [h,Complex.zero_re])
    obtain ⟨r,h'⟩ := hr j
    rw [h',Complex.ofReal_re] at h₀
    rw [h',h₀,Complex.ofReal_zero]
  let := Φ.indexNeg
  rcases Base.IsPos.or_neg B i with h | h
  · exact he i h
  have hh := he (-i) h
  change Φ.root (Φ.reflectionPerm i i) (Z x) = 0 →
    Φ.root (Φ.reflectionPerm i i) (Z y) = 0 at hh
  simpa only [Φ.root_reflectionPerm,Φ.reflection_apply_self,LinearMap.neg_apply,
    neg_eq_zero] using hh

end Langlands.RealCoveringGroups.StandardIntegral
