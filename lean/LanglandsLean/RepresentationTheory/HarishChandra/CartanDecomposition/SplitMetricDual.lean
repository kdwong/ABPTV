import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingWeight
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The Killing isomorphism in real split coordinates -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y T : Type*} [Finite ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup T] [Module ℂ T] {R : RootPairing ι ℝ X Y} [R.IsRootSystem]
  {b : R.Base}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1900000 in
/-- Nondegeneracy and the simple coroot identities give a canonical real duality.

Blueprint: unitary_shimura.split_metric_dual
-/
theorem split_metric_dual (Z : Dual ℝ X → T) (κ : LinearMap.BilinForm ℂ T)
    (ha : ∀ y z, Z (y-z) = Z y - Z z)
    (hc : ∀ (r : ℝ) y, Z (r • y) = (r : ℂ) • Z y)
    (hr : ∀ x y, ∃ r : ℝ, κ (Z x) (Z y) = (r : ℂ))
    (hd : ∀ i : b.support, ∃ d : ℝ, 0 < d ∧ ∀ x,
      2 * κ (Z x) (Z (R.coroot' i)) = (d : ℂ) * (x (R.root i) : ℂ)) :
    ∃! B : X ≃ₗ[ℝ] Dual ℝ X, (∀ μ y, κ (Z (B μ)) (Z y) = (y μ : ℂ)) ∧
      ∀ i : b.support, ∃ d : ℝ, 0 < d ∧ ∀ μ,
        2 * R.toLinearMap μ (R.coroot i) = d * (B μ) (R.root i) := by
  have : Module.Finite ℝ X := Module.Finite.of_basis b.toWeightBasis
  have h₁ (y z) : Z (y+z) = Z y + Z z :=
    sub_eq_iff_eq_add.mp (by rw [← ha,add_sub_cancel_right])
  let f : Dual ℝ X →ₗ[ℝ] Dual ℝ (Dual ℝ X) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (κ (Z x) (Z y)).re
          map_add' := fun y z ↦ by rw [h₁,map_add,Complex.add_re]
          map_smul' := fun r y ↦ by
            rw [hc,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
              zero_mul,sub_zero]
            rfl }
      map_add' := fun x z ↦ LinearMap.ext fun y ↦ by
        change (κ (Z (x+z)) (Z y)).re = (κ (Z x) (Z y)).re + (κ (Z z) (Z y)).re
        rw [h₁,map_add,LinearMap.add_apply,Complex.add_re]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        change (κ (Z (r • x)) (Z y)).re = r * (κ (Z x) (Z y)).re
        rw [hc,map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,sub_zero] }
  have hv (x y) : κ (Z x) (Z y) = (f x y : ℂ) := by
    change κ (Z x) (Z y) = (↑(κ (Z x) (Z y)).re : ℂ)
    obtain ⟨r,h⟩ := hr x y
    rw [h,Complex.ofReal_re]
  have hf : Function.Injective f := by
    intro x y he
    refine b.toWeightBasis.ext fun i ↦ ?_
    obtain ⟨d,hp,h⟩ := hd i
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
    rw [b.toWeightBasis_apply,← h,← h,hv,hv,he]
  let e := f.linearEquivOfInjective hf Subspace.dual_finrank_eq.symm
  let B := (Module.evalEquiv ℝ X).trans e.symm
  have hB (μ : X) (y : Dual ℝ X) : κ (Z (B μ)) (Z y) = (y μ : ℂ) := by
    rw [hv]
    exact congrArg (fun z : Dual ℝ (Dual ℝ X) ↦ (z y : ℂ))
      (e.apply_symm_apply (Module.evalEquiv ℝ X μ))
  refine ⟨B,⟨hB,fun i ↦ ?_⟩,?_⟩
  · obtain ⟨d,hp,h⟩ := hd i
    refine ⟨d,hp,fun μ ↦ Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact (congrArg (2 * ·) (hB μ (R.coroot' i)).symm).trans (h (B μ))
  · rintro A ⟨hA,_⟩
    refine LinearEquiv.ext fun μ ↦ hf (LinearMap.ext fun y ↦ Complex.ofReal_injective ?_)
    rw [← hv,← hv,hA,hB]

end Langlands.RealCoveringGroups.StandardIntegral
