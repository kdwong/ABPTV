import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealKillingTransport
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling
import Mathlib.Analysis.InnerProductSpace.Defs

/-! # Separation for the twisted Killing form -/

noncomputable section

open Module LieAlgebra
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Module.Finite ℂ g] [HasCentralRadical ℂ g]

set_option maxHeartbeats 1300000 in
/-- A null vector pairs to zero in both real coordinates of the complex Killing form.

Blueprint: harish_chandra.twisted_killing_metric
-/
theorem twisted_killing_metric (τ : g →ₗ⋆[ℂ] g) (ht : Function.Involutive τ)
    (hb : ∀ X Y, τ ⁅X,Y⁆ = ⁅τ X,τ Y⁆)
    (hs : ∀ x, (killingForm ℂ g x (τ x)).re ≤ 0) :
    ∃ T : PreInnerProductSpace.Core ℝ g,
      (∀ x y, T.inner x y = -(killingForm ℂ g x (τ y)).re) ∧
      ∀ x ∈ derivedSeries ℂ g 1, T.inner x x = 0 → x = 0 := by
  let T : PreInnerProductSpace.Core ℝ g :=
    { inner := fun x y ↦ -(killingForm ℂ g x (τ y)).re
      conj_inner_symm := fun x y ↦ congrArg Neg.neg (twisted_killing_symmetric τ ht hb y x)
      re_inner_nonneg := fun x ↦ neg_nonneg.mpr (hs x)
      add_left := fun x y z ↦ by
        rw [map_add,LinearMap.add_apply,Complex.add_re,neg_add]
      smul_left := fun x y r ↦ by
        change -(killingForm ℂ g (r • x) (τ y)).re = r * -(killingForm ℂ g x (τ y)).re
        rw [← Complex.coe_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,
          Complex.re_ofReal_mul,mul_neg] }
  refine ⟨T,fun _ _ ↦ rfl,fun x hx he ↦ ?_⟩
  have hv (y : g) : (killingForm ℂ g x y).re = 0 := by
    let : PreInnerProductSpace.Core ℝ g := T
    have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ) x (τ y)
    change ‖T.inner x (τ y)‖ * ‖T.inner (τ y) x‖ ≤ T.inner x x * T.inner (τ y) (τ y) at h
    have hc : T.inner (τ y) x = T.inner x (τ y) := T.conj_inner_symm _ _
    rw [he,zero_mul,hc] at h
    have hz := norm_eq_zero.mp (by_contra fun hn ↦
      (mul_self_pos.mpr hn).not_ge h)
    change -(killingForm ℂ g x (τ (τ y))).re = 0 at hz
    rwa [ht,neg_eq_zero] at hz
  apply Osborne.derived_separation x hx
  intro y
  rw [killingForm,LieModule.traceForm_comm]
  have hi := hv (Complex.I • y)
  rw [map_smul,smul_eq_mul,Complex.I_mul_re,neg_eq_zero] at hi
  exact Complex.ext (hv y) hi

end Langlands.HarishChandra.Jacquet
