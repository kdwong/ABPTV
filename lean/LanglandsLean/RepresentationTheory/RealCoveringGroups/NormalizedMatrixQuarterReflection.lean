import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.ExponentialAdjointCubic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Conjugation by a normalized rank-one exponential on the Cartan -/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

attribute [local instance] LieRing.ofAssociativeRing

/-- The quarter rotation of a normalized rank-one triple acts on a
Cartan vector by the corresponding reflection.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem exp_quarter_conj_eq_of_sl2 (H E F X : A) (a : ℝ)
    (hef : ⁅E, F⁆ = H) (hhe : ⁅H, E⁆ = (2 : ℝ) • E) (hhf : ⁅H, F⁆ = (-2 : ℝ) • F)
    (hxe : ⁅X, E⁆ = a • E) (hxf : ⁅X, F⁆ = (-a) • F) :
    let t := Real.pi / 2
    NormedSpace.exp (t • (E - F)) * X * NormedSpace.exp ((-t) • (E - F)) = X - a • H := by
  let Z := E - F
  let S := E + F
  have hzX : ⁅Z, X⁆ = (-a) • S := by
    change ⁅E - F, X⁆ = (-a) • (E + F)
    rw [sub_lie, ← lie_skew E X, ← lie_skew F X, hxe, hxf]
    module
  have hzH : ⁅Z, H⁆ = (-2 : ℝ) • S := by
    change ⁅E - F, H⁆ = (-2 : ℝ) • (E + F)
    rw [sub_lie, ← lie_skew E H, ← lie_skew F H, hhe, hhf]
    module
  have hzS : ⁅Z, S⁆ = (2 : ℝ) • H := by
    change ⁅E - F, E + F⁆ = _
    rw [sub_lie, lie_add, lie_add, lie_self, lie_self, ← lie_skew F E, hef]
    module
  let f (t : ℝ) := X + ((a / 2) * (Real.cos (2 * t) - 1)) • H -
    ((a / 2) * Real.sin (2 * t)) • S
  have hf (t : ℝ) : HasDerivAt f (Z * f t - f t * Z) t := by
    have ht : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hc := ((Real.hasDerivAt_cos (2 * t)).comp t ht).sub_const 1 |>.const_mul (a / 2)
    have hs := ((Real.hasDerivAt_sin (2 * t)).comp t ht).const_mul (a / 2)
    apply (((hasDerivAt_const (x := t) X).add (hc.smul_const H)).sub
      (hs.smul_const S)).congr_deriv
    change 0 + ((a / 2) * (-Real.sin (2 * t) * 2)) • H -
      ((a / 2) * (Real.cos (2 * t) * 2)) • S = ⁅Z, f t⁆
    simp only [f, lie_sub, lie_add, lie_smul, hzX, hzH, hzS]
    module
  have h := eq_exp_conj_of_hasDerivAt_lie Z f hf (Real.pi / 2)
  have h0 : f 0 = X := by simp [f]
  have hq : f (Real.pi / 2) = X - a • H := by
    simp only [f, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi,
      Real.cos_pi, mul_zero, zero_smul, sub_zero]
    module
  rw [h0, hq] at h
  exact h.symm

end Langlands.RealCoveringGroups
