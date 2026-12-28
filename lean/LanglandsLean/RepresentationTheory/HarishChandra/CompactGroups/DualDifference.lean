import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SquareAction
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring

/-! # The compact Casimir difference on a family of restricted forms -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι W V : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V] [Module ℝ V] {Y : ι → Module.End ℝ W}
  {Z : ι → Module.End ℝ V} {P : ι → W →ₗ[ℝ] V} {a : ι → ι → ι → ℝ}
  {R : ι → ι → ℝ}

variable {c t : ℝ}

/-- The component of the Casimir difference at a vector.

Blueprint: harish_chandra.dual_difference
-/
theorem dual_difference
    (hc : ∀ i j x, Z i (P j x) = P j (Y i x) + ∑ k, a i j k • P k x)
    (hR : ∀ j l, R j l = -(∑ i, ∑ k, a i j k * a i k l))
    (hy : ∀ x, laplacian Y x = c • x) (t : ℝ) (q : Module.Dual ℝ V) (j : ι) (x : W) :
    difference (fun i j k ↦ -2 * a i j k) R (fun i ↦ t • (Y i).dualMap)
      t (fun k ↦ q.comp (P k)) j x =
      t * (q (laplacian Z (P j x)) - c * q (P j x)) := by
  have h := congrArg q (square_action hc hR j x)
  simp only [map_sub, hy, map_smul, map_add, map_sum, smul_eq_mul] at h
  rw [h]
  simp only [difference,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.smul_apply,LinearMap.dualMap_apply,
    LinearMap.comp_apply,smul_eq_mul,mul_add, Finset.mul_sum, mul_left_comm _ t]

/-- Restriction carries a Casimir eigenform to the shifted eigenspace.

Blueprint: harish_chandra.dual_difference
-/
theorem difference_eigenvector
    (hc : ∀ i j x, Z i (P j x) = P j (Y i x) + ∑ k, a i j k • P k x)
    (hR : ∀ j l, R j l = -(∑ i, ∑ k, a i j k * a i k l))
    (hy : ∀ x, laplacian Y x = c • x) (t : ℝ) {q : Module.Dual ℝ V} {r : ℝ}
    (hq : ∀ v, q (laplacian Z v) = r * q v) :
    difference (fun i j k ↦ -2 * a i j k) R (fun i ↦ t • (Y i).dualMap)
      t (fun k ↦ t • q.comp (P k)) =
      (t * (r - c)) • fun k ↦ t • q.comp (P k) := by
  change difference _ _ _ _ (t • fun k ↦ q.comp (P k)) = _
  rw [map_smul]
  ext j x
  simp only [Pi.smul_apply, LinearMap.smul_apply, dual_difference hc hR hy,
    hq, LinearMap.comp_apply,smul_eq_mul]
  ring

end Langlands.HarishChandra.Casimir
