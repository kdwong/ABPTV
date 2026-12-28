import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirDifference
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-! # The compact Casimir on the real dual -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
  {Z : ι → Module.End ℝ V} {c : ℝ}

/-- Transposition of the negative sum of squares.

Blueprint: harish_chandra.dual_squares
-/
theorem dual_laplacian (Z : ι → Module.End ℝ V) (q : Module.Dual ℝ V) (v : V) :
    laplacian (fun i ↦ (Z i).dualMap) q v = q (laplacian Z v) := by
  simp only [laplacian, LinearMap.neg_apply, LinearMap.sum_apply, Module.End.mul_apply,
    LinearMap.dualMap_apply, map_neg, map_sum]

/-- The scalar on the real dual.

Blueprint: harish_chandra.dual_squares
-/
theorem dual_scalar (hz : ∀ v, laplacian Z v = c • v) (q : Module.Dual ℝ V) :
    laplacian (fun i ↦ (Z i).dualMap) q = c • q := by
  ext v
  rw [dual_laplacian, hz, map_smul, LinearMap.smul_apply]

/-- An eigenvalue of the compact Casimir on a finite dual occurs on the original space.

Blueprint: harish_chandra.dual_squares
-/
theorem eigenvalue_of_dual [Module.Finite ℝ V]
    (hc : (laplacian (fun i ↦ (Z i).dualMap)).HasEigenvalue c) :
    ∃ v : V, v ≠ 0 ∧ laplacian Z v = c • v := by
  obtain ⟨q,hq⟩ := hc.exists_hasEigenvector
  by_contra! hn
  let T := laplacian Z - c • (LinearMap.id : Module.End ℝ V)
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun v h ↦ ?_
    by_contra hv
    exact hn v hv (sub_eq_zero.mp h)
  apply hq.2
  ext v
  obtain ⟨w,rfl⟩ := LinearMap.injective_iff_surjective.mp hi v
  have h := LinearMap.congr_fun hq.apply_eq_smul w
  rw [dual_laplacian, LinearMap.smul_apply] at h
  simp only [T,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,
    map_smul,h,sub_self,LinearMap.zero_apply,smul_zero]

end Langlands.HarishChandra.Casimir
