import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.QuadraticProduct

/-! # Quadratic products on eigenforms -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Casimir

variable {𝕜 V : Type*} [Field 𝕜] [Algebra ℝ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The recursion on the first factor.

Blueprint: harish_chandra.quadratic_eigenform
-/
theorem quadraticProduct_cons (T : End 𝕜 V) (r : ℝ) (L : List ℝ) (v : V) :
    quadraticProduct T (r :: L) v = T (T (quadraticProduct T L v)) +
      (algebraMap ℝ 𝕜 r) • quadraticProduct T L v := rfl

/-- A factor kills each of the prescribed real eigenforms.

Blueprint: harish_chandra.quadratic_eigenform
-/
theorem quadraticProduct_eigenform {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : End ℝ W) (f : Dual ℝ W) {r : ℝ} (he : ∀ v, f (T (T v)) = -r * f v)
    (L : List ℝ) (hr : r ∈ L) (x : W) : f (quadraticProduct T L x) = 0 := by
  induction L with
  | nil => simp at hr
  | cons s L ih =>
    rw [quadraticProduct_cons,map_add,he,map_smul,Algebra.algebraMap_self_apply,
      smul_eq_mul,neg_mul]
    rcases List.mem_cons.mp hr with rfl | h
    · exact neg_add_cancel _
    rw [ih h,mul_zero,mul_zero,neg_zero,add_zero]

/-- Intertwining over the real scalars suffices for all products.

Blueprint: harish_chandra.quadratic_eigenform
-/
theorem quadraticProduct_map {𝕜' W : Type*} [Field 𝕜'] [Algebra ℝ 𝕜']
    [AddCommGroup W] [Module 𝕜' W] [Module ℝ V] [Module ℝ W]
    [IsScalarTower ℝ 𝕜 V] [IsScalarTower ℝ 𝕜' W]
    (T : End 𝕜 V) (U : End 𝕜' W) (j : V →ₗ[ℝ] W) (hj : ∀ v, j (T v) = U (j v))
    (L : List ℝ) (x : V) : j (quadraticProduct T L x) = quadraticProduct U L (j x) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [quadraticProduct_cons,quadraticProduct_cons,map_add,hj,hj,
      IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,map_smul,ih]

end Langlands.HarishChandra.Casimir
