import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DualRealPath
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Invariant Euclidean structure on the real dual by compact averaging -/

noncomputable section

open Module Langlands.RealCoveringGroups MeasureTheory

namespace Langlands.HarishChandra.Jacquet

variable {K J V : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {ρ : Representation ℂ K V} (h : G.IsRational ρ)

include h

set_option maxHeartbeats 1900000 in
/-- Average the Euclidean form of a real basis over the compact real form.

Blueprint: harish_chandra.compact_dual_metric
-/
theorem CompactRealForm.dual_metric [Module.Finite ℂ V] :
    ∃ B : InnerProductSpace.Core ℝ (Dual ℝ V), ∀ (k : M.L) x y,
      let T := ((ρ (M.a k)).restrictScalars ℝ).dualMap
      B.inner (T x) (T y) = B.inner x y := by
  classical
  have : Module.Finite ℝ V := Module.Finite.trans ℂ V
  let b := Module.finBasis ℝ V
  let F (x y : Dual ℝ V) (k : M.L) := ∑ j, x (ρ (M.a k) (b j)) * y (ρ (M.a k) (b j))
  have hc (x y) : Continuous (F x y) :=
    continuous_finsetSum _ fun i _ ↦ (M.coefficient_real h _ x).mul (M.coefficient_real h _ y)
  have hi (x y) : Integrable (F x y) M.μ :=
    (hc x y).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (x) : 0 ≤ F x x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  let B : InnerProductSpace.Core ℝ (Dual ℝ V) :=
    { inner := fun x y ↦ ∫ k, F x y k ∂M.μ
      conj_inner_symm := fun x y ↦ by
        change (∫ k, F y x k ∂M.μ) = _
        have he : F y x = F x y := by
          funext k
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [he]
      re_inner_nonneg := fun x ↦ integral_nonneg (hp x)
      add_left := fun x y z ↦ by
        rw [← integral_add (hi x z) (hi y z)]
        simp only [F,LinearMap.add_apply,add_mul,Finset.sum_add_distrib]
      smul_left := fun x y r ↦ by
        change (∫ k, F (r • x) y k ∂M.μ) = r * ∫ k, F x y k ∂M.μ
        simp only [F,LinearMap.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,
          integral_const_mul]
      definite := fun x hx ↦ by
        by_contra hne
        have hn : ∃ i, x (b i) ≠ 0 := by
          by_contra! hz
          exact hne (b.ext fun i ↦ hz i)
        obtain ⟨i,hi'⟩ := hn
        have hg : F x x 1 ≠ 0 := by
          unfold F
          simp only [map_one,End.one_apply]
          exact (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x (b j)))
            ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi'⟩).ne'
        exact (integral_pos_of_integrable_nonneg_nonzero (hc x x) (hi x x) (hp x) hg).ne' hx }
  refine ⟨B,fun k x y ↦ ?_⟩
  let T := ((ρ (M.a k)).restrictScalars ℝ).dualMap
  have he : F (T x) (T y) = fun l ↦ F x y (k*l) := by
    funext l
    simp only [F,T,LinearMap.dualMap_apply,LinearMap.restrictScalars_apply,
      map_mul,End.mul_apply]
  change (∫ l, F (T x) (T y) l ∂M.μ) = ∫ l, F x y l ∂M.μ
  rw [he]
  exact integral_mul_left_eq_self (F x y) k

end Langlands.HarishChandra.Jacquet
