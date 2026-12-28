import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDualMetric
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # An invariant form with radical the derived algebra -/

noncomputable section

open Module LieAlgebra MeasureTheory Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie} (M : CompactRealForm P.group Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1900000 in
/-- Average a positive form on the real abelianization and pull it back.

Blueprint: harish_chandra.compact_abelian_metric
-/
theorem CompactRealForm.abelian_metric :
    ∃ B : PreInnerProductSpace.Core ℝ g,
      (∀ k x y, B.inner (P.adjoint (M.a k) x) (P.adjoint (M.a k) y) = B.inner x y) ∧
      (∀ x ∈ derivedSeries ℂ g 1, ∀ y, B.inner x y = 0) ∧
      ∀ x, B.inner x x = 0 → x ∈ derivedSeries ℂ g 1 := by
  classical
  have := P.finite
  have : Module.Finite ℝ g := Module.Finite.trans ℂ g
  let D := (derivedSeries ℂ g 1).toSubmodule.restrictScalars ℝ
  let b := Module.finBasis ℝ (g ⧸ D)
  let f (j) : Dual ℝ g := (b.coord j).comp D.mkQ
  let F (x y : g) (k : M.L) := ∑ j, f j (P.adjoint (M.a k) x) * f j (P.adjoint (M.a k) y)
  have hc (x y) : Continuous (F x y) := continuous_finsetSum _ fun j _ ↦
    (M.coefficient_real P.rational _ (f j)).mul (M.coefficient_real P.rational _ (f j))
  have hi (x y) : Integrable (F x y) M.μ :=
    (hc x y).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (x) : 0 ≤ F x x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  let B : PreInnerProductSpace.Core ℝ g :=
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
        simp only [F,map_add,add_mul,Finset.sum_add_distrib]
      smul_left := fun x y r ↦ by
        change (∫ k, F (r • x) y k ∂M.μ) = r * ∫ k, F x y k ∂M.μ
        have he (k) : F (r • x) y k = r * F x y k := by
          unfold F
          rw [← Complex.coe_smul,map_smul,Complex.coe_smul,Finset.mul_sum]
          simp only [map_smul,smul_eq_mul,mul_assoc]
        simp only [he,integral_const_mul] }
  refine ⟨B,fun k x y ↦ ?_,fun x hx y ↦ ?_,fun x hx ↦ ?_⟩
  · have he : F (P.adjoint (M.a k) x) (P.adjoint (M.a k) y) = fun l ↦ F x y (l*k) := by
      funext l
      simp only [F,map_mul,End.mul_apply]
    change (∫ l, F _ _ l ∂M.μ) = ∫ l, F x y l ∂M.μ
    rw [he]
    exact integral_mul_right_eq_self (F x y) k
  · have hv (k : M.L) : D.mkQ (P.adjoint (M.a k) x) = 0 :=
      (Submodule.Quotient.mk_eq_zero D).mpr (Osborne.derived_compact P _ x hx)
    change (∫ k, F x y k ∂M.μ) = 0
    simp only [F,f,LinearMap.comp_apply,hv,map_zero,zero_mul,Finset.sum_const_zero,integral_zero]
  by_contra hn
  have hy : D.mkQ x ≠ 0 := fun h ↦ hn ((Submodule.Quotient.mk_eq_zero D).mp h)
  have hex : ∃ j, f j x ≠ 0 := by
    by_contra! hh
    apply hy
    apply b.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply]
    exact hh i
  obtain ⟨j,hj⟩ := hex
  have hg : F x x 1 ≠ 0 := by
    unfold F
    simp only [map_one,End.one_apply]
    exact (Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (f i x))
      ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩).ne'
  exact (integral_pos_of_integrable_nonneg_nonzero (hc x x) (hi x x) (hp x) hg).ne' hx

end Langlands.HarishChandra.Jacquet
