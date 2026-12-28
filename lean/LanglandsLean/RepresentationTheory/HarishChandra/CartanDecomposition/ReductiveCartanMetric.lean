import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.TwistedKillingMetric
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactAbelianMetric

/-! # An invariant extension of the twisted Killing form -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


set_option maxHeartbeats 1850000 in
/-- The central summand does not change the transpose of any adjoint operator.

Blueprint: harish_chandra.reductive_cartan_metric
-/
theorem CompactRealForm.reductive_cartan_metric [HasCentralRadical ℂ g]
    (τ : g →ₗ⋆[ℂ] g) (ht : Function.Involutive τ) (hb : ∀ X Y, τ ⁅X,Y⁆ = ⁅τ X,τ Y⁆)
    (ha : ∀ k X, τ (P.adjoint (M.a k) X) = P.adjoint (M.a k) (τ X))
    (hs : ∀ x, (killingForm ℂ g x (τ x)).re ≤ 0) :
    ∃ B : InnerProductSpace.Core ℝ g,
      (∀ k x y, B.inner (P.adjoint (M.a k) x) (P.adjoint (M.a k) y) = B.inner x y) ∧
      ∀ z x y, B.inner ⁅z,x⁆ y = -B.inner x ⁅τ z,y⁆ := by
  have := P.finite
  obtain ⟨T,hT,hx⟩ := twisted_killing_metric τ ht hb hs
  obtain ⟨C,hc,hv,hd⟩ := M.abelian_metric
  let B : InnerProductSpace.Core ℝ g :=
    { inner := fun x y ↦ T.inner x y + C.inner x y
      conj_inner_symm := fun x y ↦ by
        rw [map_add,T.conj_inner_symm,C.conj_inner_symm]
      re_inner_nonneg := fun x ↦ add_nonneg (T.re_inner_nonneg x) (C.re_inner_nonneg x)
      add_left := fun x y z ↦ by rw [T.add_left,C.add_left,add_add_add_comm]
      smul_left := fun x y r ↦ by rw [T.smul_left,C.smul_left,mul_add]
      definite := fun x h ↦ by
        have h₁ : 0 ≤ T.inner x x := T.re_inner_nonneg x
        have h₂ : 0 ≤ C.inner x x := C.re_inner_nonneg x
        exact hx x (hd x (by linarith)) (by linarith) }
  refine ⟨B,fun k x y ↦ ?_,fun z x y ↦ ?_⟩
  · change T.inner (P.adjoint (M.a k) x) (P.adjoint (M.a k) y) +
      C.inner (P.adjoint (M.a k) x) (P.adjoint (M.a k) y) = T.inner x y + C.inner x y
    rw [hc,hT,hT,ha,Osborne.killing_transport,← End.mul_apply,← map_mul,inv_mul_cancel,
      map_one,End.one_apply]
  have hl (x y : g) : ⁅x,y⁆ ∈ derivedSeries ℂ g 1 := by
    rw [derivedSeries_def,derivedSeriesOfIdeal_succ,derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  have he : C.inner x ⁅τ z,y⁆ = 0 := by
    rw [← C.conj_inner_symm,hv _ (hl _ _),map_zero]
  change T.inner ⁅z,x⁆ y + C.inner ⁅z,x⁆ y = -(T.inner x ⁅τ z,y⁆ + C.inner x ⁅τ z,y⁆)
  rw [he,hv _ (hl _ _),add_zero,add_zero,hT,hT,hb,ht,killingForm,
    LieModule.traceForm_apply_lie_apply',Complex.neg_re]

end Langlands.HarishChandra.Jacquet
