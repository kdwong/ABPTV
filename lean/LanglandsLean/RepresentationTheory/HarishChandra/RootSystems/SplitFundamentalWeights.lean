import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberMetric

/-! # Killing duals of the fundamental restricted weights -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]


omit [R.IsReduced] [R.flip.IsReduced] in
set_option maxHeartbeats 1500000 in
/-- Fundamental weights normalized with the given coroots and the ambient Killing form.

Blueprint: unitary_shimura.split_fundamental_weights
-/
theorem CartanChamber.split_fundamental_weights
    (L : Dual ℝ X →ₗ[ℝ] g) (hL : ∀ x, L x = -e.b (C.H₀ (x,0))) :
    ∃ (ω : b.support → X) (d : b.support → Dual ℝ X),
      (∀ i j : b.support, R.coroot' j (ω i) = if i = j then 1 else 0) ∧
      (∀ i j, j ∈ b.support → 0 ≤ R.coroot' j (ω i)) ∧
      ∀ i x, killingForm ℂ g (L (d i)) (L x) = (x (ω i) : ℂ) := by
  let ω (i : b.support) := R.toPerfPair.symm (b.toCoweightBasis.dualBasis i)
  have hω (i j : b.support) : R.coroot' j (ω i) = if i = j then 1 else 0 := by
    change R.toPerfPair (R.toPerfPair.symm (b.toCoweightBasis.dualBasis i)) (R.coroot j) = _
    rw [R.toPerfPair.apply_symm_apply,← b.toCoweightBasis_apply j,Basis.dualBasis_apply_self]
    simp only [eq_comm]
  obtain ⟨T,hT,_⟩ := C.metric_dual
  refine ⟨ω,fun i ↦ T (ω i),hω,fun i j hj ↦ ?_,fun i x ↦ ?_⟩
  · rw [hω i ⟨j,hj⟩]
    split <;> norm_num
  rw [hL,hL,map_neg,map_neg,LinearMap.neg_apply,neg_neg]
  exact hT _ _

end Langlands.RealCoveringGroups.StandardIntegral
