import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberMetric
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.AmbientRepresentatives

/-! # The Killing metric and all restricted coroots -/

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

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced]



set_option maxHeartbeats 1800000 in
/-- Reflection invariance gives the coroot formula outside the chosen base as well.

Blueprint: unitary_shimura.all_coroot_metric
-/
theorem CartanChamber.all_coroot_metric (j : ι) :
    ∃ d : ℝ, 0 < d ∧ ∀ μ,
      2 * R.toLinearMap μ (R.coroot j) = d * (C.metric_dual.choose μ) (R.root j) := by
  have := P.finite
  obtain ⟨ha,hc,_,hr⟩ := C.coordinates
  let κ := LieModule.traceForm ℂ C.t C.s
  have hκ (X Y : C.t) : κ X Y = killingForm ℂ g (C.j X) (C.j Y) :=
    (ideal_killing C.j C.injective C.hj _ _).symm
  have hn : ∃ k : C.t.root, k.val (C.Z (R.coroot' j,0)) ≠ 0 := by
    by_contra! hn
    have hz : R.coroot' j = 0 := by
      apply b.toWeightBasis.ext
      intro l
      obtain ⟨k,hk⟩ := C.restricted l
      have he := hn k
      rw [hk,Complex.ofReal_eq_zero] at he
      rw [b.toWeightBasis_apply,LinearMap.zero_apply];exact he
    have he : R.coroot' j (R.root j) = 2 := R.coroot_root_two j
    rw [hz] at he
    norm_num at he
  obtain ⟨d,hp,hd⟩ := real_killing_length _ (hr _) hn
  obtain ⟨k,hk⟩ := C.representative (RootPairing.weylGroup.ofIdx R j)
  have hs (x y : Dual ℝ X) :
      κ (C.Z (splitPull R (RootPairing.weylGroup.ofIdx R j) (x,0)))
        (C.Z (splitPull R (RootPairing.weylGroup.ofIdx R j) (y,0))) =
        κ (C.Z (x,0)) (C.Z (y,0)) := by
    rw [hκ,hκ,C.hZ,C.hZ,C.hZ,C.hZ,← hk,← hk,
      Osborne.killing_transport,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  refine ⟨d,hp,fun μ ↦ ?_⟩
  have he := split_coroot_dual R j C.Z κ ha hc hs (C.metric_dual.choose μ)
  unfold κ at he
  rw [hd,LieModule.traceForm_comm] at he
  change 2 * κ (C.Z (C.metric_dual.choose μ,0)) (C.Z (R.coroot' j,0)) = _ at he
  rw [hκ,C.hZ,C.hZ,C.metric_dual.choose_spec.1] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_mul]
  exact he

end Langlands.RealCoveringGroups.StandardIntegral
