import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AllCorootMetric
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingMetric
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviSigns
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeWalls

/-! # Restricting the real split weights to the Levi parameter space -/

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



set_option maxHeartbeats 1350000 in
/-- An ambient root restricts either to zero or to a multiple of a normalized form.

Blueprint: unitary_shimura.relative_direction
-/
theorem CartanChamber.relative_direction {ξ : X}
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    {j : ι} (hj : b.IsPos j) {c : ℝ} (hc : c ≠ 0) :
    ∃ f : Dual ℝ (leviSpace R J),
      (f = 0 ∨ ∃ t : ↥(relativeWalls R J ξ), ∃ r : ℝ, r ≠ 0 ∧ f = r • t.val) ∧
      ∀ μ : leviSpace R J, c * (C.metric_dual.choose μ.val) (R.root j) = f μ := by
  obtain ⟨d,hd,he⟩ := C.all_coroot_metric j
  rcases (hξ.nonneg hj).eq_or_lt with hz|hp
  · refine ⟨0,Or.inl rfl,fun μ ↦ ?_⟩
    have h := he μ.val
    rw [levi_zero hξ hj hz.symm μ.property,mul_zero,eq_comm] at h
    rw [(mul_eq_zero.mp h).resolve_left hd.ne',mul_zero,LinearMap.zero_apply]
  let t : ↥(relativeWalls R J ξ) := ⟨relativeForm R J ξ j,
    (mem_relativeWalls _ _ _ _).mpr ⟨j,hp,rfl⟩⟩
  let r := (c * 2 / d) * R.toLinearMap ξ (R.coroot j)
  refine ⟨r • t.val,Or.inr ⟨t,r,mul_ne_zero
    (div_ne_zero (mul_ne_zero hc two_ne_zero) hd.ne') hp.ne',rfl⟩,fun μ ↦ ?_⟩
  change c * _ = r * ((R.toLinearMap ξ (R.coroot j))⁻¹ * R.toLinearMap μ.val (R.coroot j))
  dsimp only [r]
  rw [mul_assoc,← mul_assoc (R.toLinearMap ξ (R.coroot j)),mul_inv_cancel₀ hp.ne',one_mul]
  field_simp
  linear_combination -he μ.val

end Langlands.RealCoveringGroups.StandardIntegral
