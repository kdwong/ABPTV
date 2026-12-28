import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeDirection
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientMultiplicities
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-! # Every relative hyperplane occurs in the split adjoint spectrum -/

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



variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

set_option maxHeartbeats 1700000 in
/-- Occurrence of a positive multiple of each relative wall form.

Blueprint: unitary_shimura.relative_occurrence
-/
theorem CartanChamber.relative_occurrence {ξ : X}
    (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0))) (t : ↥(relativeWalls R J ξ)) :
    ∃ V : g, V ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ μ,
      ⁅e.b (C.inducingDirection μ),V⁆ = ((c * t.val μ : ℝ) : ℂ) • V := by
  have := P.finite
  obtain ⟨j,hj,ht⟩ := (mem_relativeWalls R J ξ _).mp t.property
  have hp : 0 < finrank ℂ (S.oppositeWeightSpace (R.root j)) := by
    obtain ⟨i,hi,w,hw⟩ := exists_mem_support_weylGroupToPerm_eq b j
    obtain ⟨he,hp⟩ := C.radial_multiplicities hA {1} (by simp) (by simp)
    have hh := hp i hi
    rw [← he w,hw] at hh
    rw [SplitCartan.radialMultiplicity,Finset.sum_singleton,one_mul,one_smul ℝ,Nat.cast_pos] at hh
    exact hh
  obtain ⟨V,hV⟩ := finrank_pos_iff_exists_ne_zero.mp hp
  obtain ⟨d,hd,he⟩ := C.all_coroot_metric j
  refine ⟨V.val,fun hv ↦ hV (Subtype.ext hv),(2/d)*R.toLinearMap ξ (R.coroot j),
    (mul_pos (div_pos two_pos hd) hj).ne',fun μ ↦ ?_⟩
  let v := C.metric_dual.choose μ.val
  have hm : ⁅S.A v,V.val⁆ = -(v (R.root j) : ℂ) • V.val :=
    End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp V.property v)
  rw [hA,neg_lie,neg_smul,neg_inj] at hm
  have hn : 2 / d * R.toLinearMap ξ (R.coroot j) * t.val μ = v (R.root j) := by
    rw [← ht]
    change 2 / d * _ * ((R.toLinearMap ξ (R.coroot j))⁻¹ * R.toLinearMap μ.val (R.coroot j)) = _
    rw [mul_assoc,← mul_assoc (R.toLinearMap ξ (R.coroot j)),mul_inv_cancel₀ hj.ne',one_mul]
    rw [div_mul_eq_mul_div,he, mul_div_cancel_left₀ _ hd.ne']
  rw [hn]
  exact hm

end Langlands.RealCoveringGroups.StandardIntegral
