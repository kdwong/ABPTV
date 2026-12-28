import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCartanForm
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompatibleCartans
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingWeight

/-! # The restricted weight attached to the grading of a parabolic -/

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

set_option maxHeartbeats 2100000 in
/-- The unique real Killing weight with the prescribed positive simple pairings.

Blueprint: unitary_shimura.chamber_grading
-/
theorem CartanChamber.grading [Finite ι] [R.IsRootSystem] [R.IsCrystallographic] :
    ∃! ζ, IsParabolicallyPositive R b J (R.toLinearMap ζ) ∧
      ∀ y, killingForm ℂ g (e.b a) (e.b (C.H₀ y)) = splitValue y ζ := by
  have := P.finite
  obtain ⟨ha,hc,he,hr⟩ := C.coordinates
  obtain ⟨B,hB⟩ := C.positive_base
  let κ := LieModule.traceForm ℂ C.t C.s
  have ht (y) : killingForm ℂ g (e.b a) (e.b (C.H₀ y)) = κ (C.Z (C.x,0)) (C.Z y) := by
    rw [← congrArg e.b C.h₀,← C.hZ,← C.hZ]
    exact ideal_killing C.j C.injective C.hj _ _
  have hd (l : b.support) : ∃ d : ℝ, 0 < d ∧
      2 * κ (C.Z (C.x,0)) (C.Z (R.coroot' l,0)) = (d : ℂ) * (C.x (R.root l) : ℂ) := by
    obtain ⟨d,hp,h⟩ := restricted_length (b := b) B C.Z hB C.restricted l
    obtain ⟨W⟩ := C.wallLevis l
    have h₁ := split_reflection_isometry (R := R) C.j C.injective C.hj C.Z C.hZ l W
    have h₂ := split_coroot_dual R l C.Z κ ha hc h₁ C.x
    refine ⟨d,hp,?_⟩
    unfold κ at h₂ ⊢
    rw [LieModule.traceForm_comm,h₂,h]
  obtain ⟨ζ,⟨hp,hζ⟩,hu⟩ := grading_weight C.Z κ ha hc he
    (fun y ↦ real_cartan_form _ _ (hr C.x) (hr y)) hd C.hx
  exact ⟨ζ,⟨hp,fun y ↦ (ht y).trans (hζ y)⟩,
    fun z hz ↦ hu z ⟨hz.1,fun y ↦ (ht y).symm.trans (hz.2 y)⟩⟩

end Langlands.RealCoveringGroups.StandardIntegral
