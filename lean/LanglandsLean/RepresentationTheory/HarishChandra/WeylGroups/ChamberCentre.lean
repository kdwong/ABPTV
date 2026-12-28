import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootCentralizers
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.VanishingRestrictions

/-! # The centre of the Levi and the relative face of a restricted chamber -/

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
/-- A split Cartan direction annihilating the Levi roots centralizes the entire inducing algebra.

Blueprint: unitary_shimura.chamber_centre
-/
theorem CartanChamber.central [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic]
    [R.IsReduced] [R.flip.IsReduced] (ha : ∀ U : l, ⁅a,U⁆ = 0)
    {y : Dual ℝ X} (hy : ∀ i ∈ J, y (R.root i) = 0) (U : l) : ⁅C.H₀ (y,0),U⁆ = 0 := by
  obtain ⟨h₁,h₂,_,hr⟩ := C.coordinates
  obtain ⟨B,hB⟩ := C.positive_base
  have hv (α : C.t.root) : α.val (C.Z (C.x,0)) = 0 → α.val (C.Z (y,0)) = 0 := by
    refine vanishing_restrictions (b := b) B (fun x ↦ C.Z (x,0)) h₁ h₂ ?_ C.hx hy (hr y) α
    intro k hk z hz
    change 0 ≤ (k.val (C.Z (z,0))).re
    rcases hB k hk with h | ⟨i,hi,c,hc,h⟩
    · rw [h z,Complex.zero_re]
    rw [h z,Complex.ofReal_re]
    exact mul_nonneg hc (restricted_strict hz hi).le
  obtain ⟨W,hW⟩ := C.hj (e.b U)
  have h (v) : ⁅e.b (C.H₀ (v,0)),e.b U⁆ = C.j ⁅(C.Z (v,0) : C.s),W⁆ := by
    rw [← C.hZ,C.j.map_lie,← sub_eq_zero,← lie_sub,← neg_eq_zero,lie_skew,hW]
  have hx : ⁅(C.Z (C.x,0) : C.s),W⁆ = 0 := by
    apply C.injective
    rw [← h,C.h₀,← e.b.map_lie,ha,map_zero,map_zero]
  apply e.faithful
  rw [e.b.map_lie,h,root_centralizer_mono _ _ hv W hx,map_zero,map_zero]

end Langlands.RealCoveringGroups.StandardIntegral
