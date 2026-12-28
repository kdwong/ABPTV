import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootCentralizers
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.VanishingRestrictions
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.AmbientRepresentatives
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RegularToInterior

/-! # The centralizer of any regular split element -/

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

section

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 1900000 in
/-- Every interior split element determines the full split centralizer.

Blueprint: unitary_shimura.regular_centralizer
-/
theorem CartanRootData.interior_centralizer {x : Dual ℝ X}
    (hx : ∀ j ∈ b.support, 0 < x (R.root j))
    {V : g} (hv : ⁅e.b (C.H₀ (x,0)),V⁆ = 0) (y : Dual ℝ X) :
    ⁅e.b (C.H₀ (y,0)),V⁆ = 0 := by
  obtain ⟨h₁,h₂,_,hr⟩ := C.coordinates
  obtain ⟨B,hB⟩ := C.positive_base
  have hp : IsParabolicallyPositive R.flip b.flip ∅ x :=
    ⟨Set.empty_subset _,fun _ he ↦ he.elim,fun j hj _ ↦ hx j hj⟩
  have h₀ (α : C.t.root) : α.val (C.Z (x,0)) = 0 → α.val (C.Z (y,0)) = 0 := by
    refine vanishing_restrictions (b := b) B (fun z ↦ C.Z (z,0)) h₁ h₂ ?_ hp
      (fun _ h ↦ h.elim) (hr y) α
    intro k hk z hz
    change 0 ≤ (k.val (C.Z (z,0))).re
    rcases hB k hk with h | ⟨i,hi,c,hc,h⟩
    · rw [h z,Complex.zero_re]
    rw [h z,Complex.ofReal_re]
    exact mul_nonneg hc (restricted_strict hz hi).le
  obtain ⟨W,hW⟩ := C.hj V
  have h (v) : ⁅e.b (C.H₀ (v,0)),V⁆ = C.j ⁅(C.Z (v,0) : C.s),W⁆ := by
    rw [← C.hZ,C.j.map_lie,← sub_eq_zero,← lie_sub,← neg_eq_zero,lie_skew,hW]
  have ht : ⁅(C.Z (x,0) : C.s),W⁆ = 0 := C.injective (by rw [← h,hv,map_zero])
  rw [h,root_centralizer_mono _ _ h₀ W ht,map_zero]

set_option maxHeartbeats 1500000 in
/-- Weyl transport gives the same centralizer at any regular split direction.

Blueprint: unitary_shimura.regular_centralizer
-/
theorem CartanRootData.regular_centralizer {x : Dual ℝ X}
    (hx : ∀ i, x (R.root i) ≠ 0) {V : g} (hv : ⁅e.b (C.H₀ (x,0)),V⁆ = 0)
    (y : Dual ℝ X) : ⁅e.b (C.H₀ (y,0)),V⁆ = 0 := by
  obtain ⟨w,hw⟩ := regular_to_interior b hx
  obtain ⟨k,hk⟩ := C.representative w
  have ha (z) : P.adjoint k (e.b (C.H₀ (z,0))) =
      e.b (C.H₀ (z.comp (R.weylGroupRootRep w),0)) := by
    rw [hk]
    simp only [splitPull,LinearMap.zero_comp]
  have he : ⁅e.b (C.H₀ (x.comp (R.weylGroupRootRep w),0)),P.adjoint k V⁆ = 0 := by
    rw [← ha,← P.map_lie,hv,map_zero]
  have h := C.interior_centralizer hw he (y.comp (R.weylGroupRootRep w))
  rw [← ha,← P.map_lie] at h
  simpa only [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,map_zero] using
    congrArg (P.adjoint k⁻¹) h

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.regular_centralizer
-/
theorem CartanPresentation.interior_centralizer {x : Dual ℝ X}
    (hx : ∀ j ∈ b.support, 0 < x (R.root j))
    {V : g} (hv : ⁅e.b (C.H₀ (x,0)),V⁆ = 0) (y : Dual ℝ X) :
    ⁅e.b (C.H₀ (y,0)),V⁆ = 0 :=
  C.toCartanRootData.interior_centralizer hx hv y

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.regular_centralizer
-/
theorem CartanPresentation.regular_centralizer {x : Dual ℝ X}
    (hx : ∀ i, x (R.root i) ≠ 0) {V : g} (hv : ⁅e.b (C.H₀ (x,0)),V⁆ = 0)
    (y : Dual ℝ X) : ⁅e.b (C.H₀ (y,0)),V⁆ = 0 :=
  C.toCartanRootData.regular_centralizer hx hv y

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.regular_centralizer
-/
theorem CartanChamber.interior_centralizer {x : Dual ℝ X}
    (hx : ∀ j ∈ b.support, 0 < x (R.root j))
    {V : g} (hv : ⁅e.b (C.H₀ (x,0)),V⁆ = 0) (y : Dual ℝ X) :
    ⁅e.b (C.H₀ (y,0)),V⁆ = 0 :=
  C.toCartanPresentation.interior_centralizer hx hv y

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.regular_centralizer
-/
theorem CartanChamber.regular_centralizer {x : Dual ℝ X}
    (hx : ∀ i, x (R.root i) ≠ 0) {V : g} (hv : ⁅e.b (C.H₀ (x,0)),V⁆ = 0)
    (y : Dual ℝ X) : ⁅e.b (C.H₀ (y,0)),V⁆ = 0 :=
  C.toCartanPresentation.regular_centralizer hx hv y

end Langlands.RealCoveringGroups.StandardIntegral
