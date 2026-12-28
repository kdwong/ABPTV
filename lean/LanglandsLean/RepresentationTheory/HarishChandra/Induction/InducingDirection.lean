import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberMetric
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylLeviChamber

/-! # The inducing direction determined by the real Killing form -/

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
variable [Finite ι] [R.IsRootSystem] [R.IsCrystallographic]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1400000 in
/-- The unique split direction dual to a real weight of the relative parameter space.

Blueprint: unitary_shimura.inducing_direction
-/
def CartanRootData.inducingDirection : leviSpace R J →ₗ[ℝ] l where
  toFun μ := C.H₀ (C.metric_dual.choose μ.val,0)
  map_add' μ ν := by
    have ha := C.coordinates.1
    have h₁ (y z) : C.Z (y+z,0) = C.Z (y,0) + C.Z (z,0) :=
      sub_eq_iff_eq_add.mp (by rw [← ha,add_sub_cancel_right])
    apply e.faithful
    change e.b (C.H₀ (C.metric_dual.choose (μ.val + ν.val),0)) =
      e.b (C.H₀ (C.metric_dual.choose μ.val,0) + C.H₀ (C.metric_dual.choose ν.val,0))
    rw [map_add,map_add,← C.hZ,← C.hZ,← C.hZ,h₁]
    exact map_add C.j _ _
  map_smul' r μ := by
    have hc := C.coordinates.2.1
    apply e.faithful
    change e.b (C.H₀ (C.metric_dual.choose (r • μ.val),0)) =
      e.b ((r : ℂ) • C.H₀ (C.metric_dual.choose μ.val,0))
    rw [map_smul,map_smul,← C.hZ,← C.hZ,hc]
    exact map_smul C.j _ _

end

section

variable (C : CartanPresentation b J A a i N)
variable [Finite ι] [R.IsRootSystem] [R.IsCrystallographic]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The same split direction in the presence of auxiliary Iwasawa choices.

Blueprint: unitary_shimura.inducing_direction
-/
def CartanPresentation.inducingDirection : leviSpace R J →ₗ[ℝ] l :=
  C.toCartanRootData.inducingDirection

end

variable (C : CartanChamber.{w₀} b J A a i N)
variable [Finite ι] [R.IsRootSystem] [R.IsCrystallographic]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1400000 in
/-- The unique split direction dual to a real weight of the relative parameter space.

Blueprint: unitary_shimura.inducing_direction
-/
def CartanChamber.inducingDirection : leviSpace R J →ₗ[ℝ] l :=
  C.toCartanPresentation.inducingDirection

end Langlands.RealCoveringGroups.StandardIntegral
