import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber

/-! # The minimal half trace in arbitrary restricted rank -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p q u : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {B : Splitting e q} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)

/-- The wall condition determines the half trace as soon as there is a simple
root. For the empty base the value is zero.

Blueprint: unitary_shimura.normalized_minimal_trace
-/
def CartanChamber.normalizedTrace : CartanChamber.{w₀} b J A a i N :=
  { C with
    r := if b.support.Nonempty then C.r else fun _ ↦ 0
    wallLevis := fun j ↦ by
      rw [if_pos (show b.support.Nonempty from ⟨j,j.property⟩)]
      exact C.wallLevis j }

end Langlands.RealCoveringGroups.StandardIntegral
