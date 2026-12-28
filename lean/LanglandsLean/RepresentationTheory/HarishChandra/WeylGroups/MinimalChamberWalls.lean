import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallConstruction

/-! # The minimal wall families required for the ordinary Weyl descent -/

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

set_option maxHeartbeats 1300000 in
/-- The semisimple Cartan lift places every split element in the derived algebra.

Blueprint: unitary_shimura.minimal_chamber_walls
-/
theorem CartanChamber.minimal_walls [HasCentralRadical ℂ g]
    (C : CartanChamber.{w₀} b J A a i N) (j : b.support) :
    Nonempty (MinimalWall.{w₀} P i (fun y ↦ e.b (C.H₀ y)) C.r
      (splitPull R (RootPairing.weylGroup.ofIdx R j))) := by
  obtain ⟨F⟩ := C.wallLevis j
  apply F.minimal_wall
  intro y
  rw [← C.hZ]
  exact Osborne.semisimple_image C.j _

end Langlands.RealCoveringGroups.StandardIntegral
