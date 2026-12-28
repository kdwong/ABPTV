import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingStabilizer

/-! # The compact centralizer of the split grading -/

noncomputable section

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


variable [HasCentralRadical ℂ g] {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}
  {I : Type*} [Fintype I] {Z : I → P.group.Lie}

set_option maxHeartbeats 900000 in
/-- The symmetric decomposition and ordinary centralizer give the geometric
conditions on the affine line of characters.

Blueprint: unitary_shimura.chamber_stabilizer
-/
theorem CartanChamber.grading_properties
    (C : CartanChamber.{w₀} b J A a i N)
    (S : SplitCartan P b Z) {x : Dual ℝ X} (hx : S.A x = -e.b a)
    (hs : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h) :
    (∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0) ∧
    (∀ k, (∀ X, killingForm ℂ g (e.b a) (P.adjoint k X) =
      killingForm ℂ g (e.b a) X) → ∃ h, k = e.i h) ∧
    ∃ s : Submodule ℂ g, (∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y) ∧
      ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z := by
  have ha : e.b a ∈ S.p := by
    have h := S.sub (S.split x)
    rwa [hx,Submodule.neg_mem_iff] at h
  have hd : e.b a ∈ derivedSeries ℂ g 1 := by
    have h := Osborne.semisimple_image C.j (C.Z (C.x,0) : C.s)
    rw [C.hZ,C.h₀] at h
    exact h
  exact ⟨S.orthogonal _ ha,fun k he ↦ hs k ((Osborne.killing_stabilizer P k _ hd).mp he),
    S.p,S.decompose,S.bracket⟩

end Langlands.RealCoveringGroups.StandardIntegral
