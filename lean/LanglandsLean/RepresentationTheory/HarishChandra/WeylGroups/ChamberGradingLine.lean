import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberStabilizer
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GradingLine

/-! # Restriction of an affine parameter family to its grading line -/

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

/-- The character line for the grading direction has the required slope,
compact orthogonality, stabilizer and symmetric decomposition.

Blueprint: unitary_shimura.chamber_grading_line
-/
theorem CartanChamber.grading_line
    (C : CartanChamber.{w₀} b J A a i N)
    (S : SplitCartan P b Z) {x : Dual ℝ X} (hx : S.A x = -e.b a)
    (hs : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {ν : Ω → LieCharacter ℂ l} (w : Ω)
    (hslope : ∀ Y, killingForm ℂ g (e.b a) (e.b Y) = ν w Y - ν 0 Y)
    (haff : ∀ Y, ∃ f : Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z) :
    IsGradingLine e a (fun t : ℂ ↦ ν (t • w)) := by
  obtain ⟨hk,hl,hθ⟩ := C.grading_properties S hx hs
  refine ⟨?_,?_,hk,hl,hθ⟩
  · intro Y
    obtain ⟨f,hf⟩ := haff Y
    refine ⟨f w • LinearMap.id,fun z ↦ ?_⟩
    rw [zero_smul,hf,map_smul,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,
      smul_eq_mul,mul_comm]
  intro Y
  rw [one_smul,zero_smul,hslope]

end Langlands.RealCoveringGroups.StandardIntegral
