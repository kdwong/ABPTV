import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallSquare
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallCharacterInvariance
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitTwist

/-! # The character extending in the directions parallel to a relative wall -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m Ω : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {A : Ω →ₗ[ℂ] m}

variable {H l : Type*} [Group H] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair H l} {e₀ : PairEmbedding M P}
  {j : PairEmbedding Q P} {n : PairEmbedding M Q} {α : Dual ℂ Ω}

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {B : Splitting n p} {B' : Splitting n q}
  (W : WallDirection j n A α) (ho : Opposite B B' W.b)

include ho

set_option quotPrecheck false
local notation "r₀" => ((W.p / W.q : ℝ) : ℂ)


set_option maxHeartbeats 1500000 in
/-- Removing the contribution of the relative split line gives a character
of the larger Levi. It vanishes on the compact Lie algebra.

Blueprint: harish_chandra.outer_wall_character
-/
theorem WallDirection.outer_character [HasCentralRadical ℂ l] (h : IsSplitFamily e A)
    (he : ∀ X, e.b X = j.b (n.b X))
    (hK : ∀ k z, Q.adjoint k (n.b (A z) - α z • n.b W.b) = n.b (A z) - α z • n.b W.b) :
    ∃ η : Ω → LieCharacter ℂ l,
      (∀ z k X, η z (Q.adjoint k X) = η z X) ∧ (∀ z U, η z (Q.embedding U) = 0) ∧
      ∀ z Y, η z Y = killingForm ℂ g (e.b (A z)) (j.b Y) -
        α z * killingForm ℂ l (n.b (r₀ • W.b)) Y := by
  let F (z : Ω) : Dual ℂ l := (killingForm ℂ g (e.b (A z))).comp j.b.toLinearMap -
    α z • killingForm ℂ l (n.b (r₀ • W.b))
  have hf (z : Ω) (Y : l) : F z Y = killingForm ℂ g (e.b (A z)) (j.b Y) -
      α z * killingForm ℂ l (n.b (r₀ • W.b)) Y := rfl
  have hk (z : Ω) (U : Q.group.Lie) : F z (Q.embedding U) = 0 := by
    rw [hf,← j.compatible,h.compact,map_smul,map_smul,LinearMap.smul_apply,W.compact,
      smul_zero,mul_zero,sub_zero]
  have hg (z : Ω) (X : m) (Y : l) : F z ⁅n.b X,Y⁆ = 0 := by
    have hg' : killingForm ℂ g (e.b (A z)) (j.b ⁅n.b X,Y⁆) = 0 := by
      rw [j.b.map_lie,← he,killingForm,← LieModule.traceForm_apply_lie_apply,
        ← e.b.map_lie,h.central,map_zero,map_zero,LinearMap.zero_apply]
    have hl' : killingForm ℂ l (n.b (r₀ • W.b)) ⁅n.b X,Y⁆ = 0 := by
      rw [killingForm,← LieModule.traceForm_apply_lie_apply,← n.b.map_lie,smul_lie,
        ho.central,smul_zero,map_zero,map_zero,LinearMap.zero_apply]
    rw [hf,hg',hl',mul_zero,sub_zero]
  have hb (z : Ω) : F z (n.b W.b) = 0 := by
    rw [hf,he,(W.scaled z).2,sub_self]
  have hd (z : Ω) := W.functional ho (hg z W.b)
    (fun X Y ↦ by rw [n.b.map_lie,hg]) (hk z) (hb z)
  let η (z : Ω) : LieCharacter ℂ l := ⟨F z,fun {X Y} ↦ by
    have hh : ⁅X,Y⁆ ∈ derivedSeries ℂ l 1 := by
      rw [derivedSeries_def,derivedSeriesOfIdeal_succ,derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top X) (LieSubmodule.mem_top Y)
    change F z ⁅X,Y⁆ = ⁅F z X,F z Y⁆
    rw [hd z _ hh,Ring.lie_def,mul_comm,sub_self]⟩
  refine ⟨η,fun z k X ↦ ?_,hk,hf⟩
  exact W.character_invariance z (α z) r₀ (F z)
    (fun Y ↦ by rw [hf,he]) (hd z) (fun k ↦ hK k z) k X

end Langlands.HarishChandra.Parabolic
