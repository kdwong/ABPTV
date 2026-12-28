import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicStage
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalBrackets

/-! # Parabolic inverse images before a choice of inducing characters -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K H C g p q b l m : Type*} [Group K] [Group H] [Group C]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {e : PairEmbedding Q P} {e' : PairEmbedding M Q}
  {U : Splitting e₀ p} {A : Splitting e q} {B : Splitting e' b}
  {η : Ω → LieCharacter ℂ l} {ν μ : Ω → LieCharacter ℂ m}

/-- The compact inclusion, Levi projections and parabolic inverse image.

Blueprint: harish_chandra.inverse_parabolic
-/
def IsInverseParabolic (U : Splitting e₀ p) (A : Splitting e q) (B : Splitting e' b) : Prop :=
  e₀.i = e.i.comp e'.i ∧
    ∃ (c : p →ₗ⁅ℂ⁆ q) (s : p →ₗ⁅ℂ⁆ b), U.j = A.j.comp c ∧ U.r = B.r.comp s ∧
      (∀ X, A.r (c X) = B.j (s X)) ∧
      ∀ Y, A.r Y ∈ Set.range B.j → Y ∈ Set.range c

/-- Equality of the characters on the common Levi suffices.

Blueprint: harish_chandra.inverse_parabolic_stage
-/
theorem IsInverseParabolic.stage {b' : Type*} [LieRing b'] [LieAlgebra ℂ b']
    {B' : Splitting e' b'} {a : m} (h : IsInverseParabolic U A B)
    (ho : Opposite B B' a) (he : ∀ z X, μ z X = η z (e'.b X) + ν z X) :
    IsParabolicStage U A B μ η ν := by
  refine ⟨h.1,h.2,fun z Y ↦ ?_⟩
  have hh : η z (B.j Y) = η z (e'.b (B.r Y)) :=
    ho.descend_form (f := (η z).toLinearMap) (fun Z ↦ lieCharacter_apply_lie _ _ _) Y
  rw [hh,he]

end Langlands.HarishChandra.Parabolic
