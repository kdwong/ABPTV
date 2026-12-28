import LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralFamily

/-! # Inducing characters on the enlarged Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p₁ l l₁ g g₁ : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p₁] [LieAlgebra ℂ p₁]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₁] [LieAlgebra ℂ l₁]
  [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H l₁} {e₁ : PairEmbedding Q₁ P₁}
  {A : Splitting e p} {B : Splitting e₁ p₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {s : l₁ →ₗ⁅ℂ⁆ l}

/-- The character compatibility on the enlarged pair follows on every Levi.

Blueprint: harish_chandra.central_character
-/
theorem projected_character (L : IsPairProjection Q₁ Q s)
    (χ : LieCharacter ℂ l₁) (ν : LieCharacter ℂ l) (ν₁ : LieCharacter ℂ l₁)
    (c : LieCharacter ℂ g₁)
    (hχ : ∀ k Y, χ (Q₁.adjoint k Y) = χ Y) (hχ₀ : ∀ Y, χ (Q₁.embedding Y) = 0)
    (hν : ∀ k Y, ν (Q.adjoint k Y) = ν Y) (hν₀ : ∀ Y, ν (Q.embedding Y) = 0)
    (hc : ∀ k X, c (P₁.adjoint k X) = c X) (h₀ : ∀ Y, c (P₁.embedding Y) = 0)
    (ht : ∀ Y, c (B.j Y) = χ (B.r Y) + ν₁ (B.r Y) - ν (s (B.r Y))) :
    (∀ k Y, ν₁ (Q₁.adjoint k Y) = ν₁ Y) ∧ (∀ Y, ν₁ (Q₁.embedding Y) = 0) := by
  constructor
  · intro k Y
    obtain ⟨W,hw,hW⟩ := B.stable k (B.t Y)
    have hh := ht W
    rw [hw,hc,hW,B.rt,hχ,L.adjoint,hν,ht,B.rt] at hh
    exact (add_left_cancel (sub_left_inj.mp hh)).symm
  intro Y
  have hh := ht (B.t (Q₁.embedding Y))
  rw [B.jt,← e₁.compatible,h₀,B.rt,hχ₀,L.compact,hν₀,zero_add,sub_zero] at hh
  exact hh.symm

end Langlands.HarishChandra.Parabolic
