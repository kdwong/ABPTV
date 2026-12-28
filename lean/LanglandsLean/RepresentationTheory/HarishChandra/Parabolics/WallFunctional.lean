import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallDirection

/-! # Reduction of the outer character to one split coordinate -/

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

/-- A functional annihilating all brackets annihilates their span.

Blueprint: harish_chandra.wall_functional
-/
theorem annihilates_derived {f : Dual ℂ l} (hf : ∀ X Y : l, f ⁅X,Y⁆ = 0) :
    ∀ X ∈ derivedSeries ℂ l 1, f X = 0 := by
  have he : (derivedSeries ℂ l 1).toSubmodule =
      Submodule.span ℂ {⁅x,y⁆ | (x : l) (y : l)} := coe_derivedSeries_one_eq ℂ l
  have h : (derivedSeries ℂ l 1).toSubmodule ≤ LinearMap.ker f := by
    rw [he]
    apply Submodule.span_le.mpr
    rintro _ ⟨X,Y,rfl⟩
    exact hf X Y
  exact fun _ hX ↦ h hX

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {B : Splitting n p} {B' : Splitting n q}

/-- The relative direction accounts for the last possible component on the derived ideal.

Blueprint: harish_chandra.wall_functional
-/
theorem WallDirection.functional (W : WallDirection j n A α) (ho : Opposite B B' W.b)
    {F : Dual ℂ l} (hg : ∀ X, F ⁅n.b W.b,X⁆ = 0)
    (hm : ∀ X Y : m, F (n.b ⁅X,Y⁆) = 0) (hk : ∀ U, F (Q.embedding U) = 0)
    (hb : F (n.b W.b) = 0) : ∀ X ∈ derivedSeries ℂ l 1, F X = 0 := by
  refine ho.derived_vanishing hg fun X hX ↦ ?_
  obtain ⟨Y,hY,U,c,rfl⟩ := W.rank _ hX
  have hy : F (n.b Y) = 0 := annihilates_derived (f := F.comp n.b.toLinearMap) hm Y hY
  rw [map_add,map_add,map_smul,map_add,map_add,map_smul,hy,← n.compatible,hk,hb,smul_zero,
    add_zero,add_zero]

end Langlands.HarishChandra.Parabolic
