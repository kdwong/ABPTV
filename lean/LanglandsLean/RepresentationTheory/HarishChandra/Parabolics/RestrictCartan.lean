import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairEmbedding
import Mathlib.Tactic.Abel

/-! # Restriction of a Cartan involution to a Levi subalgebra -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000 in
/-- The involution on the centralizer of a reversed element.

Blueprint: harish_chandra.restrict_cartan
-/
theorem restrict_cartan {A : g} (hz : ∀ X : g, ⁅A,X⁆ = 0 ↔ ∃ Y, e.b Y = X)
    (hk : ∀ X U, e.b X = P.embedding U → ∃ Z, e.di Z = U)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : θ A = -A) :
    ∃ φ : l ≃ₗ⁅ℂ⁆ l, Function.Involutive φ ∧ (∀ X, e.b (φ X) = θ (e.b X)) ∧
      ∀ X, φ X = X ↔ ∃ U, Q.embedding U = X := by
  have hs (X : l) : ∃ Y, e.b Y = θ (e.b X) := by
    apply (hz _).mp
    have h := congrArg θ ((hz _).mpr ⟨X,rfl⟩)
    rwa [θ.map_lie,ht,neg_lie,map_zero,neg_eq_zero] at h
  choose f hf using hs
  have h₂ : Function.Involutive f := fun X ↦ e.faithful (by rw [hf,hf,hi])
  let φ : l ≃ₗ⁅ℂ⁆ l :=
    { toFun := f
      map_add' := fun X Y ↦ e.faithful (by rw [hf,map_add,map_add,map_add,hf,hf])
      map_smul' := fun c X ↦ e.faithful (by
        change e.b (f (c • X)) = e.b (c • f X)
        rw [hf,map_smul,map_smul,map_smul,hf])
      map_lie' := fun {X Y} ↦ e.faithful (by
        rw [hf,e.b.map_lie,θ.map_lie,e.b.map_lie,hf,hf])
      invFun := f
      left_inv := h₂
      right_inv := h₂ }
  refine ⟨φ,h₂,hf,fun X ↦ ?_⟩
  change f X = X ↔ _
  rw [← e.faithful.eq_iff,hf,hθ]
  constructor
  · rintro ⟨U,hU⟩
    obtain ⟨Z,hZ⟩ := hk X U hU.symm
    exact ⟨Z,e.faithful (by rw [← e.compatible,hZ,hU])⟩
  rintro ⟨U,rfl⟩
  exact ⟨e.di U,e.compatible U⟩

/-- The involution eigenspaces give the Cartan sum and the compact bracket inclusion.

Blueprint: harish_chandra.restrict_cartan
-/
theorem cartan_components (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X) :
    ∃ s : Submodule ℂ g, (∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y) ∧
      ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z := by
  let s := LinearMap.ker (θ.toLinearMap + LinearMap.id)
  have hs (x) : x ∈ s ↔ θ x = -x := by
    change θ x + x = 0 ↔ _
    exact eq_neg_iff_add_eq_zero.symm
  refine ⟨s,fun X ↦ ?_,fun X hx Y hy ↦ ?_⟩
  · obtain ⟨U,hU⟩ := (hθ ((2 : ℂ)⁻¹ • (X + θ X))).mp (by rw [map_smul,map_add,hi,add_comm])
    refine ⟨U,(2 : ℂ)⁻¹ • (X - θ X),(hs _).mpr ?_,?_⟩
    · rw [map_smul,map_sub,hi,← smul_neg,neg_sub]
    rw [hU,← smul_add,show X + θ X + (X - θ X) = X + X by abel,← two_smul ℂ,
      inv_smul_smul₀ two_ne_zero]
  obtain ⟨U,hu⟩ := (hθ ⁅X,Y⁆).mp
    (by rw [θ.map_lie,(hs _).mp hx,(hs _).mp hy,neg_lie,lie_neg,neg_neg])
  exact ⟨U,hu.symm⟩

end Langlands.HarishChandra.Parabolic
