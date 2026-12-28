import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling
import Mathlib.Tactic.Abel

/-! # The split central directions in the abelianization of a Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {C m W : Type*} [Group C] [LieRing m] [LieAlgebra ℂ m] [HasCentralRadical ℂ m]
  [AddCommGroup W] [Module ℂ W] {M : HarishChandraPair C m}

set_option maxHeartbeats 1100000 in
/-- The derived algebra, compact centre, and negative centre exhaust a reductive algebra.

Blueprint: harish_chandra.central_anti
-/
theorem central_anti_decomposition (φ : m ≃ₗ⁅ℂ⁆ m) (hi : Function.Involutive φ)
    (hφ : ∀ X, φ X = X ↔ ∃ U, M.embedding U = X)
    (F : W →ₗ[ℂ] m)
    (hs : ∀ X ∈ center ℂ m, φ X = -X → ∃ z, X = F z)
    (X : m) : ∃ Y ∈ derivedSeries ℂ m 1, ∃ Z z, X = Y + M.embedding Z + F z := by
  have := M.finite
  obtain ⟨A,hA,Y,hY,rfl⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries ℂ m X
  have hB : φ A ∈ center ℂ m := by
    intro T
    obtain ⟨S,rfl⟩ := φ.surjective T
    change ⁅φ S,φ A⁆ = 0
    rw [← φ.map_lie,show ⁅S,A⁆ = 0 from hA S,map_zero]
  obtain ⟨Z,hZ⟩ := (hφ ((2 : ℂ)⁻¹ • (A + φ A))).mp (by rw [map_smul,map_add,hi,add_comm])
  obtain ⟨z,hz⟩ := hs ((2 : ℂ)⁻¹ • (A - φ A))
    ((center ℂ m).smul_mem _ ((center ℂ m).sub_mem hA hB))
    (by rw [map_smul,map_sub,hi,← smul_neg,neg_sub])
  exact ⟨Y,hY,Z,z,by
    rw [hZ,← hz,add_assoc,← smul_add,show A + φ A + (A - φ A) = A + A by abel,
      ← two_smul ℂ,inv_smul_smul₀ two_ne_zero,add_comm]⟩

end Langlands.HarishChandra.Parabolic
