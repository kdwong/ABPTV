import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RestrictCartan

/-! # A split minimal Levi by restriction of a Cartan involution -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Parabolic

variable {C m I : Type*} [Group C] [LieRing m] [LieAlgebra ℂ m]
  {M : HarishChandraPair C m} {Y : I → m}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1100000 in
/-- The negative eigenspace and the compact algebra give the required split sum.

Blueprint: harish_chandra.split_levi_involution
-/
theorem split_levi_involution (φ : m ≃ₗ⁅ℂ⁆ m) (hi : Function.Involutive φ)
    (hφ : ∀ X, φ X = X ↔ ∃ U, M.embedding U = X)
    (ha : ∀ y (X : m), ⁅Y y,X⁆ = 0) (hf : ∀ k y, M.adjoint k (Y y) = Y y)
    (ht : ∀ y, φ (Y y) = -Y y) (hs : ∀ X, φ X = -X → ∃ y, X = Y y) :
    IsSplitLevi M Y := by
  refine ⟨ha,hf,fun X ↦ ?_,?_⟩
  · obtain ⟨U,hU⟩ := (hφ ((2 : ℂ)⁻¹ • (X + φ X))).mp (by rw [map_smul,map_add,hi,add_comm])
    obtain ⟨y,hy⟩ := hs ((2 : ℂ)⁻¹ • (X - φ X)) (by rw [map_smul,map_sub,hi,← smul_neg,neg_sub])
    refine ⟨U,y,?_⟩
    rw [hU,← hy,← smul_add,show X + φ X + (X - φ X) = X + X by abel,
      ← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  obtain ⟨q,hq⟩ := M.embedding.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr M.injective)
  refine ⟨q.comp ((2 : ℂ)⁻¹ • (LinearMap.id + φ.toLinearMap)),fun U ↦ ?_,fun y ↦ ?_⟩
  · change q ((2 : ℂ)⁻¹ • (M.embedding U + φ (M.embedding U))) = U
    rw [(hφ _).mpr ⟨U,rfl⟩,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
    exact LinearMap.congr_fun hq U
  change q ((2 : ℂ)⁻¹ • (Y y + φ (Y y))) = 0
  rw [ht,add_neg_cancel,smul_zero,map_zero]

end Langlands.HarishChandra.Parabolic
