import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetAction

/-! # Affine actions from a space of multipliers -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jet

variable {L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] {S T : L →ₗ[ℂ] End ℂ U}
  {q : U} {B : L →ₗ[ℂ] Dual ℂ L}

/-- Stability of the space of multipliers supplies both order estimates.

Blueprint: harish_chandra.jet_multipliers
-/
theorem IsAffineAction.of_multipliers
    (hs : ∀ X Y u, S X (S Y u) - S Y (S X u) = -S ⁅X,Y⁆ u)
    (ha : ∀ X Y u, (S+T) X ((S+T) Y u) - (S+T) Y ((S+T) X u) = -(S+T) ⁅X,Y⁆ u)
    (hc : ∀ X Y u, T X (T Y u) = T Y (T X u))
    (hq : ∀ X, T X q = 0) (hb : ∀ X Y, T X (S Y q) = B Y X • q)
    (R : Submodule ℂ (End ℂ U)) (ht : ∀ X, T X ∈ R)
    (hr : ∀ A ∈ R, ∃ c : ℂ, A q = c • q)
    (hd : ∀ A ∈ R, ∀ X, A * S X - S X * A ∈ R) : IsAffineAction S T q B := by
  refine ⟨hs,ha,hc,fun X n u hu ↦ ?_,fun X Y n u hu ↦ ?_⟩
  · simpa only [zero_smul,sub_zero] using scalar_on_order S q R hr hd n (ht X)
      ((hq X).trans (zero_smul ℂ q).symm) u hu
  · exact scalar_on_order S q R hr hd n (hd _ (ht X) Y)
      (by rw [LinearMap.sub_apply,End.mul_apply,End.mul_apply,hq,map_zero,sub_zero,hb]) u hu

end Langlands.HarishChandra.Jet
