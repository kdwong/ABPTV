import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralParabolicPart

/-! # Simultaneous scalar contribution of an added split centre -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l l₁ g g₁ : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₁] [LieAlgebra ℂ l₁]
  [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H l₁} {e₁ : PairEmbedding Q₁ P₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {s : l₁ →ₗ⁅ℂ⁆ l} {j : g →ₗ⁅ℂ⁆ g₁} {n : l →ₗ⁅ℂ⁆ l₁}
  {ι Ω : Type*} {u v : ι → Type*}
  [∀ i, LieRing (u i)] [∀ i, LieAlgebra ℂ (u i)]
  [∀ i, LieRing (v i)] [∀ i, LieAlgebra ℂ (v i)]
  {A : ∀ i, Splitting e (u i)} {B : ∀ i, Splitting e₁ (v i)}

set_option maxHeartbeats 1300000 in
/-- Extend the scalar correction to the ambient algebra, independently of the parabolic.

Blueprint: harish_chandra.central_inducing_character
-/
theorem central_inducing_character (hr : IsCentralSplitting P₁ P r j)
    (he : ∀ Y, e₁.b (n Y) = j (e.b Y)) (he' : ∀ X, r (e₁.b X) = e.b (s X))
    (hp : ∀ i, ParabolicProjection r s (B i) (A i))
    (hop : ∀ i, ∃ k a, Opposite (A i) (A k) a)
    (χ : LieCharacter ℂ l₁) (hs : ∀ X, χ (n X) = 0) (ν₁ : Ω → LieCharacter ℂ l₁) :
    ∃ c : Ω → LieCharacter ℂ g₁, (∀ z k X, c z (P₁.adjoint k X) = c z X) ∧
      (∀ z Y, c z (P₁.embedding Y) = 0) ∧
      ∀ i z X, c z ((B i).j X) = χ ((B i).r X) + ν₁ z ((B i).r X) -
        ν₁ z (n (s ((B i).r X))) := by
  obtain ⟨t,ht⟩ := e₁.b.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr e₁.faithful)
  have ht' (Y) : t (e₁.b Y) = Y := LinearMap.congr_fun ht Y
  choose c hc hc₀ hc' using fun z : Ω ↦
    hr.character ((χ.toLinearMap + (ν₁ z).toLinearMap).comp t)
  refine ⟨c,hc,hc₀,fun i z X ↦ ?_⟩
  obtain ⟨k,a,ha⟩ := hop i
  rw [hc',(hp i).central_part hr he he' ha,LinearMap.comp_apply,ht']
  change χ ((B i).r X - n (s ((B i).r X))) + ν₁ z ((B i).r X - n (s ((B i).r X))) = _
  rw [map_sub,hs,sub_zero,map_sub,add_sub_assoc]

end Langlands.HarishChandra.Parabolic
