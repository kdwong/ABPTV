import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralAction

/-! # Inflation through a projection of pairs -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {r : g₁ →ₗ⁅ℂ⁆ g}

/-- A Lie projection inducing the identity on the common algebraic compact group.

Blueprint: harish_chandra.pair_projection
-/
structure IsPairProjection (P₁ : HarishChandraPair K g₁) (P : HarishChandraPair K g)
    (r : g₁ →ₗ⁅ℂ⁆ g) : Prop where
  onto : Function.Surjective r
  group : P₁.group = P.group
  compact : ∀ Y, r (P₁.embedding Y) = P.embedding (group ▸ Y)
  adjoint : ∀ k X, r (P₁.adjoint k X) = P.adjoint k (r X)

private theorem same_group_differential {G G' : ComplexAffineGroup K}
    (he : G' = G) (Y : G'.Lie) (T : End ℂ V)
    (h : G.HasDifferential ρ (he ▸ Y) T) : G'.HasDifferential ρ Y T := by
  subst G
  exact h

variable {P₁ : HarishChandraPair K g₁} {P : HarishChandraPair K g}

/-- The compact action and the scalar twist define an algebraic pair module.

Blueprint: harish_chandra.pair_projection
-/
theorem IsPairProjection.compatible (p : IsPairProjection P₁ P r) (h : IsGKModule P ρ σ)
    (c : LieCharacter ℂ g₁) (hc : ∀ k X, c (P₁.adjoint k X) = c X)
    (h₀ : ∀ Y, c (P₁.embedding Y) = 0) :
    IsGKModule P₁ ρ (centralAction r c σ) := by
  refine ⟨?_,?_,?_⟩
  · rw [p.group]
    exact h.1
  · intro k X v
    change ρ k (σ (r X) v + c X • v) = σ (r (P₁.adjoint k X)) (ρ k v) +
      c (P₁.adjoint k X) • ρ k v
    rw [map_add,map_smul,h.2.1,p.adjoint,hc]
  · intro Y
    have he : centralAction r c σ (P₁.embedding Y) = σ (P.embedding (p.group ▸ Y)) := by
      change σ (r (P₁.embedding Y)) + c (P₁.embedding Y) • LinearMap.id = _
      rw [p.compact,h₀,zero_smul,add_zero]
    rw [he]
    exact same_group_differential p.group Y _ (h.2.2 _)

end Langlands.HarishChandra
