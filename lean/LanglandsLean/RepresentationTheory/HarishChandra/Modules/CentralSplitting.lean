import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairProjection

/-! # A split central summand of an algebraic pair -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  {P₁ : HarishChandraPair K g₁} {P : HarishChandraPair K g}
  {r : g₁ →ₗ⁅ℂ⁆ g} {j : g →ₗ⁅ℂ⁆ g₁}

/-- A compatible section of a projection with pointwise fixed central kernel.

Blueprint: harish_chandra.central_splitting
-/
structure IsCentralSplitting (P₁ : HarishChandraPair K g₁) (P : HarishChandraPair K g)
    (r : g₁ →ₗ⁅ℂ⁆ g) (j : g →ₗ⁅ℂ⁆ g₁) : Prop extends IsPairProjection P₁ P r where
  right : ∀ X, r (j X) = X
  equivariant : ∀ k X, P₁.adjoint k (j X) = j (P.adjoint k X)
  preserves : ∀ Y, j (r (P₁.embedding Y)) = P₁.embedding Y
  central : ∀ Z, r Z = 0 → ∀ X : g₁, ⁅Z,X⁆ = 0
  fixed : ∀ Z, r Z = 0 → ∀ k, P₁.adjoint k Z = Z

/-- Projection onto the central kernel along the chosen section.

Blueprint: harish_chandra.central_splitting
-/
def centralPart (r : g₁ →ₗ⁅ℂ⁆ g) (j : g →ₗ⁅ℂ⁆ g₁) : End ℂ g₁ :=
  LinearMap.id - j.toLinearMap.comp r.toLinearMap

end Langlands.HarishChandra
