import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfTraceChange

/-! # Compatible parabolic projections and the half trace -/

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

/-- Identical nilradicals under projection away from a central summand.

Blueprint: harish_chandra.parabolic_projection
-/
structure ParabolicProjection (r : g₁ →ₗ⁅ℂ⁆ g) (s : l₁ →ₗ⁅ℂ⁆ l)
    (B : Splitting e₁ p₁) (A : Splitting e p) where
  u : p₁ →ₗ⁅ℂ⁆ p
  inclusion : ∀ X, r (B.j X) = A.j (u X)
  levi : ∀ X, A.r (u X) = s (B.r X)
  radical : B.r.ker ≃ₗ[ℂ] A.r.ker
  restrict : ∀ v, (radical v).val = u v.val

/-- The normalization character is unchanged by projection.

Blueprint: harish_chandra.parabolic_projection
-/
theorem ParabolicProjection.trace (p : ParabolicProjection r s B A) (Y : p₁) :
    halfTrace A.r (p.u Y) = halfTrace B.r Y := by
  have ht : p.radical.conj (LieModule.toEnd ℂ p₁ B.r.ker Y) =
      LieModule.toEnd ℂ _ A.r.ker (p.u Y) := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨w,rfl⟩ := p.radical.surjective v
    change p.radical ((LieModule.toEnd ℂ p₁ B.r.ker Y) (p.radical.symm (p.radical w))) = _
    rw [p.radical.symm_apply_apply]
    apply Subtype.ext
    change (p.radical _).val = ⁅p.u Y,(p.radical w).val⁆
    rw [p.restrict,p.restrict]
    exact p.u.map_lie Y w.val
  change (1 / 2 : ℂ) * LinearMap.trace ℂ A.r.ker (LieModule.toEnd ℂ _ A.r.ker (p.u Y)) =
    (1 / 2 : ℂ) * LinearMap.trace ℂ B.r.ker (LieModule.toEnd ℂ p₁ B.r.ker Y)
  rw [← ht, LinearMap.trace_conj']

end Langlands.HarishChandra.Parabolic
