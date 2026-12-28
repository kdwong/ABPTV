import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LiftRadicalBrackets
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralPart

/-! # The central projection and Levi projection agree on a parabolic -/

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

variable {p' : Type*} [LieRing p'] [LieAlgebra ℂ p'] {A' : Splitting e p'}
  {a : l} {j : g →ₗ⁅ℂ⁆ g₁} {n : l →ₗ⁅ℂ⁆ l₁}


set_option maxHeartbeats 1200000 in
/-- The projection onto the added central ideal factors through the Levi projection.

Blueprint: harish_chandra.central_parabolic_part
-/
theorem ParabolicProjection.central_part (p₀ : ParabolicProjection r s B A)
    (hr : IsCentralSplitting P₁ P r j) (he : ∀ Y, e₁.b (n Y) = j (e.b Y))
    (he' : ∀ X, r (e₁.b X) = e.b (s X)) (ho : Opposite A A' a) (X : p₁) :
    centralPart r j (B.j X) = e₁.b (centralPart s n (B.r X)) := by
  obtain ⟨Y,hY⟩ := p₀.bracket_onto hr he ho (X - B.t (B.r X))
    (by rw [map_sub,B.rt,sub_self])
  have hh : centralPart r j (B.j (X - B.t (B.r X))) = 0 := by
    rw [← hY,B.j.map_lie,hr.part_bracket]
  rw [map_sub,B.jt,map_sub,sub_eq_zero] at hh
  rw [hh]
  change e₁.b _ - j (r (e₁.b _)) = e₁.b (_ - n (s _))
  rw [map_sub,he,he',LinearMap.id_apply]

end Langlands.HarishChandra.Parabolic
