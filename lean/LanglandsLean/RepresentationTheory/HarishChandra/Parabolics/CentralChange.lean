import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralPositive
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph

/-! # A lifted parabolic is independent of the choice of grading in the original chamber -/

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
  {a : l} {b : l₁} {j : g →ₗ⁅ℂ⁆ g₁} {n : l →ₗ⁅ℂ⁆ l₁}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
/-- The two graded graphs agree if they agree after central projection.

Blueprint: harish_chandra.central_change
-/
theorem Splitting.IsGradedBy.central_change (hB : B.IsGradedBy b)
    (hr : IsCentralSplitting P₁ P r j) (he : ∀ X, r (e₁.b X) = e.b (s X))
    (hA : A.IsGradedBy (s b)) {b' : l₁} (hA' : A.IsGradedBy (s b')) :
    B.IsGradedBy b' := by
  have hh (z : l₁) (h : A.IsGradedBy (s z)) (X : g₁) :
      X ∈ positivePart (e₁.b z) ↔ j (r X) = X ∧ (∃ Y, A.j Y = r X ∧ A.r Y = 0) := by
    rw [h,map_zero,sub_zero,← he]
    constructor
    · intro hx
      exact ⟨hr.positive_section hx,positivePart_map r hx⟩
    rintro ⟨hX,hY⟩
    rw [← hX]
    exact hr.positive_lift hY
  intro X Y
  rw [hB,hh b hA,hh b' hA']

end Langlands.HarishChandra.Parabolic
