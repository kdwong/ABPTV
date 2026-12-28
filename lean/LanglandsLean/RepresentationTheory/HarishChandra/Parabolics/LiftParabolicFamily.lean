import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralLift
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralChange
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple

/-! # Lifting all the parabolics by the same central projection -/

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

variable {p₂ : Type*} [LieRing p₂] [LieAlgebra ℂ p₂] {B' : Splitting e₁ p₂}
  {I : Type*} {u : I → Type*} [∀ i, LieRing (u i)] [∀ i, LieAlgebra ℂ (u i)]
  {U : ∀ i, Splitting e (u i)}

set_option maxHeartbeats 2300000 in
/-- The two end parabolics force the central kernel into the Levi in every chamber.

Blueprint: harish_chandra.lift_parabolic_family
-/
theorem lift_parabolic_family (hr : IsCentralSplitting P₁ P r j) (hs : IsCentralSplitting Q₁ Q s n)
    (hj : ∀ Y, e₁.b (n Y) = j (e.b Y)) (he : ∀ X, r (e₁.b X) = e.b (s X))
    (ho : Opposite B B' b) (hop : ∀ i, ∃ k a, Opposite (U i) (U k) a) :
    ∃ (G : I → LieSubalgebra ℂ g₁) (D : ∀ i, Splitting e₁ (G i))
      (_ : ∀ i, ParabolicProjection r s (D i) (U i)),
      ∀ i z, (U i).IsGradedBy (s z) → (D i).IsGradedBy z := by
  have hk (X) (h : r X = 0) : ∃ Y, e₁.b Y = X := by
    obtain ⟨Y,hY⟩ := (ho.centralizer X).mp (by
      rw [← lie_skew (e₁.b b) X,hr.central X h,neg_zero])
    exact ⟨Y,hY.symm⟩
  have h (i) : ∃ (S : LieSubalgebra ℂ g₁) (V : Splitting e₁ S)
      (_ : ParabolicProjection r s V (U i)),
      ∀ z, (U i).IsGradedBy (s z) → V.IsGradedBy z := by
    obtain ⟨k,a,h⟩ := hop i
    obtain ⟨S,V,hV,⟨L⟩⟩ := central_lift hr hs hj he hk h.fixed h.central h.isGradedBy
    refine ⟨S,V,L,fun _ h' ↦ hV.central_change hr he ?_ h'⟩
    rw [hs.right]
    exact h.isGradedBy
  choose G D L hh using h
  exact ⟨G,D,L,hh⟩

end Langlands.HarishChandra.Parabolic
