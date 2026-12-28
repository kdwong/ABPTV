import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedCompactSum

/-! # Lifting a parabolic splitting through a central projection -/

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

set_option maxHeartbeats 2600000 in
/-- A fixed central direction in the Levi may be adjoined in every chamber.

Blueprint: harish_chandra.central_lift
-/
theorem central_lift (hr : IsCentralSplitting P₁ P r j) (hs : IsCentralSplitting Q₁ Q s n)
    (hj : ∀ Y, e₁.b (n Y) = j (e.b Y)) (he : ∀ X, r (e₁.b X) = e.b (s X))
    (hk : ∀ X, r X = 0 → ∃ Y, e₁.b Y = X)
    (hf : ∀ k, Q.adjoint k a = a) (ha : ∀ Z : l, ⁅a,Z⁆ = 0)
    (hA : A.IsGradedBy a) :
    ∃ S : LieSubalgebra ℂ g₁, ∃ B : Splitting e₁ S, B.IsGradedBy (n a) ∧
      Nonempty (ParabolicProjection r s B A) := by
  have hf' (k) : Q₁.adjoint k (n a) = n a := by rw [hs.equivariant,hf]
  have ha' (Z : l₁) : ⁅n a,Z⁆ = 0 := by
    have h := hs.central _ (hs.part_kernel Z) (n a)
    change ⁅Z - n (s Z),n a⁆ = 0 at h
    rw [sub_lie,← n.map_lie,← lie_skew (s Z) a,ha,neg_zero,map_zero,sub_zero] at h
    rw [← lie_skew (n a) Z,h,neg_zero]
  have hsum (X : g₁) : ∃ Y U, X - P₁.embedding U - e₁.b Y ∈ positivePart (e₁.b (n a)) := by
    obtain ⟨W,Z,hX⟩ := A.sum (r X)
    obtain ⟨V,hV⟩ := hk _ (hr.part_kernel X)
    obtain ⟨U,hU⟩ := hr.compact_section Z
    refine ⟨n (A.r W) + V,U,?_⟩
    have ht : X - P₁.embedding U - e₁.b (n (A.r W) + V) = j (A.j W - e.b (A.r W)) := by
      rw [map_add,hj,hU,hV,map_sub]
      change X - j (P.embedding Z) - (j (e.b (A.r W)) + (X - j (r X))) = _
      rw [hX,map_add]
      abel
    rw [ht,hj]
    exact positivePart_map j ((hA.projection W _).mp rfl)
  have hcap (Y U) (hY : P₁.embedding U - e₁.b Y ∈ positivePart (e₁.b (n a))) :
      ∃ Z, e₁.di Z = U := by
    have h := positivePart_map r hY
    rw [map_sub,hr.compact,he,he,hs.right] at h
    obtain ⟨X,hX,_⟩ := (hA _ _).mpr h
    obtain ⟨Z,_,hZ⟩ := A.intersection X _ hX
    obtain ⟨V,hV⟩ := hs.compact_section Z
    refine ⟨V,P₁.injective ?_⟩
    rw [e₁.compatible,hV,hj,← e.compatible,hZ,← hr.compact,hr.preserves]
  obtain ⟨S,B,hB,hS,hp⟩ := graded_compact_sum e₁ hf' ha' hsum hcap
  have hb : B.IsGradedBy (n a) := by
    intro X Y
    rw [hB]
    constructor
    · rintro ⟨Z,rfl,hZ⟩
      exact (hp Z Y).mp hZ
    intro h
    let Z : S := ⟨X,(hS X).mpr ⟨Y,h⟩⟩
    exact ⟨Z,rfl,(hp Z Y).mpr h⟩
  exact ⟨S,B,hb,hA.central_projection hb hr he (hs.right a)⟩

end Langlands.HarishChandra.Parabolic
