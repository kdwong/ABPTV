import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralPositive
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph

/-! # A central projection identifies the nilradicals of the graded parabolics -/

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

set_option maxHeartbeats 2000000 in
/-- The graded graph identifies the map on the whole parabolic and on the radical.

Blueprint: harish_chandra.central_projection
-/
theorem Splitting.IsGradedBy.central_projection (hA : A.IsGradedBy a) (hB : B.IsGradedBy b)
    (hr : IsCentralSplitting P₁ P r j)
    (he : ∀ X, r (e₁.b X) = e.b (s X)) (hb : s b = a) :
    Nonempty (ParabolicProjection r s B A) := by
  have hl (X : p₁) : ∃ Y, A.j Y = r (B.j X) ∧ A.r Y = s (B.r X) := by
    have hy := positivePart_map r ((hB.projection X (B.r X)).mp rfl)
    rw [map_sub,he,he,hb] at hy
    exact (hA _ _).mpr hy
  choose f hf hf' using hl
  let u : p₁ →ₗ⁅ℂ⁆ p :=
    { toFun := f
      map_add' := fun X Y ↦ A.injective (by rw [hf,map_add,map_add,map_add,hf,hf])
      map_smul' := fun c X ↦ A.injective (by
        change A.j (f (c • X)) = A.j (c • f X)
        rw [hf,map_smul,map_smul,map_smul,hf])
      map_lie' := fun {X Y} ↦ A.injective (by
        rw [hf,B.j.map_lie,r.map_lie,A.j.map_lie,hf,hf]) }
  have hn (X : B.r.ker) : u X.val ∈ A.r.ker := by
    change A.r (f X.val) = 0
    rw [hf',show B.r X.val = 0 from X.property,map_zero]
  let v : B.r.ker →ₗ[ℂ] A.r.ker :=
    { toFun := fun X ↦ ⟨u X.val,hn X⟩
      map_add' := fun X Y ↦ Subtype.ext (u.map_add X.val Y.val)
      map_smul' := fun c X ↦ Subtype.ext (u.map_smul c X.val) }
  have hi (X : B.r.ker) : B.j X.val = j (A.j (v X).val) := by
    have hX := (hB.projection X.val 0).mp X.property
    rw [map_zero,sub_zero] at hX
    change B.j X.val = j (A.j (f X.val))
    rw [hf,hr.positive_section hX]
  have hv : Function.Bijective v := by
    constructor
    · intro X Y h
      exact Subtype.ext (B.injective (by rw [hi X,hi Y,h]))
    · intro Y
      have hY := (hA.projection Y.val 0).mp Y.property
      rw [map_zero,sub_zero,← hb,← he] at hY
      have hh := hr.positive_lift hY
      obtain ⟨X,hX,h₀⟩ := (hB (j (A.j Y.val)) 0).mpr (by rw [map_zero,sub_zero];exact hh)
      refine ⟨⟨X,h₀⟩,Subtype.ext (A.injective ?_)⟩
      change A.j (f X) = A.j Y.val
      rw [hf,hX,hr.right]
  exact ⟨⟨u,fun X ↦ (hf X).symm,hf',LinearEquiv.ofBijective v hv,fun _ ↦ rfl⟩⟩

end Langlands.HarishChandra.Parabolic
