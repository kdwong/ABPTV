import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralSplitting

/-! # A surjective grading on the radical before and after projection -/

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

/-- Every radical vector is a bracket with the lift of the grading.

Blueprint: harish_chandra.lift_radical_brackets
-/
theorem Opposite.bracket_onto (ho : Opposite A A' a) (X : p) (hX : A.r X = 0) :
    ∃ Y : A.r.ker, ⁅A.t a,Y.val⁆ = X := by
  let F := (ad ℂ p (A.t a)).comp A.r.ker.toSubmodule.subtype
  have h : LinearMap.ker A.r.toLinearMap ≤ LinearMap.range F := by
    refine ho.positive.trans (Submodule.span_le.mpr ?_)
    rintro V ⟨hv,c,hc,he⟩
    refine ⟨(c : ℂ)⁻¹ • (⟨V,hv⟩ : A.r.ker),?_⟩
    change ⁅A.t a,(c : ℂ)⁻¹ • V⁆ = V
    rw [lie_smul,he,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
  exact h (show X ∈ LinearMap.ker A.r.toLinearMap from hX)

set_option maxHeartbeats 1400000 in
/-- Conjugacy of the two radical actions under the parabolic projection.

Blueprint: harish_chandra.lift_radical_brackets
-/
theorem ParabolicProjection.bracket_onto (p₀ : ParabolicProjection r s B A)
    (hr : IsCentralSplitting P₁ P r j) (he : ∀ Y, e₁.b (n Y) = j (e.b Y))
    (ho : Opposite A A' a) (X : p₁) (hX : B.r X = 0) :
    ∃ Y : p₁, ⁅B.t (n a),Y⁆ = X := by
  have ht : p₀.u (B.t (n a)) = A.t a := by
    apply A.injective
    rw [← p₀.inclusion,B.jt,he,hr.right,A.jt]
  obtain ⟨V,hV⟩ := ho.bracket_onto (p₀.u X) (by rw [p₀.levi,hX,map_zero])
  obtain ⟨Y,rfl⟩ := p₀.radical.surjective V
  have hh : B.r ⁅B.t (n a),Y.val⁆ = 0 := by
    rw [B.r.map_lie,LieHom.mem_ker.mp Y.property,lie_zero]
  have hz : (⟨⁅B.t (n a),Y.val⁆,hh⟩ : B.r.ker) = ⟨X,hX⟩ := by
    apply p₀.radical.injective
    apply Subtype.ext
    rw [p₀.restrict,p₀.restrict]
    change p₀.u ⁅B.t (n a),Y.val⁆ = p₀.u X
    rw [p₀.u.map_lie,ht,← p₀.restrict,hV]
  exact ⟨Y.val,congrArg Subtype.val hz⟩

end Langlands.HarishChandra.Parabolic
