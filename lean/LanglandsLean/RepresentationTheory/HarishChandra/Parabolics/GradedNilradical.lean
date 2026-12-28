import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalTraceSum
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns

/-! # Spectral description of the parabolic and its nilradical -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The embedded parabolic is the sum of its homogeneous radical and the Levi.

Blueprint: harish_chandra.graded_nilradical
-/
theorem Opposite.graded_parabolic (ho : Opposite A B a) :
    LinearMap.range A.j.toLinearMap =
      Submodule.span ℂ (A.positiveDirections a) ⊔ LinearMap.range e.b.toLinearMap := by
  rw [← ho.radical_range]
  apply le_antisymm
  · rintro _ ⟨Y,rfl⟩
    let Z : A.r.ker := ⟨Y - A.t (A.r Y),by
      change A.r (Y - A.t (A.r Y)) = 0
      rw [map_sub,A.rt,sub_self]⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨Z,rfl⟩,_,⟨A.r Y,rfl⟩,?_⟩
    change A.j (Y - A.t (A.r Y)) + e.b (A.r Y) = A.j Y
    rw [map_sub,A.jt,sub_add_cancel]
  refine sup_le ?_ ?_
  · rintro _ ⟨Y,rfl⟩
    exact ⟨Y.val,rfl⟩
  rintro _ ⟨X,rfl⟩
  exact ⟨A.t X,A.jt X⟩

set_option maxHeartbeats 1200000 in
/-- All the positive spectral subspaces occur in the nilradical.

Blueprint: harish_chandra.graded_nilradical
-/
theorem Opposite.graded_nilradical (ho : Opposite A B a) :
    Submodule.span ℂ (A.positiveDirections a) =
      ⨆ z ∈ {z : ℂ | 0 < z.re}, (ad ℂ g (e.b a)).eigenspace z := by
  let D := ad ℂ g (e.b a)
  let U := Submodule.span ℂ (A.positiveDirections a)
  let W := Submodule.span ℂ (B.positiveDirections (-a))
  let Z := LinearMap.range e.b.toLinearMap
  have ht : U ⊔ W ⊔ Z = ⊤ := by
    have ha : LinearMap.range A.j.toLinearMap ≤ U ⊔ W ⊔ Z := by
      rw [ho.graded_parabolic]
      exact sup_le_sup_right le_sup_left _
    have hb : LinearMap.range B.j.toLinearMap ≤ U ⊔ W ⊔ Z := by
      rw [ho.symm.graded_parabolic]
      exact sup_le_sup_right le_sup_right _
    refine top_unique fun X _ ↦ ?_
    obtain ⟨Y,T,rfl⟩ := ho.sum X
    exact Submodule.add_mem _ (ha ⟨Y,rfl⟩) (hb ⟨T,rfl⟩)
  refine (three_signs D U W Z ht ?_ ?_ ?_).1
  · apply Submodule.span_le.mpr
    intro X hX
    obtain ⟨c,hc,he⟩ := A.positive_eigen a X hX
    exact Submodule.mem_iSup_of_mem (c : ℂ)
      (Submodule.mem_iSup_of_mem (show (c : ℂ) ∈ {z : ℂ | 0 < z.re} from hc)
        (End.mem_eigenspace_iff.mpr he))
  · apply Submodule.span_le.mpr
    intro X hX
    obtain ⟨c,hc,he⟩ := B.positive_eigen (-a) X hX
    rw [map_neg,neg_lie,neg_eq_iff_eq_neg,← neg_smul] at he
    exact Submodule.mem_iSup_of_mem (-(c : ℂ))
      (Submodule.mem_iSup_of_mem (show -(c : ℂ) ∈ {z : ℂ | z.re < 0} from neg_neg_of_pos hc)
        (End.mem_eigenspace_iff.mpr he))
  rintro _ ⟨Y,rfl⟩
  rw [End.mem_eigenspace_iff,zero_smul]
  change ⁅e.b a,e.b Y⁆ = 0
  rw [← e.b.map_lie,ho.central,map_zero]

end Langlands.HarishChandra.Parabolic
