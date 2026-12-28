import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveSplitSquare
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalBrackets

/-! # Real splitting for the grading of an opposite pair -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}

variable {a : l}


variable (ho : Opposite A B a)
include ho

set_option maxHeartbeats 820000 in
/-- Every grading of opposite parabolics acts with a real eigenbasis.

Blueprint: harish_chandra.opposite_split_square
-/
theorem Opposite.split_span :
    ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅e.b a,Y⁆ = (r : ℂ) • Y} := by
  let T := Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅e.b a,Y⁆ = (r : ℂ) • Y}
  have hp : LinearMap.ker A.r.toLinearMap ≤ T.comap A.j.toLinearMap := by
    refine ho.positive.trans (Submodule.span_le.mpr ?_)
    rintro Y ⟨_,r,_,hY⟩
    exact Submodule.subset_span (show ∃ r : ℝ, ⁅e.b a,A.j Y⁆ = (r : ℂ) • A.j Y from
      ⟨r,by rw [← A.jt,← A.j.map_lie,hY,map_smul]⟩)
  have hn : LinearMap.ker B.r.toLinearMap ≤ T.comap B.j.toLinearMap := by
    refine ho.negative.trans (Submodule.span_le.mpr ?_)
    rintro Y ⟨_,r,_,hY⟩
    exact Submodule.subset_span (show ∃ r : ℝ, ⁅e.b a,B.j Y⁆ = (r : ℂ) • B.j Y from
      ⟨r,by rw [← B.jt,← B.j.map_lie,hY,map_smul]⟩)
  have hz (X : l) : e.b X ∈ T := Submodule.subset_span
    ⟨(0 : ℝ),by rw [← e.b.map_lie,ho.central,map_zero,Complex.ofReal_zero,zero_smul]⟩
  intro X _
  obtain ⟨Y,Z,rfl⟩ := ho.sum X
  have hy : A.j (Y - A.t (A.r Y)) ∈ T :=
    hp (LinearMap.mem_ker.mpr (show A.r _ = 0 by rw [map_sub,A.rt,sub_self]))
  have hz' : B.j (Z - B.t (B.r Z)) ∈ T :=
    hn (LinearMap.mem_ker.mpr (show B.r _ = 0 by rw [map_sub,B.rt,sub_self]))
  rw [map_sub,A.jt] at hy
  rw [map_sub,B.jt] at hz'
  exact T.add_mem ((T.sub_mem_iff_left (hz _)).mp hy) ((T.sub_mem_iff_left (hz _)).mp hz')

/-- A nonzero radical guarantees a strictly positive Killing square.

Blueprint: harish_chandra.opposite_split_square
-/
theorem Opposite.positive_square (h : ∃ Y, A.r Y = 0 ∧ Y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ killingForm ℂ g (e.b a) (e.b a) = (r : ℂ) := by
  have := P.finite
  obtain ⟨Y,hY,hn⟩ := h
  obtain ⟨X,hX⟩ := ho.radical_brackets Y hY
  exact positive_split_square _ ho.split_span ⟨X,fun he ↦
    hn (A.injective (hX.symm.trans (he.trans (map_zero _).symm)))⟩

end Langlands.HarishChandra.Parabolic
