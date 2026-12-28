import LanglandsLean.RepresentationTheory.HarishChandra.Families.GradingLine

/-! # Descent of a functional from a parabolic -/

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

/-- An element of the radical is a bracket with the grading.

Blueprint: harish_chandra.radical_brackets
-/
theorem Opposite.radical_brackets (Y : p) (hY : A.r Y = 0) :
    ∃ Z : g, ⁅e.b a,Z⁆ = A.j Y := by
  have h : LinearMap.ker A.r.toLinearMap ≤
      (LinearMap.range (ad ℂ g (e.b a))).comap A.j.toLinearMap := by
    refine ho.positive.trans (Submodule.span_le.mpr ?_)
    rintro V ⟨_,r,hr,he⟩
    refine ⟨(r : ℂ)⁻¹ • A.j V,?_⟩
    change ⁅e.b a,(r : ℂ)⁻¹ • A.j V⁆ = A.j V
    rw [lie_smul,← A.jt,← A.j.map_lie,he,map_smul,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  exact h (show Y ∈ LinearMap.ker A.r.toLinearMap from hY)

/-- Any functional annihilating the grading brackets descends on the parabolic.

Blueprint: harish_chandra.radical_brackets
-/
theorem Opposite.descend_form {f : Dual ℂ g} (hf : ∀ Z, f ⁅e.b a,Z⁆ = 0) (Y : p) :
    f (A.j Y) = f (e.b (A.r Y)) := by
  obtain ⟨Z,hz⟩ := ho.radical_brackets (Y - A.t (A.r Y)) (by rw [map_sub,A.rt,sub_self])
  have h := hf Z
  rwa [hz,map_sub,A.jt,map_sub,sub_eq_zero] at h

set_option maxHeartbeats 650000 in
/-- Only the part of the derived ideal inside the Levi remains to be tested.

Blueprint: harish_chandra.radical_brackets
-/
theorem Opposite.derived_vanishing {f : Dual ℂ g} (hf : ∀ Z, f ⁅e.b a,Z⁆ = 0)
    (hm : ∀ Z, e.b Z ∈ derivedSeries ℂ g 1 → f (e.b Z) = 0) :
    ∀ W ∈ derivedSeries ℂ g 1, f W = 0 := by
  have hd (X Y : g) : ⁅X,Y⁆ ∈ derivedSeries ℂ g 1 := by
    rw [derivedSeries_def,derivedSeriesOfIdeal_succ,derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top X) (LieSubmodule.mem_top Y)
  intro W hW
  obtain ⟨Y,Z,rfl⟩ := ho.sum W
  obtain ⟨U,hu⟩ := ho.radical_brackets (Y - A.t (A.r Y)) (by rw [map_sub,A.rt,sub_self])
  obtain ⟨V,hv⟩ := ho.symm.radical_brackets (Z - B.t (B.r Z)) (by rw [map_sub,B.rt,sub_self])
  rw [map_sub,A.jt] at hu
  rw [map_sub,B.jt] at hv
  have hl : e.b (A.r Y + B.r Z) ∈ derivedSeries ℂ g 1 := by
    have hu' := (derivedSeries ℂ g 1).sub_mem
      ((derivedSeries ℂ g 1).sub_mem hW (hd (e.b a) U)) (hd (e.b (-a)) V)
    rw [hu,hv] at hu'
    rw [map_add,show e.b (A.r Y) + e.b (B.r Z) =
      A.j Y + B.j Z - (A.j Y - e.b (A.r Y)) - (B.j Z - e.b (B.r Z)) by abel]
    exact hu'
  have hf' (W : g) : f ⁅e.b (-a),W⁆ = 0 := by rw [map_neg,neg_lie,map_neg,hf,neg_zero]
  rw [map_add,ho.descend_form hf,ho.symm.descend_form hf',← map_add,← map_add]
  exact hm _ hl

end Langlands.HarishChandra.Parabolic
