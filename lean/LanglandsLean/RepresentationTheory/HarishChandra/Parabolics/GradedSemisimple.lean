import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeDecomposition
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # The semisimple grading of opposite parabolics -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'} {a : l}

open Polynomial

set_option quotPrecheck false
local notation "D" => (ad ℂ g (e.b a))

/-- The Levi and all nonzero eigenspaces generate the ambient algebra.

Blueprint: harish_chandra.graded_semisimple
-/
theorem Opposite.span_grading (ho : Opposite A B a) (U : Submodule ℂ g)
    (hl : ∀ X, e.b X ∈ U) (he : ∀ c : ℂ, c ≠ 0 → (D).eigenspace c ≤ U) : U = ⊤ := by
  have hA : LinearMap.ker A.r.toLinearMap ≤ U.comap A.j.toLinearMap := by
    refine ho.positive.trans (Submodule.span_le.mpr ?_)
    rintro X ⟨_,c,hc,hx⟩
    apply he c (Complex.ofReal_ne_zero.mpr hc.ne')
    rw [End.mem_eigenspace_iff]
    change ⁅e.b a,A.j X⁆ = (c : ℂ) • A.j X
    rw [← A.jt,← A.j.map_lie,hx,map_smul]
  have hB : LinearMap.ker B.r.toLinearMap ≤ U.comap B.j.toLinearMap := by
    refine ho.negative.trans (Submodule.span_le.mpr ?_)
    rintro X ⟨_,c,hc,hx⟩
    apply he c (Complex.ofReal_ne_zero.mpr hc.ne)
    rw [End.mem_eigenspace_iff]
    change ⁅e.b a,B.j X⁆ = (c : ℂ) • B.j X
    rw [← B.jt,← B.j.map_lie,hx,map_smul]
  refine top_unique fun X _ ↦ ?_
  obtain ⟨Y,Z,rfl⟩ := ho.sum X
  apply U.add_mem
  · have h : A.j (Y - A.t (A.r Y)) ∈ U := hA (by
      change A.r (Y - A.t (A.r Y)) = 0
      rw [map_sub,A.rt,sub_self])
    rw [map_sub,A.jt] at h
    exact (U.sub_mem_iff_left (hl _)).mp h
  · have h : B.j (Z - B.t (B.r Z)) ∈ U := hB (by
      change B.r (Z - B.t (B.r Z)) = 0
      rw [map_sub,B.rt,sub_self])
    rw [map_sub,B.jt] at h
    exact (U.sub_mem_iff_left (hl _)).mp h

set_option maxHeartbeats 500000 in
/-- The adjoint action of the grading element is semisimple.

Blueprint: harish_chandra.graded_semisimple
-/
theorem Opposite.semisimple (ho : Opposite A B a) : (D).IsSemisimple := by
  classical
  have := P.finite
  let I : Set ℂ := {c | End.HasEigenvalue D c}
  have : Fintype I := (End.finite_hasEigenvalue D).fintype
  let p : Polynomial ℂ := ∏ i : I, (X - C i.val)
  have hp : p.Separable := separable_prod_X_sub_C_iff.mpr Subtype.val_injective
  apply End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  have he (c : ℂ) : (D).eigenspace c ≤ LinearMap.ker (aeval D p) := by
    intro Z hz
    by_cases hZ : Z = 0
    · rw [hZ]; exact Submodule.zero_mem _
    let i : I := ⟨c,End.hasEigenvalue_of_hasEigenvector (f := D) (μ := c) (x := Z) ⟨hz,hZ⟩⟩
    have hv : X - C c ∣ p :=
      show X - C i.val ∣ p from
        Finset.dvd_prod_of_mem (fun j : I ↦ X - C j.val) (Finset.mem_univ i)
    obtain ⟨u,hu⟩ := hv
    rw [LinearMap.mem_ker,hu,mul_comm,map_mul,End.mul_apply,map_sub,aeval_X,aeval_C,
      LinearMap.sub_apply,End.mem_eigenspace_iff.mp hz]
    change aeval D u (c • Z - c • Z) = 0
    rw [sub_self,map_zero]
  refine LinearMap.ker_eq_top.mp (ho.span_grading _ (fun X ↦ he 0 ?_) (fun c _ ↦ he c))
  rw [End.mem_eigenspace_iff,zero_smul,ad_apply,← e.b.map_lie,ho.central,map_zero]

/-- The centralizer is the common Levi, including singular directions within the Levi.

Blueprint: harish_chandra.graded_semisimple
-/
theorem Opposite.centralizer (ho : Opposite A B a) (Y : g) :
    ⁅e.b a,Y⁆ = 0 ↔ ∃ Z, Y = e.b Z := by
  let U := ⨆ c : ℂ, ⨆ (_ : c ≠ 0), (D).eigenspace c
  have hl (X : l) : e.b X ∈ (D).eigenspace 0 := by
    rw [End.mem_eigenspace_iff,zero_smul,ad_apply,← e.b.map_lie,ho.central,map_zero]
  constructor
  · intro h
    have he : Y ∈ (D).eigenspace 0 := End.mem_eigenspace_iff.mpr (h.trans (zero_smul _ _).symm)
    have ht : LinearMap.range e.b.toLinearMap ⊔ U = ⊤ := by
      refine ho.span_grading _ (fun Z ↦ Submodule.mem_sup_left ⟨Z,rfl⟩) ?_
      exact fun c hc ↦ le_sup_of_le_right (le_iSup_of_le c (le_iSup_of_le hc le_rfl))
    obtain ⟨_,⟨Z,rfl⟩,X,hx,hZ⟩ := Submodule.mem_sup.mp
      (show Y ∈ _ from (ht.symm ▸ Submodule.mem_top : Y ∈ LinearMap.range e.b.toLinearMap ⊔ U))
    have hh : X ∈ (D).eigenspace 0 :=
      ((D).eigenspace 0).add_mem_iff_right (hl Z) |>.mp (hZ.symm ▸ he)
    have hz : X = 0 := Submodule.disjoint_def.mp ((D).eigenspaces_iSupIndep 0) _ hh hx
    rw [hz,add_zero] at hZ
    exact ⟨Z,hZ.symm⟩
  · rintro ⟨Z,rfl⟩
    rw [← e.b.map_lie,ho.central,map_zero]

end Langlands.HarishChandra.Parabolic
