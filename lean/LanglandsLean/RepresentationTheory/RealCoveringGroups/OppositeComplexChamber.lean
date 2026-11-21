import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The opposite chamber for a complex root system

A regular real-valued additive functional and a chosen positive system
determine a Weyl element sending every positive root to one with negative
evaluation. The proof minimizes the sum of the positive evaluations.
-/

noncomputable section

open RootPairing

namespace Langlands.RealCoveringGroups

variable {I M N : Type*} [Finite I] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]
  (P : RootPairing I ℂ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

omit [P.IsRootSystem] in
private theorem sum_complex_reflectionPerm_erase
    (b : P.Base) (f : I → ℝ) {j : I}
    (hj : j ∈ b.support) (pos : Finset I) (hpos : ∀ i, i ∈ pos ↔ b.IsPos i) [DecidableEq I] :
    ∑ i ∈ pos.erase j, f (P.reflectionPerm j i) = ∑ i ∈ pos.erase j, f i := by
  let := P.indexNeg
  have hneg : ¬ b.IsPos (P.reflectionPerm j j) := fun h ↦
    ((Base.IsPos.neg_iff_not b j).mp h) (b.isPos_of_mem_support hj)
  have hm (i : I) (hi : i ∈ pos.erase j) : P.reflectionPerm j i ∈ pos.erase j := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    apply Finset.mem_erase.mpr
    refine ⟨?_, (hpos _).mpr (((hpos i).mp hmem).reflectionPerm hj hne)⟩
    intro he
    have he' : i = P.reflectionPerm j j :=
      (P.reflectionPerm_self j i).symm.trans (congrArg (P.reflectionPerm j) he)
    exact hneg (he' ▸ (hpos i).mp hmem)
  refine Finset.sum_equiv (P.reflectionPerm j) (fun i ↦ ⟨hm i, fun hi ↦ ?_⟩) fun _ _ ↦ rfl
  simpa only [P.reflectionPerm_self] using hm _ hi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A Weyl element sends all positive roots to roots with negative
evaluation for the given regular functional.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_weylGroup_negative_on_positive
    (b : P.Base) (f : M →+ ℝ) (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ w : P.weylGroup, ∀ i, b.IsPos i →
      f (RootPairing.Equiv.weightHom P (w : Aut P) (P.root i)) < 0 := by
  classical
  let := Fintype.ofFinite I
  have := RootPairing.finite_weylGroup P
  let : Fintype P.weylGroup := Fintype.ofFinite _
  let pos : Finset I := Finset.univ.filter b.IsPos
  have hpos (i : I) : i ∈ pos ↔ b.IsPos i := by simp [pos]
  let value (w : P.weylGroup) := ∑ i ∈ pos, f (RootPairing.Equiv.weightHom P (w : Aut P) (P.root i))
  obtain ⟨w, _, hw⟩ := Finset.exists_min_image Finset.univ value ⟨1, Finset.mem_univ _⟩
  let g : M →+ ℝ := f.comp (RootPairing.Equiv.weightHom P (w : Aut P)).toLinearMap.toAddMonoidHom
  have hg (i : I) : g (P.root i) ≠ 0 := by
    change f ((w : Aut P).toHom.weightMap (P.root i)) ≠ 0
    rw [Hom.root_weightMap_apply P P i (w : Aut P).toHom]
    exact hf _
  have hsimple (j : I) (hj : j ∈ b.support) : g (P.root j) < 0 := by
    let r : P.weylGroup := RootPairing.weylGroup.ofIdx P j
    have hle := hw (w * r) (Finset.mem_univ _)
    have hv : value (w * r) = ∑ i ∈ pos, g (P.root (P.reflectionPerm j i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change f (RootPairing.Equiv.weightHom P ((w : Aut P) * (r : Aut P)) (P.root i)) =
        f (RootPairing.Equiv.weightHom P (w : Aut P) (P.root (P.reflectionPerm j i)))
      rw [map_mul, LinearEquiv.mul_apply, P.root_reflectionPerm]
      rfl
    rw [hv] at hle
    change ∑ i ∈ pos, g (P.root i) ≤ ∑ i ∈ pos, g (P.root (P.reflectionPerm j i)) at hle
    have hj' : j ∈ pos := (hpos _).mpr (b.isPos_of_mem_support hj)
    rw [← Finset.sum_erase_add _ _ hj', ← Finset.sum_erase_add _ _ hj',
      sum_complex_reflectionPerm_erase P b (fun i ↦ g (P.root i)) hj pos hpos,
      P.root_reflectionPerm, P.reflection_apply_self, map_neg] at hle
    exact lt_of_le_of_ne (by linarith) (hg j)
  refine ⟨w, fun i hi ↦ ?_⟩
  change g (P.root i) < 0
  refine hi.induction_on_add hsimple fun j k l he hj hk ↦ ?_
  rw [he, map_add]
  exact add_neg hj (hsimple k hk)

end Langlands.RealCoveringGroups
