import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.Tactic

/-!
# A root base for a prescribed regular real functional

The base is constructed from the existing additive indecomposable
positive roots. Its positive roots are exactly those positive for the
original functional. The proof uses the integral coefficient expansion
of the existing root base, with no new definition of simple roots.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Function Set

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A real functional positive on the existing simple roots has precisely
the same positive roots as the existing root base.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem rootBase_isPos_iff_of_positive_on_support
    {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (b : P.Base) (f : Module.Dual ℝ M)
    (hf : ∀ j ∈ b.support, 0 < f (P.root j)) (i : ι) :
    b.IsPos i ↔ 0 < f (P.root i) := by
  classical
  have hidx (g : ι → ℤ) (hg : 0 < g) (hs : g.support ⊆ b.support) :
      ∃ j ∈ b.support, 0 < g j := by
    have hex : ∃ j, 0 < g j := by
      by_contra! h
      exact (not_le_of_gt hg) h
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, hs (by simpa only [Function.mem_support] using ne_of_gt hj), hj⟩
  have hsum (g : ι → ℤ) (hg : 0 < g) (hs : g.support ⊆ b.support) :
      0 < ∑ j ∈ b.support, g j := by
    apply Finset.sum_pos'
    · intro j _
      exact hg.le j
    · exact hidx g hg hs
  have hweighted (g : ι → ℤ) (hg : 0 < g) (hs : g.support ⊆ b.support) :
      0 < ∑ j ∈ b.support, (g j : ℝ) * f (P.root j) := by
    apply Finset.sum_pos'
    · intro j hj
      exact mul_nonneg (by exact_mod_cast hg.le j) (hf j hj).le
    · obtain ⟨j, hj, hgj⟩ := hidx g hg hs
      exact ⟨j, hj, mul_pos (by exact_mod_cast hgj) (hf j hj)⟩
  obtain ⟨g, hgs, hg, heq⟩ := b.exists_root_eq_sum_int i
  have hheight : b.height i = ∑ j ∈ b.support, g j := b.height_eq_sum heq
  have hfeq : f (P.root i) = ∑ j ∈ b.support, (g j : ℝ) * f (P.root j) := by
    rw [heq]
    simp only [map_sum, map_zsmul, zsmul_eq_mul]
  rcases hg with hg | hg
  · exact iff_of_true (by rw [b.isPos_iff, hheight]; exact hsum g hg hgs)
      (by rw [hfeq]; exact hweighted g hg hgs)
  · have hng : 0 < -g := neg_pos.mpr hg
    have hngs : (-g).support ⊆ b.support := by simpa only [Function.support_neg] using hgs
    have hheightneg : b.height i < 0 := by
      have h := hsum (-g) hng hngs
      rw [hheight]
      simpa only [Pi.neg_apply, Finset.sum_neg_distrib, neg_pos] using h
    have hfneg : f (P.root i) < 0 := by
      have h := hweighted (-g) hng hngs
      rw [hfeq]
      simpa only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_pos] using h
    exact iff_of_false (by rw [b.isPos_iff]; exact not_lt_of_ge hheightneg.le)
      (not_lt_of_ge hfneg.le)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A prescribed original regular real functional constructs a root base
whose support is the actual indecomposable positive-root set and whose
positive roots retain the prescribed original signs.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_rootBase_of_regular_real_functional
    {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (f : Module.Dual ℝ M) (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ b : P.Base,
      ((b.support : Set ι) = IsAddIndecomposable.baseOf P.root f.toAddMonoidHom) ∧
      ∀ i, b.IsPos i ↔ 0 < f (P.root i) := by
  classical
  letI := P.indexNeg
  let S := IsAddIndecomposable.baseOf P.root f.toAddMonoidHom
  have hli : LinearIndepOn ℝ P.root S := P.linearIndepOn_root_baseOf' f hf
  have hspan (i : ι) :
      P.root i ∈ AddSubmonoid.closure (P.root '' S) ∨
        -P.root i ∈ AddSubmonoid.closure (P.root '' S) :=
    IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.root f.toAddMonoidHom i
      (hf i) (by simp)
  let b := RootPairing.Base.mk' P S hli hspan
  have hsupport : (b.support : Set ι) = S := by simp [b, RootPairing.Base.mk']
  have hpositive (i : ι) (hi : i ∈ b.support) : 0 < f (P.root i) := by
    have hiS : i ∈ S := hsupport ▸ hi
    exact hiS.1
  exact ⟨b, hsupport, rootBase_isPos_iff_of_positive_on_support P b f hpositive⟩

end Langlands.RealCoveringGroups
