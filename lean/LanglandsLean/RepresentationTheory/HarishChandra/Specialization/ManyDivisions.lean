import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Divisibility by uncountably many linear factors -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {T : End ℂ W} {v : W}

/-- Divisions of a vector with no polynomial annihilator are independent.

Blueprint: harish_chandra.many_divisions
-/
theorem independent_divisions {ι : Type*} {z : ι → ℂ} (hz : Function.Injective z)
    (hv : ∀ p : Polynomial ℂ, aeval T p v = 0 → p = 0)
    (w : ι → W) (hw : ∀ i, T (w i) - z i • w i = v) :
    LinearIndependent ℂ w := by
  classical
  rw [linearIndependent_iff']
  intro s f h i hi
  let P := fun k ↦ X - C (z k)
  let Q := fun k ↦ ∏ j ∈ s.erase k, P j
  have hh (k) (hk : k ∈ s) : aeval T (∏ j ∈ s, P j) (w k) = aeval T (Q k) v := by
    rw [← Finset.prod_erase_mul _ P hk,map_mul,End.mul_apply]
    have he : aeval T (P k) (w k) = v := by
      simp only [P,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
        LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,hw]
    rw [he]
  have hp : ∑ k ∈ s, C (f k) * Q k = 0 := by
    apply hv
    rw [map_sum,LinearMap.sum_apply]
    have he := congrArg (aeval T (∏ j ∈ s, P j)) h
    rw [map_sum,map_zero] at he
    refine Eq.trans (Finset.sum_congr rfl fun k hk ↦ ?_) he
    rw [map_mul,aeval_C,End.mul_apply,Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply,End.one_apply,map_smul,hh k hk]
  have hx := congrArg (Polynomial.eval (z i)) hp
  rw [eval_finsetSum,eval_zero,Finset.sum_eq_single_of_mem i hi] at hx
  · rw [eval_mul,eval_C] at hx
    apply (mul_eq_zero.mp hx).resolve_right
    unfold Q
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [show P j = X - C (z j) from rfl,eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (fun he ↦ (Finset.mem_erase.mp hj).1 (hz he.symm))
  · intro j _ hj
    rw [eval_mul,show Q j = ∏ k ∈ s.erase j, P k from rfl,eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj,hi⟩) (by simp [P]),mul_zero]

/-- In a countably spanned module uncountably many divisions force torsion.

Blueprint: harish_chandra.many_divisions
-/
theorem torsion_of_divisions {s : Set W} (hs : s.Countable) (he : Submodule.span ℂ s = ⊤)
    {D : Set ℂ} (hD : ¬D.Countable) (h : ∀ z ∈ D, ∃ w, T w - z • w = v) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval T p v = 0 := by
  by_contra! hn
  choose w hw using fun z : D ↦ h z.val z.property
  have hi := independent_divisions (z := fun z : D ↦ z.val) Subtype.val_injective
    (fun p hp ↦ Classical.byContradiction fun hne ↦ hn p hne hp) w hw
  let E := fun t : Set W ↦ {z : D | w z ∈ Submodule.span ℂ t}
  have hf (t : Set W) (ht : t.Finite) : (E t).Finite := by
    have := ht.to_subtype
    have hi' := hi.comp (fun z : E t ↦ z.val) Subtype.val_injective
    exact Set.finite_coe_iff.mp (LinearIndependent.finite_of_le_span_finite _ hi' t
      (by rintro _ ⟨z,rfl⟩; exact z.property))
  apply hD
  refine Set.countable_coe_iff.mp (Set.countable_univ_iff.mp ?_)
  refine ((Set.countable_ofPred_finite_subset hs).biUnion
    (fun t ht ↦ (hf t ht.1).countable)).mono ?_
  intro z _
  obtain ⟨t,ht,ht'⟩ := Submodule.mem_span_finite_of_mem_span
    (show w z ∈ Submodule.span ℂ s from he.symm ▸ Submodule.mem_top)
  exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨⟨t.finite_toSet,ht⟩,ht'⟩⟩

end Langlands.HarishChandra.Jacquet
