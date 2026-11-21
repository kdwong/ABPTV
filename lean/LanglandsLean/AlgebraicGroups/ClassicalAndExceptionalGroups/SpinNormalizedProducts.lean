import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.CliffordVectorProducts
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Normalized vector products in the real Spin group -/

noncomputable section

open CliffordAlgebra

namespace Langlands.ClassicalAndExceptionalGroups

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

private theorem prod_eq_one_or_neg_one (l : List V)
    (h : ∀ v ∈ l, Q v = 1 ∨ Q v = -1) :
    (l.map Q).prod = 1 ∨ (l.map Q).prod = -1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rcases h v List.mem_cons_self with hv | hv <;>
      rcases ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) with hl | hl <;>
      simp [hv, hl]

/-- Every real Spin element is an even product of vectors of quadratic
value plus or minus one, with product of the quadratic values equal to one.

Blueprint: classical_and_exceptional_groups.spin_normalized_products
-/
theorem exists_normalized_vector_product_of_spinGroup (x : spinGroup Q) :
    ∃ l : List V, (∀ v ∈ l, Q v = 1 ∨ Q v = -1) ∧ Even l.length ∧
      (l.map Q).prod = 1 ∧ (x : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  let A := CliffordAlgebra Q
  let u := spinGroup.toUnits x
  have hu : u ∈ lipschitzGroup Q := spinGroup.units_mem_lipschitzGroup x.property
  obtain ⟨l, hl, hxl⟩ := (mem_lipschitzGroup_iff_vector_product Q u).mp hu
  change (x : A) = (l.map (ι Q)).prod at hxl
  have heven : Even l.length := by
    by_contra he
    have hodd := Nat.not_even_iff_odd.mp he
    have hi := spinGroup.involute_eq x.property
    rw [hxl, involute_clifford_vector_product, hodd.neg_one_pow, neg_one_smul, ← hxl] at hi
    have hz : (2 : ℝ) • (x : A) = 0 := by
      simpa only [two_smul, neg_add_cancel] using
        congrArg (fun a : A ↦ a + (x : A)) hi.symm
    exact u.isUnit.ne_zero ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  let r (v : V) := Real.sqrt |Q v|
  let w (v : V) := (r v)⁻¹ • v
  have hr (v : V) (hv : Q v ≠ 0) : 0 < r v := Real.sqrt_pos.2 (abs_pos.mpr hv)
  have hw (v : V) (hv : Q v ≠ 0) : Q (w v) = 1 ∨ Q (w v) = -1 := by
    change Q ((r v)⁻¹ • v) = 1 ∨ Q ((r v)⁻¹ • v) = -1
    have hs : r v ^ 2 = |Q v| := Real.sq_sqrt (abs_nonneg _)
    rw [QuadraticMap.map_smul, smul_eq_mul, ← pow_two, inv_pow, hs]
    rcases lt_or_gt_of_ne hv with h | h
    · right
      rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hv]
    · left
      rw [abs_of_pos h, inv_mul_cancel₀ hv]
  let m := l.map w
  let z := (l.map r).prod
  have hz : 0 < z := List.prod_pos (fun a ha ↦ by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact hr v (hl v hv))
  have hscaled (s : List V) (hs : ∀ v ∈ s, Q v ≠ 0) :
      (s.map (ι Q)).prod = (s.map r).prod • ((s.map w).map (ι Q)).prod := by
    induction s with
    | nil => simp
    | cons v s ih =>
      have hv := hs v List.mem_cons_self
      have hvec : r v • w v = v := smul_inv_smul₀ (hr v hv).ne' v
      simp only [List.map_cons, List.prod_cons]
      rw [← smul_mul_smul_comm, ← map_smul, hvec,
        ← ih (fun a ha ↦ hs a (List.mem_cons_of_mem _ ha))]
  have hxm : (x : A) = z • (m.map (ι Q)).prod := hxl.trans (hscaled l hl)
  have hm (v : V) (hv : v ∈ m) : Q v = 1 ∨ Q v = -1 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact hw a (hl a ha)
  have hnorm : reverse (x : A) * (x : A) = 1 := by
    have h := spinGroup.star_mul_self_of_mem x.property
    rwa [CliffordAlgebra.star_def, spinGroup.involute_eq x.property] at h
  have hscalar : z ^ 2 * (m.map Q).prod = 1 := by
    rw [hxm, map_smul, smul_mul_smul_comm, reverse_mul_clifford_vector_product,
      Algebra.smul_def, ← map_mul, ← pow_two] at hnorm
    apply (algebraMap ℝ A).injective
    rw [map_one]
    exact hnorm
  have hm₁ : (m.map Q).prod = 1 := by
    rcases prod_eq_one_or_neg_one Q m hm with h | h
    · exact h
    · rw [h, mul_neg, mul_one] at hscalar
      nlinarith [sq_nonneg z]
  have hz₁ : z = 1 := by
    rw [hm₁, mul_one] at hscalar
    rcases eq_or_eq_neg_of_sq_eq_sq z (1 : ℝ) (by simpa using hscalar) with h | h
    · exact h
    · linarith
  refine ⟨m, hm, ?_, hm₁, ?_⟩
  · simpa only [m, List.length_map] using heven
  · simpa only [hz₁, one_smul] using hxm

end Langlands.ClassicalAndExceptionalGroups
