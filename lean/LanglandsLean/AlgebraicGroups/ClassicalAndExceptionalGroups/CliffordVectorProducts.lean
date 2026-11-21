import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # Vector products and their reversion norms -/

noncomputable section

open CliffordAlgebra

namespace Langlands.ClassicalAndExceptionalGroups

variable {k : Type*} [Field k] [Invertible (2 : k)]
  {V : Type*} [AddCommGroup V] [Module k V] (Q : QuadraticForm k V)

/-- The product of a sequence of vectors in the Clifford algebra.

The auxiliary notation uses the original Clifford inclusion and multiplication. -/
private abbrev vectorProduct (l : List V) : CliffordAlgebra Q :=
  (l.map (ι Q)).prod

/-- The Lipschitz group consists precisely of products of Clifford vectors
of nonzero quadratic value.

Blueprint: classical_and_exceptional_groups.clifford_vector_products
-/
theorem mem_lipschitzGroup_iff_vector_product (u : (CliffordAlgebra Q)ˣ) :
    u ∈ lipschitzGroup Q ↔
      ∃ l : List V, (∀ v ∈ l, Q v ≠ 0) ∧ (u : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  constructor
  · intro hu
    induction hu using Subgroup.closure_induction'' with
    | mem w hw =>
      obtain ⟨v, hv⟩ := hw
      have hq := (isUnit_ι_iff Q).mp (hv ▸ w.isUnit)
      exact ⟨[v], by simpa using hq.ne_zero, by simpa using hv.symm⟩
    | inv_mem w hw =>
      obtain ⟨v, hv⟩ := hw
      have hq := (isUnit_ι_iff Q).mp (hv ▸ w.isUnit)
      let : Invertible (Q v) := invertibleOfNonzero hq.ne_zero
      let : Invertible (ι Q v) := invertibleιOfInvertible Q v
      let y := ⅟(Q v) • v
      have hwy : ((w⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q y := by
        rw [← invOf_units w]
        have h := invOf_ι Q v
        simpa only [hv, y] using h
      have hy := (isUnit_ι_iff Q).mp (hwy ▸ (w⁻¹).isUnit)
      exact ⟨[y], by simpa using hy.ne_zero, by simpa using hwy⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul w z _ _ hw hz =>
      obtain ⟨l, hl, hwl⟩ := hw
      obtain ⟨m, hm, hzm⟩ := hz
      refine ⟨l ++ m, ?_, ?_⟩
      · intro v hv
        exact (List.mem_append.mp hv).elim (hl v) (hm v)
      · rw [Units.val_mul, hwl, hzm, List.map_append, List.prod_append]
  · rintro ⟨l, hl, hlu⟩
    have hex : ∃ w ∈ lipschitzGroup Q, (w : CliffordAlgebra Q) = vectorProduct Q l := by
      clear hlu u
      induction l with
      | nil => exact ⟨1, (lipschitzGroup Q).one_mem, rfl⟩
      | cons v l ih =>
        obtain ⟨w, hw, hwl⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        have hv := hl v List.mem_cons_self
        let : Invertible (Q v) := invertibleOfNonzero hv
        let : Invertible (ι Q v) := invertibleιOfInvertible Q v
        let z := unitOfInvertible (ι Q v)
        exact ⟨z * w, (lipschitzGroup Q).mul_mem (Subgroup.subset_closure ⟨v, rfl⟩) hw,
          by
            change ι Q v * (w : CliffordAlgebra Q) = _
            rw [hwl]
            rfl⟩
    obtain ⟨w, hw, hwl⟩ := hex
    exact (Units.ext (hwl.trans hlu.symm)) ▸ hw

omit [Invertible (2 : k)] in
/-- The reversion norm of a product of Clifford vectors is the product of
their quadratic values, regarded as a scalar in the Clifford algebra.

Blueprint: classical_and_exceptional_groups.clifford_vector_products
-/
theorem reverse_mul_clifford_vector_product (l : List V) :
    reverse (l.map (ι Q)).prod * (l.map (ι Q)).prod =
      algebraMap k (CliffordAlgebra Q) (l.map Q).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, reverse.map_mul, reverse_ι]
    calc
      _ = reverse (vectorProduct Q l) * (ι Q v * ι Q v) * vectorProduct Q l := by
        simp only [mul_assoc]
      _ = (algebraMap k (CliffordAlgebra Q) (Q v)) *
          (reverse (vectorProduct Q l) * vectorProduct Q l) := by
        rw [ι_sq_scalar, (Algebra.commutes (Q v) _).symm, mul_assoc]
      _ = _ := by rw [show reverse (vectorProduct Q l) * vectorProduct Q l = _ from ih, map_mul]

omit [Invertible (2 : k)] in
/-- The involution acts on a product of Clifford vectors by the sign of
the parity of its length.

Blueprint: classical_and_exceptional_groups.clifford_vector_products
-/
theorem involute_clifford_vector_product (l : List V) :
    involute (l.map (ι Q)).prod = (-1 : k) ^ l.length • (l.map (ι Q)).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, involute_ι, ih, List.length_cons]
    rw [neg_mul, mul_smul_comm, pow_succ', mul_smul, neg_one_smul]

/-- An even product of nonisotropic vectors lies in the Spin group if the
product of their quadratic values is one.

Blueprint: classical_and_exceptional_groups.clifford_vector_products
-/
theorem vector_product_mem_spinGroup (l : List V)
    (hl : ∀ v ∈ l, Q v ≠ 0) (heven : Even l.length) (hnorm : (l.map Q).prod = 1) :
    (l.map (ι Q)).prod ∈ spinGroup Q := by
  let x := vectorProduct Q l
  have hx : IsUnit x := List.prod_isUnit fun a ha ↦ by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr (hl v hv))
  obtain ⟨u, hu⟩ := hx
  have hLip : u ∈ lipschitzGroup Q :=
    (mem_lipschitzGroup_iff_vector_product Q u).mpr ⟨l, hl, hu⟩
  have hgrade (s : List V) : vectorProduct Q s ∈ evenOdd Q (s.length : ZMod 2) := by
    induction s with
    | nil =>
      change 1 ∈ evenOdd Q 0
      exact Submodule.one_le.mp (one_le_evenOdd_zero Q)
    | cons v s ih =>
      simpa only [vectorProduct, List.map_cons, List.prod_cons, List.length_cons,
        Nat.cast_succ, add_comm] using SetLike.mul_mem_graded (ι_mem_evenOdd_one Q v) ih
  have hEven : x ∈ even Q := by
    change x ∈ evenOdd Q 0
    simpa only [heven.natCast_zmod_two] using hgrade l
  have hstar : star x * x = 1 := by
    rw [CliffordAlgebra.star_def, involute_eq_of_mem_even hEven]
    change reverse (vectorProduct Q l) * vectorProduct Q l = _
    rw [reverse_mul_clifford_vector_product Q l, hnorm, map_one]
  refine spinGroup.mem_iff.mpr ⟨?_, hEven⟩
  change x ∈ pinGroup Q
  rw [← hu]
  exact pinGroup.units_mem_iff.mpr
    ⟨hLip, u.isUnit.mem_unitary_of_star_mul_self (hu.symm ▸ hstar)⟩

end Langlands.ClassicalAndExceptionalGroups
