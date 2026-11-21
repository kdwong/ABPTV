import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# Products of Clifford vectors in the real Spin group

Two vectors of equal nonzero quadratic value give an actual Spin element
by their ratio. The Clifford anticommutator gives the action of a
bivector on the quadratic space by the two polar pairings.
-/

noncomputable section

open CliffordAlgebra

namespace Langlands.ClassicalAndExceptionalGroups

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The Clifford commutator of a product of two vectors with a third vector
is the indicated difference of the two polar multiples.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem clifford_bivector_commutator (Q : QuadraticForm ℝ M) (a b v : M) :
    ι Q a * ι Q b * ι Q v - ι Q v * (ι Q a * ι Q b) =
      ι Q (QuadraticMap.polar Q b v • a - QuadraticMap.polar Q a v • b) := by
  calc
    _ = ι Q a * (ι Q b * ι Q v + ι Q v * ι Q b) -
        (ι Q a * ι Q v + ι Q v * ι Q a) * ι Q b := by noncomm_ring
    _ = _ := by
      rw [ι_mul_ι_add_swap, ι_mul_ι_add_swap, map_sub, map_smul, map_smul,
        Algebra.smul_def, Algebra.smul_def, Algebra.commutes (QuadraticMap.polar Q b v) (ι Q a)]

private theorem cliffordVectorRatio_mul_flip (Q : QuadraticForm ℝ M) (v w : M)
    (h : Q v = Q w) (hw : Q w ≠ 0) :
    ((Q w)⁻¹ • (ι Q v * ι Q w)) * ((Q w)⁻¹ • (ι Q w * ι Q v)) = 1 := by
  have hmul : (ι Q v * ι Q w) * (ι Q w * ι Q v) =
      algebraMap ℝ (CliffordAlgebra Q) (Q w * Q w) := by
    calc
      _ = ι Q v * (ι Q w * ι Q w) * ι Q v := by simp only [mul_assoc]
      _ = _ := by
        rw [ι_sq_scalar, (Algebra.commutes (Q w) (ι Q v)).symm, mul_assoc, ι_sq_scalar, h,
          ← map_mul]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hmul, Algebra.smul_def, ← map_mul]
  rw [show (Q w)⁻¹ * (Q w)⁻¹ * (Q w * Q w) = 1 by field_simp, map_one]

/-- The ratio of two original Clifford vectors with the same nonzero
quadratic value is an element of the actual Spin group.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem exists_spinVectorRatio (Q : QuadraticForm ℝ M) (v w : M)
    (h : Q v = Q w) (hw : Q w ≠ 0) :
    ∃ u : spinGroup Q, (u : CliffordAlgebra Q) = (Q w)⁻¹ • (ι Q v * ι Q w) := by
  have hv : Q v ≠ 0 := fun hzero ↦ hw (h.symm.trans hzero)
  let : Invertible (Q v) := invertibleOfNonzero hv
  let : Invertible (Q w) := invertibleOfNonzero hw
  let : Invertible (ι Q v) := invertibleιOfInvertible Q v
  let : Invertible (ι Q w) := invertibleιOfInvertible Q w
  let u := unitOfInvertible (ι Q v)
  let t := unitOfInvertible (ι Q w)
  let z := u * t⁻¹
  have hz : (z : CliffordAlgebra Q) = (Q w)⁻¹ • (ι Q v * ι Q w) := by
    change ι Q v * ⅟(ι Q w) = _
    rw [invOf_ι, invOf_eq_inv, map_smul, mul_smul_comm]
  have hu : u ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨v, rfl⟩
  have ht : t ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨w, rfl⟩
  have hLip : z ∈ lipschitzGroup Q :=
    (lipschitzGroup Q).mul_mem hu ((lipschitzGroup Q).inv_mem ht)
  have hEven : (z : CliffordAlgebra Q) ∈ even Q := by
    rw [hz]
    change (Q w)⁻¹ • (ι Q v * ι Q w) ∈ evenOdd Q 0
    exact (evenOdd Q 0).smul_mem _ (ι_mul_ι_mem_evenOdd_zero Q v w)
  have hstar (x : M) : star (ι Q x) = -ι Q x := by
    rw [CliffordAlgebra.star_def, involute_ι, map_neg, reverse_ι]
  have hzstar : star (z : CliffordAlgebra Q) = (Q w)⁻¹ • (ι Q w * ι Q v) := by
    rw [hz, CliffordAlgebra.star_smul, star_mul, hstar, hstar, neg_mul_neg]
  have hU : (z : CliffordAlgebra Q) ∈ unitary (CliffordAlgebra Q) := by
    constructor
    · rw [hzstar, hz]
      simpa only [h] using cliffordVectorRatio_mul_flip Q w v h.symm hv
    · rw [hzstar, hz]
      exact cliffordVectorRatio_mul_flip Q v w h hw
  exact ⟨⟨z, spinGroup.mem_iff.mpr ⟨pinGroup.units_mem_iff.mpr ⟨hLip, hU⟩, hEven⟩⟩, hz⟩

end Langlands.ClassicalAndExceptionalGroups
