import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Connectedness of the real special linear group -/

noncomputable section

open Matrix Matrix.SpecialLinearGroup

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "SL" => Matrix.SpecialLinearGroup J ℝ

private theorem diag2n_eq_transvection_product {i j : J} (hij : i ≠ j)
    (c : ℝ) (hc : c ≠ 0) :
    diag2n hij c hc =
      transvection hij (c - 1) * transvection hij.symm 1 *
        transvection hij (c⁻¹ - 1) * transvection hij.symm (-c) := by
  apply Subtype.ext
  simp only [coe_mul, diag2n_coe, transvection_coe, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one]
  simp only [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
    single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.zero_mul, add_zero, mul_one, one_mul]
  ext p q
  by_cases hp : p = i <;> by_cases hq : q = i <;> by_cases hp' : p = j <;>
    by_cases hq' : q = j <;>
    simp_all [Matrix.diagonal_apply, Matrix.one_apply, Matrix.single, Matrix.add_apply,
      eq_comm] <;> field_simp <;> ring

private theorem continuous_realSpecialLinear_transvection {i j : J} (hij : i ≠ j) :
    Continuous (transvection (F := ℝ) hij) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro p q
  change Continuous (fun t : ℝ ↦ ((1 : Matrix J J ℝ) + Matrix.single i j t) p q)
  rw [show (fun t : ℝ ↦ ((1 : Matrix J J ℝ) + Matrix.single i j t) p q) =
      (fun t ↦ (1 : Matrix J J ℝ) p q + if i = p ∧ j = q then t else 0) by
    funext t
    simp [Matrix.single]]
  by_cases h : i = p ∧ j = q
  · simp only [if_pos h]
    exact continuous_id.const_add _
  · simpa only [if_neg h] using
      (continuous_const : Continuous (fun _ : ℝ ↦ (1 : Matrix J J ℝ) p q + 0))

set_option backward.isDefEq.respectTransparency false in
/-- The special linear group over the reals in matrix size at least two
is connected in the topology inherited from the matrix algebra.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem connectedSpace_realSpecialLinearGroup [Nontrivial J] : ConnectedSpace SL := by
  let S := Subgroup.connectedComponentOfOne SL
  have ht (i j : J) (hij : i ≠ j) (a : ℝ) : transvection hij a ∈ S := by
    have ha : a ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    have h := (continuous_realSpecialLinear_transvection hij).mapsTo_connectedComponent 0 ha
    change transvection hij a ∈ connectedComponent (1 : SL)
    simpa only [transvection_coeff_zero] using h
  have hAll (g : SL) : g ∈ S := by
    refine diagonal_transvection_induction' (fun x ↦ x ∈ S) g ?_ ht
      (fun _ _ hx hy ↦ S.mul_mem hx hy)
    intro i j hij c hc
    rw [diag2n_eq_transvection_product hij c hc]
    exact S.mul_mem (S.mul_mem (S.mul_mem (ht i j hij _) (ht j i hij.symm _))
      (ht i j hij _)) (ht j i hij.symm _)
  rw [connectedSpace_iff_univ, ← Set.eq_univ_of_forall hAll]
  exact isConnected_connectedComponent

end Langlands.RealCoveringGroups
