import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCasimir
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-! # Centrality of the trace Casimir in type A -/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "U[" J "]" => UniversalEnvelopingAlgebra ℝ (Matrix J J ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The quadratic element for the trace form commutes with the canonical
generators of the enveloping algebra.

Blueprint: unitary_shimura.type_a_matrix_casimir
-/
theorem typeAMatrixCasimir_mem_center (J : Type*) [Fintype J] [DecidableEq J] :
    typeAMatrixCasimir J ∈ Subalgebra.center ℝ
      (UniversalEnvelopingAlgebra ℝ (Matrix J J ℝ)) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  intro X
  rw [← lie_skew, neg_eq_zero]
  let ι : Matrix J J ℝ →ₗ⁅ℝ⁆ U[J] := UniversalEnvelopingAlgebra.ι ℝ
  let E (i j : J) : Matrix J J ℝ := Matrix.single i j 1
  let e (i j : J) : U[J] := ι (E i j)
  have hbracket (i j : J) : ⁅X, E i j⁆ =
      (∑ k, X k i • E k j) - ∑ k, X j k • E i k := by
    ext a b
    change (X * E i j - E i j * X) a b =
      ((∑ k, X k i • E k j) - ∑ k, X j k • E i k) a b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, E, Matrix.single_apply]
    by_cases h₁ : i = a <;> by_cases h₂ : j = b <;> simp [h₁, h₂, eq_comm]
  have hmap (Y Z : Matrix J J ℝ) : ι Y * ι Z - ι Z * ι Y = ι ⁅Y, Z⁆ :=
    (ι.map_lie Y Z).symm
  have hterm (i j : J) :
      ι X * (e i j * e j i) - (e i j * e j i) * ι X =
        ι ⁅X, E i j⁆ * e j i + e i j * ι ⁅X, E j i⁆ := by
    rw [← hmap, ← hmap]
    simp only [e, sub_mul, mul_sub, mul_assoc]
    abel
  have h14 : (∑ i, ∑ j, ∑ k, X k i • (e k j * e j i)) =
      ∑ i, ∑ j, ∑ k, X i k • (e i j * e j k) := by
    calc
      _ = ∑ i, ∑ k, ∑ j, X k i • (e k j * e j i) := by
        exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ = ∑ k, ∑ i, ∑ j, X k i • (e k j * e j i) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
  have h23 : (∑ i, ∑ j, ∑ k, X j k • (e i k * e j i)) =
      ∑ i, ∑ j, ∑ k, X k j • (e i j * e k i) :=
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
  change ι X * (∑ i, ∑ j, e i j * e j i) - (∑ i, ∑ j, e i j * e j i) * ι X = 0
  calc
    _ = ∑ i, ∑ j, (ι X * (e i j * e j i) - (e i j * e j i) * ι X) := by
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    _ = 0 := by
      simp only [hterm, hbracket, map_sub, map_sum, map_smul, sub_mul, mul_sub,
        Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h14, h23]
      abel

end Langlands.RealCoveringGroups
