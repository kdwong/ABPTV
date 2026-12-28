import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactLieAlgebra
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteRepresentationAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicSimultaneousWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection

/-! # Conjugacy and spectra of coordinate-plane generators in type A -/

noncomputable section

open Matrix Module
open scoped Matrix.Norms.Operator ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "R" => Matrix ι ι ℝ
local notation "K" => specialLinearOrthogonalSubgroup ι
local notation "X[" i "," j "]" =>
  (Matrix.single i j (1 : ℝ) - Matrix.single j i 1 : R)

private theorem mul_single_mul_transpose_of_signed_columns
    (P : R) (σ : Equiv.Perm ι) (d : ι → ℤˣ)
    (hP : ∀ i j, P i j = if i = σ j then ((d j : ℤ) : ℝ) else 0)
    (i j : ι) :
    P * Matrix.single i j 1 * Pᵀ =
      Matrix.single (σ i) (σ j) (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) := by
  have h (a b : ι) : ((P * Matrix.single i j 1 * Pᵀ : R) a b) = P a i * P b j := by
    have hcol : ∀ s, ((P * Matrix.single i j 1 : R) a s) = if s = j then P a i else 0 := by
      intro s
      by_cases hs : s = j
      · subst s
        simp
      · simp [Matrix.mul_single_apply_of_ne _ i j a _ hs P, hs]
    rw [Matrix.mul_apply]
    simp only [hcol, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.transpose_apply]
  ext a b
  rw [h, hP a i, hP b j]
  by_cases ha : a = σ i <;> by_cases hb : b = σ j <;>
    simp [Matrix.single, ha, hb, eq_comm]

private theorem conjugate_skew_of_signed_columns
    (P : R) (σ : Equiv.Perm ι) (d : ι → ℤˣ)
    (hP : ∀ i j, P i j = if i = σ j then ((d j : ℤ) : ℝ) else 0)
    (i j : ι) :
    P * X[i,j] * Pᵀ = X[σ i,σ j] ∨ P * X[i,j] * Pᵀ = -X[σ i,σ j] := by
  simp only [mul_sub, sub_mul, mul_single_mul_transpose_of_signed_columns P σ d hP]
  have h : (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) = 1 ∨
      (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) = -1 := by
    rcases Int.units_eq_one_or (d i) with hi | hi <;>
      rcases Int.units_eq_one_or (d j) with hj | hj <;> norm_num [hi, hj]
  rw [mul_comm ((d j : ℤ) : ℝ) ((d i : ℤ) : ℝ)]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, ← Matrix.single_neg, ← Matrix.single_neg, neg_sub_neg, neg_sub])

theorem typeACompactPlaneRotation_matrix_add {β : Type*} [Fintype β] [DecidableEq β]
    (e : (Fin 2 ⊕ β) ≃ ι) (t : ℝ) :
    (typeACompactPlaneRotation e t).val =
      1 + (Real.cos t - 1) •
        (Matrix.single (e (.inl 0)) (e (.inl 0)) 1 + Matrix.single (e (.inl 1)) (e (.inl 1)) 1) +
        Real.sin t • X[e (.inl 0), e (.inl 1)] := by
  rw [typeACompactPlaneRotation_matrix]
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.single_apply, e.injective.eq_iff]
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [sl2Rotation]
  · fin_cases i <;> simp
  · fin_cases j <;> simp
  · simp [Matrix.one_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The full curves of any two ordered coordinate-plane rotations
are conjugate in the special orthogonal group up to reversal.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeACompactPlaneRotation_conjugate
    {β δ : Type*} [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    (e : (Fin 2 ⊕ β) ≃ ι) (f : (Fin 2 ⊕ δ) ≃ ι) :
    ∃ (g : Matrix.specialOrthogonalGroup ι ℝ) (u : ℝ), (u = 1 ∨ u = -1) ∧
      ∀ t, typeACompactPlaneRotation f t = g * typeACompactPlaneRotation e (u * t) * g⁻¹ := by
  let a := e (.inl 0)
  let b := e (.inl 1)
  let i := f (.inl 0)
  let j := f (.inl 1)
  have hab : a ≠ b := e.injective.ne (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h))
  have hij : i ≠ j := f.injective.ne (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h))
  let : Nonempty ι := ⟨a⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (![a, b] : Fin 2 → ι) ![i, j]
    (by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
    (by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
  have ha : σ a = i := hσ 0
  have hb : σ b = j := hσ 1
  obtain ⟨P, d, hP, hd⟩ := exists_specialOrthogonal_signedPermutation σ
  let g : Matrix.specialOrthogonalGroup ι ℝ := ⟨P, hP⟩
  have hPP : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hP).1
  have hgi : (g⁻¹).val = Pᵀ := by
    have he : P * (g⁻¹).val = 1 :=
      congrArg (fun z : Matrix.specialOrthogonalGroup ι ℝ ↦ z.val) (mul_inv_cancel g)
    exact (Matrix.inv_eq_right_inv he).symm.trans (Matrix.inv_eq_right_inv hPP)
  let A (x y : ι) : R := Matrix.single x x 1 + Matrix.single y y 1
  have hs (x : ι) : (((d x : ℤ) : ℝ) * ((d x : ℤ) : ℝ)) = 1 := by
    rcases Int.units_eq_one_or (d x) with h | h <;> norm_num [h]
  have hA : P * A a b * Pᵀ = A i j := by
    simp only [A, mul_add, add_mul, mul_single_mul_transpose_of_signed_columns P σ d hd,
      ha, hb, hs]
  have hX : P * X[a,b] * Pᵀ = X[i,j] ∨ P * X[a,b] * Pᵀ = -X[i,j] := by
    simpa only [ha, hb] using conjugate_skew_of_signed_columns P σ d hd a b
  have he (t : ℝ) : (g * typeACompactPlaneRotation e t * g⁻¹).val =
      1 + (Real.cos t - 1) • A i j + Real.sin t • (P * X[a,b] * Pᵀ) := by
    change P * (typeACompactPlaneRotation e t).val * (g⁻¹).val = _
    rw [hgi, typeACompactPlaneRotation_matrix_add]
    change P * (1 + (Real.cos t - 1) • A a b + Real.sin t • X[a,b]) * Pᵀ = _
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hPP, hA]
  rcases hX with hX | hX
  · refine ⟨g, 1, Or.inl rfl, fun t ↦ Subtype.ext ?_⟩
    rw [one_mul, he, hX, typeACompactPlaneRotation_matrix_add]
  · refine ⟨g, -1, Or.inr rfl, fun t ↦ Subtype.ext ?_⟩
    rw [neg_one_mul, he, hX, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg,
      typeACompactPlaneRotation_matrix_add]

end Langlands.RealCoveringGroups
