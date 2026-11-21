import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import Mathlib.Data.Matrix.Basis

/-! # The disjoint coordinate rotations as matrices -/

noncomputable section

open Matrix
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {n : ℕ}

local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "Mat" => Matrix J J ℝ
local notation "a" => fun i : P ↦ typeAConsecutivePlaneEmbedding n (i, false)
local notation "b" => fun i : P ↦ typeAConsecutivePlaneEmbedding n (i, true)

/-- The skew matrix of the positive infinitesimal rotation on the
prescribed consecutive plane. -/
def typeAConsecutivePlaneGenerator (i : P) : Mat :=
  Matrix.single (a i) (b i) 1 - Matrix.single (b i) (a i) 1

private theorem endpoints_distinct (i : P) : a i ≠ b i :=
  fun h ↦ by
    have h' := congrArg Prod.snd ((typeAConsecutivePlaneEmbedding n).injective h)
    cases h'

private theorem endpoints_disjoint {i j : P} (hij : i ≠ j) (u v : Bool) :
    typeAConsecutivePlaneEmbedding n (i, u) ≠ typeAConsecutivePlaneEmbedding n (j, v) :=
  fun h ↦ hij (congrArg Prod.fst ((typeAConsecutivePlaneEmbedding n).injective h))

private theorem exists_consecutivePlaneEndpoint (j : J) (hj : j.val < 2 * ((n + 1) / 2)) :
    ∃ i : P, j = a i ∨ j = b i := by
  let i : P := ⟨j.val / 2, by omega⟩
  refine ⟨i, ?_⟩
  by_cases h : j.val % 2 = 0
  · left
    apply Fin.ext
    change j.val = 2 * (j.val / 2)
    omega
  · right
    apply Fin.ext
    change j.val = 2 * (j.val / 2) + 1
    omega

private theorem commute_skewPlane_entries (X : Mat) (i : P)
    (h : Commute X (typeAConsecutivePlaneGenerator i)) :
    ∀ j, j ≠ a i → j ≠ b i → X j (a i) = 0 ∧ X j (b i) = 0 := by
  intro j hj₀ hj₁
  have entry (v : J) := congrArg (fun M : Mat ↦ M j v) h.eq
  have hab := endpoints_distinct i
  have h₀ := entry (b i)
  have h₁ := entry (a i)
  simp [typeAConsecutivePlaneGenerator, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, hj₀, hj₁, hab, hab.symm] at h₀ h₁
  exact ⟨h₀, h₁⟩

/-- The common centralizer of the consecutive plane generators in the
skew matrices is their real linear span. -/
theorem typeAConsecutivePlaneGenerator_selfCentralizing (X : Mat) (hX : Xᵀ = -X) :
    (∀ i : P, Commute X (typeAConsecutivePlaneGenerator i)) ↔
      X ∈ Submodule.span ℝ (Set.range (typeAConsecutivePlaneGenerator (n := n))) := by
  classical
  have hskew (u v : J) : X u v = -X v u :=
    congrArg (fun M : Mat ↦ M v u) hX
  have hdiag (u : J) : X u u = 0 := by linarith [hskew u u]
  have hzeros (i j : P) (hij : i ≠ j) :
      typeAConsecutivePlaneGenerator i * typeAConsecutivePlaneGenerator j = 0 := by
    simp [typeAConsecutivePlaneGenerator, Matrix.mul_sub, Matrix.sub_mul,
      endpoints_disjoint hij]
  constructor
  · intro h
    let c (i : P) := X (a i) (b i)
    suffices he : X = ∑ i : P, c i • typeAConsecutivePlaneGenerator i by
      rw [he]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩)
    ext u v
    have hsingle (i : P) (j : P) (hij : j ≠ i) (s : Bool) :
        (c j • typeAConsecutivePlaneGenerator j) u (typeAConsecutivePlaneEmbedding n (i, s)) = 0 := by
      simp [typeAConsecutivePlaneGenerator, Matrix.single_apply, endpoints_disjoint hij]
    have hsum (i : P) (s : Bool) :
        (∑ j : P, c j • typeAConsecutivePlaneGenerator j) u
          (typeAConsecutivePlaneEmbedding n (i, s)) =
        (c i • typeAConsecutivePlaneGenerator i) u (typeAConsecutivePlaneEmbedding n (i, s)) := by
      rw [Matrix.sum_apply, Finset.sum_eq_single i]
      · intro j _ hj
        exact hsingle i j hj s
      · simp
    by_cases hv : v.val < 2 * ((n + 1) / 2)
    · obtain ⟨i, rfl | rfl⟩ := exists_consecutivePlaneEndpoint v hv
      · rw [hsum i false]
        by_cases hu₀ : u = a i
        · subst u
          simp [typeAConsecutivePlaneGenerator, Matrix.single_apply, endpoints_distinct i,
            (endpoints_distinct i).symm, hdiag]
        by_cases hu₁ : u = b i
        · subst u
          simp [typeAConsecutivePlaneGenerator, Matrix.single_apply, endpoints_distinct i,
            (endpoints_distinct i).symm, c, hskew (b i) (a i)]
        have hz := (commute_skewPlane_entries X i (h i) u hu₀ hu₁).1
        simp [typeAConsecutivePlaneGenerator, Ne.symm hu₀, Ne.symm hu₁, hz]
      · rw [hsum i true]
        by_cases hu₀ : u = a i
        · subst u
          simp [typeAConsecutivePlaneGenerator, Matrix.single_apply, endpoints_distinct i,
            (endpoints_distinct i).symm, c]
        by_cases hu₁ : u = b i
        · subst u
          simp [typeAConsecutivePlaneGenerator, Matrix.single_apply, endpoints_distinct i,
            (endpoints_distinct i).symm, hdiag]
        have hz := (commute_skewPlane_entries X i (h i) u hu₀ hu₁).2
        simp [typeAConsecutivePlaneGenerator, Ne.symm hu₀, Ne.symm hu₁, hz]
    · have hno (i : P) : v ≠ a i ∧ v ≠ b i := by
        constructor
        · rintro rfl
          have hi := i.isLt
          apply hv
          change 2 * i.val < _
          omega
        · rintro rfl
          have hi := i.isLt
          apply hv
          change 2 * i.val + 1 < _
          omega
      have hz : X u v = 0 := by
        by_cases hu : u.val < 2 * ((n + 1) / 2)
        · obtain ⟨i, rfl | rfl⟩ := exists_consecutivePlaneEndpoint u hu
          · rw [hskew (a i) v, (commute_skewPlane_entries X i (h i) v (hno i).1 (hno i).2).1,
              neg_zero]
          · rw [hskew (b i) v, (commute_skewPlane_entries X i (h i) v (hno i).1 (hno i).2).2,
              neg_zero]
        · have he : u = v := Fin.ext (by have hu' := u.isLt; have hv' := v.isLt; omega)
          rw [he, hdiag]
      rw [hz, Matrix.sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro i _
      simp [typeAConsecutivePlaneGenerator, Ne.symm (hno i).1, Ne.symm (hno i).2]
  · intro h i
    let Y := typeAConsecutivePlaneGenerator i
    let S : Submodule ℝ Mat := LinearMap.ker
      ((LinearMap.mulRight ℝ Y) - (LinearMap.mulLeft ℝ Y))
    have hS : Submodule.span ℝ (Set.range (typeAConsecutivePlaneGenerator (n := n))) ≤ S := by
      apply Submodule.span_le.mpr
      rintro Z ⟨j, rfl⟩
      change typeAConsecutivePlaneGenerator j * Y - Y * typeAConsecutivePlaneGenerator j = 0
      by_cases hj : j = i
      · subst j
        exact sub_self _
      · rw [show Y = typeAConsecutivePlaneGenerator i from rfl, hzeros j i hj,
          hzeros i j (Ne.symm hj), sub_zero]
    exact sub_eq_zero.mp (show X * Y - Y * X = 0 from hS h)

local notation "SO" => Matrix.specialOrthogonalGroup J ℝ

variable {U : Type*} [Fintype U] [DecidableEq U]
  (e : Fin ((n + 1) / 2) → (Fin 2 ⊕ U) ≃ Fin (n + 1))
  (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
  (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))

private def planeRotationResidual (i : P) (t : ℝ) : Mat :=
  (Real.cos t - 1) • (Matrix.single (a i) (a i) 1 + Matrix.single (b i) (b i) 1) +
    Real.sin t • typeAConsecutivePlaneGenerator i

include he₀ he₁ in
private theorem planeRotation_eq_one_add_residual (i : P) (t : ℝ) :
    (typeACompactPlaneRotation (e i) t).val = 1 + planeRotationResidual i t := by
  ext x y
  obtain ⟨x, rfl⟩ := (e i).surjective x
  obtain ⟨y, rfl⟩ := (e i).surjective y
  simp only [typeACompactPlaneRotation_matrix, Matrix.submatrix_apply,
    (e i).symm_apply_apply]
  simp only [planeRotationResidual, typeAConsecutivePlaneGenerator, ← he₀ i, ← he₁ i,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.single_apply, (e i).injective.eq_iff]
  rcases x with x | x <;> rcases y with y | y
  · fin_cases x <;> fin_cases y <;> simp [sl2Rotation] <;> ring
  · simp
  · simp
  · by_cases h : x = y <;> simp [h]

private theorem planeRotationResidual_mul_eq_zero {i j : P} (hij : i ≠ j) (s t : ℝ) :
    planeRotationResidual i s * planeRotationResidual j t = 0 := by
  simp [planeRotationResidual, typeAConsecutivePlaneGenerator, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    endpoints_disjoint hij]

include he₀ he₁ in
/-- Rotations on different consecutive coordinate planes commute in
the original special orthogonal group. -/
theorem typeA_consecutivePlaneRotations_commute {i j : P} (hij : i ≠ j) (s t : ℝ) :
    Commute (typeACompactPlaneRotation (e i) s) (typeACompactPlaneRotation (e j) t) := by
  apply Subtype.ext
  change (typeACompactPlaneRotation (e i) s).val * (typeACompactPlaneRotation (e j) t).val =
    (typeACompactPlaneRotation (e j) t).val * (typeACompactPlaneRotation (e i) s).val
  rw [planeRotation_eq_one_add_residual e he₀ he₁, planeRotation_eq_one_add_residual e he₀ he₁]
  simp only [add_mul, mul_add, one_mul, mul_one,
    planeRotationResidual_mul_eq_zero hij, planeRotationResidual_mul_eq_zero hij.symm, add_zero]
  abel

include he₀ he₁ in
private theorem typeA_consecutivePlaneRotations_product_matrix (t : P → ℝ)
    (l : List P) (hl : l.Nodup) :
    ((l.map fun i ↦ typeACompactPlaneRotation (e i) (t i)).prod : SO).val =
      1 + (l.map fun i ↦ planeRotationResidual i (t i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hz (l' : List P) (hsub : ∀ j ∈ l', i ≠ j) :
        planeRotationResidual i (t i) * (l'.map fun j ↦ planeRotationResidual j (t j)).sum = 0 := by
      induction l' with
      | nil => simp
      | cons j l' ih' =>
        simp only [List.map_cons, List.sum_cons, Matrix.mul_add,
          planeRotationResidual_mul_eq_zero (hsub j (List.mem_cons_self ..)),
          ih' (fun k hk ↦ hsub k (List.mem_cons_of_mem _ hk)), add_zero]
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change (typeACompactPlaneRotation (e i) (t i)).val *
      ((l.map fun j ↦ typeACompactPlaneRotation (e j) (t j)).prod : SO).val = _
    rw [planeRotation_eq_one_add_residual e he₀ he₁, ih hl]
    simp only [add_mul, mul_add, one_mul, mul_one,
      hz l (fun j hj h ↦ hi (h.symm ▸ hj)), add_zero]
    abel

include he₀ he₁ in
/-- The ordered product on all the consecutive planes has the identity
plus the sum of their residual matrices as its matrix. -/
theorem typeA_allConsecutivePlaneRotations_product_matrix (t : P → ℝ) :
    (((Finset.univ : Finset P).toList.map
      fun i ↦ typeACompactPlaneRotation (e i) (t i)).prod : SO).val =
      1 + ∑ i, planeRotationResidual i (t i) := by
  rw [typeA_consecutivePlaneRotations_product_matrix e he₀ he₁ _ _ (Finset.nodup_toList _),
    ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

private theorem sum_consecutivePlaneRotations_residual_diagonal (t : P → ℝ)
    (i : P) (s : Bool) :
    (∑ j, planeRotationResidual j (t j))
        (typeAConsecutivePlaneEmbedding n (i, s)) (typeAConsecutivePlaneEmbedding n (i, s)) =
      Real.cos (t i) - 1 := by
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · cases s <;> simp [planeRotationResidual, typeAConsecutivePlaneGenerator,
      Matrix.single_apply, endpoints_distinct i, (endpoints_distinct i).symm]
  · intro j _ hj
    simp [planeRotationResidual, typeAConsecutivePlaneGenerator,
      Matrix.single_apply, hj]
  · simp

include he₀ he₁ in
/-- If the product of the standard plane rotations is the identity,
every angle is an integral multiple of two pi. -/
theorem typeA_consecutivePlaneRotations_periods_of_product_eq_one (t : P → ℝ)
    (ht : ((Finset.univ : Finset P).toList.map
      fun i ↦ typeACompactPlaneRotation (e i) (t i)).prod = (1 : SO)) :
    ∀ i, ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) = t i := by
  intro i
  apply (Real.cos_eq_one_iff (t i)).mp
  have h := congrArg (fun g : SO ↦ g.val (a i) (a i)) ht
  change (((Finset.univ : Finset P).toList.map
    fun i ↦ typeACompactPlaneRotation (e i) (t i)).prod : SO).val (a i) (a i) =
      (1 : Mat) (a i) (a i) at h
  rw [typeA_allConsecutivePlaneRotations_product_matrix e he₀ he₁, Matrix.add_apply,
    sum_consecutivePlaneRotations_residual_diagonal t i false] at h
  simp only [Matrix.one_apply_eq] at h
  linarith

include he₀ he₁ in
/-- In even dimension the product of the half rotations in all the
consecutive planes is the negative identity matrix. -/
theorem typeA_consecutivePlaneHalfRotations_product_matrix_of_even
    (hn : 2 * ((n + 1) / 2) = n + 1) :
    (((Finset.univ : Finset P).toList.map
      fun i ↦ typeACompactPlaneRotation (e i) Real.pi).prod : SO).val = (-1 : Mat) := by
  rw [typeA_allConsecutivePlaneRotations_product_matrix e he₀ he₁ (fun _ ↦ Real.pi)]
  ext u v
  by_cases h : u = v
  · subst v
    have hu : u.val < 2 * ((n + 1) / 2) := by rw [hn]; exact u.isLt
    obtain ⟨i, h | h⟩ := exists_consecutivePlaneEndpoint u hu
    · rw [h, Matrix.add_apply,
        sum_consecutivePlaneRotations_residual_diagonal (fun _ ↦ Real.pi) i false]
      norm_num
    · rw [h, Matrix.add_apply,
        sum_consecutivePlaneRotations_residual_diagonal (fun _ ↦ Real.pi) i true]
      norm_num
  · rw [Matrix.add_apply, Matrix.one_apply_ne h, Matrix.neg_apply, Matrix.one_apply_ne h,
      neg_zero, zero_add, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have ha : ¬ (a i = u ∧ a i = v) := fun hh ↦ h (hh.1.symm.trans hh.2)
    have hb : ¬ (b i = u ∧ b i = v) := fun hh ↦ h (hh.1.symm.trans hh.2)
    simp [planeRotationResidual, Matrix.single_apply, ha, hb]

end Langlands.RealCoveringGroups
