import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Centralizer of the paired split orthogonal directions -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

private theorem pairedEntries_of_commute {I : Type*} [Fintype I] [DecidableEq I]
    (g : Matrix I I ℝ) {p q : I} (hpq : p ≠ q)
    (h : Commute g (Matrix.single p q 1 + Matrix.single q p 1)) :
    g p p = g q q ∧ g p q = g q p ∧
    ∀ i, i ≠ p → i ≠ q → g i p = 0 ∧ g i q = 0 ∧ g p i = 0 ∧ g q i = 0 := by
  have entry (i j : I) :=
    congrArg (fun m : Matrix I I ℝ ↦ m i j) h.eq
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply] at entry
  refine ⟨?_, ?_, fun i hip hiq ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa [Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, hpq, hpq.symm]
      using entry p q
  · simpa [Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, hpq, hpq.symm]
      using entry p p
  · simpa [Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, hpq, hpq.symm, hip, hiq]
      using entry i q
  · simpa [Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, hpq, hpq.symm, hip, hiq]
      using entry i p
  · simpa [Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, hpq, hpq.symm, hip, hiq]
      using (entry q i).symm
  · simpa [Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, hpq, hpq.symm, hip, hiq]
      using (entry p i).symm

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

local notation "S" => T ⊕ J
local notation "M" => Matrix S S ℝ
local notation "pos" => fun (e : J ↪ T) (j : J) ↦ (Sum.inl (e j) : S)
local notation "neg" => fun (j : J) ↦ (Sum.inr j : S)
local notation "L[" e "," x "]" => (Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e x)
  (orthogonalProductSplitDiagonal e x)ᵀ 0 : M)
local notation "B" => LieAlgebra.Orthogonal.indefiniteDiagonal T J ℝ

omit [Fintype J] [Fintype T] in
private theorem splitDirection_single (e : J ↪ T) (j : J) :
    L[e,Pi.single j 1] = Matrix.single (pos e j) (neg j) 1 + Matrix.single (neg j) (pos e j) 1 := by
  ext (i | i) (k | k)
  · simp
  · by_cases h : k = j
    · subst k
      simp [Matrix.single_apply, orthogonalProductSplitDiagonal, eq_comm]
    · simp [orthogonalProductSplitDiagonal, Pi.single_apply, h, Ne.symm h]
  · by_cases h : i = j
    · subst i
      simp [Matrix.single_apply, orthogonalProductSplitDiagonal, eq_comm]
    · simp [orthogonalProductSplitDiagonal, Pi.single_apply, h, Ne.symm h]
  · simp

private def pairedSumEquiv (J : Type*) : Fin 2 × J ≃ J ⊕ J where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun := Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j))
  left_inv := fun ⟨i,j⟩ ↦ by fin_cases i <;> simp
  right_inv := fun i ↦ by cases i <;> simp

local notation "Rest[" e "]" => { i : T // i ∉ Set.range e }

private def pairedCoordinateEquiv (e : J ↪ T) : (Fin 2 × J) ⊕ Rest[e] ≃ S := by
  classical
  let p : J ⊕ Rest[e] ≃ T :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  exact (Equiv.sumCongr (pairedSumEquiv J) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc J J Rest[e]).trans <|
    (Equiv.sumCongr (Equiv.refl J) (Equiv.sumComm J Rest[e])).trans <|
    (Equiv.sumAssoc J Rest[e] J).symm.trans (Equiv.sumCongr p (Equiv.refl J))

omit [Fintype T] [DecidableEq J] in
@[simp] private theorem pairedCoordinateEquiv_inl_zero (e : J ↪ T) (j : J) :
    pairedCoordinateEquiv e (.inl (0, j)) = pos e j := rfl

omit [Fintype T] [DecidableEq J] in
@[simp] private theorem pairedCoordinateEquiv_inl_one (e : J ↪ T) (j : J) :
    pairedCoordinateEquiv e (.inl (1, j)) = neg j := rfl

omit [Fintype T] [DecidableEq J] in
@[simp] private theorem pairedCoordinateEquiv_inr (e : J ↪ T) (i : Rest[e]) :
    pairedCoordinateEquiv e (.inr i) = .inl i.val := rfl

private theorem pairedEntry_norm (e : J ↪ T) (g : M) (hform : gᵀ * B * g = B) (j : J)
    (hcol : ∀ i, i ≠ pos e j → i ≠ neg j → g i (pos e j) = 0) :
    g (pos e j) (pos e j) ^ 2 - g (neg j) (pos e j) ^ 2 = 1 := by
  classical
  let p := pos e j
  let q := neg j
  have hpq : p ≠ q := by simp [p, q]
  let s : S → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let f : S → ℝ := fun i ↦ g i p * s i * g i p
  have h : ∑ i, f i = 1 := by
    have hpp := congrArg (fun m : M ↦ m p p) hform
    change ((gᵀ * Matrix.diagonal s) * g) p p = (Matrix.diagonal s) p p at hpp
    have hd : gᵀ * Matrix.diagonal s = Matrix.of (fun i j ↦ g j i * s j) := by
      ext i j
      rw [Matrix.mul_diagonal]
      rfl
    rw [hd] at hpp
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply_eq,
      show s p = 1 by rfl, f] using hpp
  have hf : ∑ i ∈ ({p, q} : Finset S), f i = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hpi : i ≠ p := fun he ↦ hi (by simp [he])
    have hqi : i ≠ q := fun he ↦ hi (by simp [he])
    have hz : g i p = 0 := hcol i hpi hqi
    simp [f, hz]
  have he := hf.trans h
  rw [Finset.sum_pair hpq] at he
  simpa [f, p, q, s, pow_two, sub_eq_add_neg] using he

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the odd and equal split signatures, the centralizer of the paired
split directions in the determinant-one isometry group is the paired
Cartan set.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem mem_orthogonalSplitCartanMatrices_iff_commute (e : J ↪ T)
    [Subsingleton Rest[e]] (g : M) (hform : gᵀ * B * g = B) (hdet : g.det = 1) :
    g ∈ orthogonalSplitCartanMatrices e ↔ ∀ x : J → ℝ, Commute g L[e,x] := by
  classical
  constructor
  · rintro ⟨a, b, _, rfl⟩ x
    exact commute_orthogonalSplitCartanMatrix_splitDirection e a b x
  intro h
  have hpair (j : J) :=
    pairedEntries_of_commute g (show pos e j ≠ neg j by simp)
      (splitDirection_single e j ▸ h (Pi.single j 1))
  let a (j : J) := g (pos e j) (pos e j)
  let b (j : J) := g (pos e j) (neg j)
  have hab (j : J) : a j ^ 2 - b j ^ 2 = 1 := by
    have hn := pairedEntry_norm e g hform j (fun i hp hq ↦ ((hpair j).2.2 i hp hq).1)
    simpa only [a, b, (hpair j).2.1] using hn
  let Q := pairedCoordinateEquiv e
  let P (j : J) : Matrix (Fin 2) (Fin 2) ℝ := !![a j, b j; b j, a j]
  let R : Matrix Rest[e] Rest[e] ℝ := Matrix.of (fun i j ↦ g (.inl i.val) (.inl j.val))
  have hdiag : g.submatrix Q Q = Matrix.fromBlocks (Matrix.blockDiagonal P) 0 0 R := by
    ext (⟨i,j⟩ | i) (⟨k,l⟩ | k)
    · by_cases hjl : j = l
      · subst l
        fin_cases i <;> fin_cases k <;>
          simp [Q, P, a, b, Matrix.blockDiagonal_apply, ← (hpair j).1, ← (hpair j).2.1]
      · have hh := (hpair l).2.2
        fin_cases i <;> fin_cases k <;>
          simp [Q, Matrix.blockDiagonal_apply, hjl,
            (hh (pos e j) (by simpa using hjl) (by simp)).1,
            (hh (pos e j) (by simpa using hjl) (by simp)).2.1,
            (hh (neg j) (by simp) (by simpa using hjl)).1,
            (hh (neg j) (by simp) (by simpa using hjl)).2.1]
    · have hp : (Sum.inl k.val : S) ≠ pos e j := fun he ↦ k.property ⟨j, (Sum.inl.inj he).symm⟩
      have hh := (hpair j).2.2 (.inl k.val) hp (by simp)
      fin_cases i <;> simp [Q, hh.2.2.1, hh.2.2.2]
    · have hp : (Sum.inl i.val : S) ≠ pos e l := fun he ↦ i.property ⟨l, (Sum.inl.inj he).symm⟩
      have hh := (hpair l).2.2 (.inl i.val) hp (by simp)
      fin_cases k <;> simp [Q, hh.1, hh.2.1]
    · rfl
  have hP (j : J) : (P j).det = 1 := by
    change Matrix.det !![a j, b j; b j, a j] = 1
    rw [Matrix.det_fin_two_of]
    simpa only [pow_two] using hab j
  have hR : R.det = 1 := by
    have h := congrArg Matrix.det hdiag
    rw [Matrix.det_submatrix_equiv_self, hdet, Matrix.det_fromBlocks_zero₁₂, Matrix.det_blockDiagonal] at h
    simpa [hP] using h.symm
  have hR' : R = 1 := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    let : Unique Rest[e] := ⟨⟨i⟩, fun k ↦ Subsingleton.elim k i⟩
    have he : R.det = R i i := Matrix.det_unique R
    simpa using he.symm.trans hR
  refine ⟨a, b, hab, ?_⟩
  have hmat : (orthogonalSplitCartanMatrix e a b).submatrix Q Q =
      Matrix.fromBlocks (Matrix.blockDiagonal P) 0 0 1 := by
    rw [orthogonalSplitCartanMatrix_blocks]
    ext (⟨i,j⟩ | i) (⟨k,l⟩ | k)
    · by_cases hjl : j = l
      · subst l
        fin_cases i <;> fin_cases k <;>
          simp [Q, P, Matrix.blockDiagonal_apply, orthogonalProductSplitDiagonal,
            e.injective.extend_apply]
      · fin_cases i <;> fin_cases k <;>
          simp [Q, Matrix.blockDiagonal_apply, orthogonalProductSplitDiagonal,
            hjl, Ne.symm hjl, e.injective.eq_iff]
    · have hp : k.val ≠ e j := fun he ↦ k.property ⟨j, he.symm⟩
      fin_cases i <;> simp [Q, orthogonalProductSplitDiagonal, hp, Ne.symm hp]
    · have hp : i.val ≠ e l := fun he ↦ i.property ⟨l, he.symm⟩
      fin_cases k <;> simp [Q, orthogonalProductSplitDiagonal, hp]
    · have hi : ¬ ∃ j, e j = i.val := i.property
      by_cases h : i = k
      · subst k
        simp [Q, Function.extend_apply' _ _ _ hi]
      · have hik : i.val ≠ k.val := fun he ↦ h (Subtype.ext he)
        simp [Q, h, hik]
  rw [hR'] at hdiag
  have he := hdiag.trans hmat.symm
  ext i j
  obtain ⟨i, rfl⟩ := Q.surjective i
  obtain ⟨j, rfl⟩ := Q.surjective j
  exact congrArg (fun A ↦ A i j) he

end Langlands.RealCoveringGroups
