import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticGroupCartanCentralizer
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exponential and sign factors of the symplectic diagonal Cartan

Home node: unitary_shimura.type_c_compact_normalizer.
-/

noncomputable section

open Matrix LieAlgebra
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

/-- Every diagonal symplectic matrix is the product of a compact symplectic
diagonal sign matrix and the exponential of a diagonal symplectic Lie element.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem exists_compactSymplectic_mul_exp_of_mem_diagonal
    (g : Matrix.symplecticGroup ι ℝ) (hg : g ∈ symplecticDiagonalMatrixSubgroup ι) :
    ∃ (k : symplecticOrthogonalSubgroup ι) (Z : 𝔰𝔭),
      k.val ∈ symplecticDiagonalMatrixSubgroup ι ∧ (Z : M).IsDiag ∧
      (g : M) = (k.val : M) * NormedSpace.exp (Z : M) := by
  let u (i : ι) := g.val.diag (Sum.inl i)
  let v (i : ι) := g.val.diag (Sum.inr i)
  have hdiag : g.val.IsDiag := hg
  have huv : g.val = fromBlocks (diagonal u) 0 0 (diagonal v) := by
    rw [← hdiag.diagonal_diag, fromBlocks_diagonal]
    congr 1
    funext p
    cases p <;> rfl
  have hform := g.property
  rw [huv, SymplecticGroup.fromBlocks_mem_iff] at hform
  have hp : ∀ i, u i * v i = 1 := by
    have h := hform.2.2
    rw [transpose_zero, Matrix.zero_mul, sub_zero, diagonal_transpose,
      diagonal_mul_diagonal, ← Matrix.diagonal_one] at h
    exact fun i ↦ congrFun (diagonal_injective h) i
  have hu (i : ι) : u i ≠ 0 := by
    intro e
    simpa [e] using hp i
  let s (i : ι) : ℝ := if 0 < u i then 1 else -1
  have hs (i : ι) : s i * s i = 1 := by
    by_cases hi : 0 < u i <;> simp [s, hi]
  have hsu (i : ι) : s i * |u i| = u i := by
    by_cases hi : 0 < u i
    · simp [s, hi, abs_of_pos hi]
    · simp [s, hi, abs_of_nonpos (le_of_not_gt hi)]
  have hsv (i : ι) : s i * (|u i|)⁻¹ = v i := by
    apply mul_right_cancel₀ (hu i)
    rw [mul_comm (v i), hp]
    calc
      s i * (|u i|)⁻¹ * u i = s i * (|u i|)⁻¹ * (s i * |u i|) := by
        exact congrArg (s i * (|u i|)⁻¹ * ·) (hsu i).symm
      _ = (s i * s i) * ((|u i|)⁻¹ * |u i|) := by ring
      _ = 1 := by rw [hs, inv_mul_cancel₀ (abs_ne_zero.mpr (hu i)), mul_one]
  let S : M := fromBlocks (diagonal s) 0 0 (diagonal s)
  have hS : S ∈ symplecticGroup ι ℝ := by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    simp only [diagonal_transpose, transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, diagonal_mul_diagonal, eq_self, true_and, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext hs)
  have ho : S ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    dsimp only [S]
    rw [fromBlocks_diagonal, diagonal_transpose, diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun p ↦ by cases p <;> apply hs)
  let w (i : ι) := Real.log |u i|
  let Z : 𝔰𝔭 := ⟨diagonal (symplecticDiagonalCoordinate w), diagonal_symplectic_mem w⟩
  refine ⟨⟨⟨S, hS⟩, ho⟩, Z, (isDiag_diagonal _).fromBlocks (isDiag_diagonal _),
    isDiag_diagonal _, ?_⟩
  change g.val = S * NormedSpace.exp (diagonal (symplecticDiagonalCoordinate w))
  rw [huv, show S = _ from fromBlocks_diagonal s s, fromBlocks_diagonal, Matrix.exp_diagonal,
    diagonal_mul_diagonal]
  apply congrArg diagonal
  funext p
  have he (i : ι) : Real.exp (w i) = |u i| := Real.exp_log (abs_pos.mpr (hu i))
  cases p with
  | inl i =>
    simpa [symplecticDiagonalCoordinate, Pi.exp_def, ← Real.exp_eq_exp_ℝ, he i] using (hsu i).symm
  | inr i =>
    simpa [symplecticDiagonalCoordinate, Pi.exp_def, ← Real.exp_eq_exp_ℝ, Real.exp_neg, he i]
      using (hsv i).symm

/-- A symplectic group homomorphism whose image contains the compact subgroup
and all exponentials of diagonal Lie elements contains the diagonal Cartan.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem symplecticDiagonalMatrixSubgroup_le_range_of_exp_and_compact {G : Type*} [Group G]
    (F : G →* Matrix.symplecticGroup ι ℝ) (hK : symplecticOrthogonalSubgroup ι ≤ F.range)
    (hExp : ∀ Z : 𝔰𝔭, (Z : M).IsDiag → ∃ x : G, (F x : M) = NormedSpace.exp (Z : M)) :
    symplecticDiagonalMatrixSubgroup ι ≤ F.range := by
  intro g hg
  obtain ⟨k, Z, _, hZ, hfactor⟩ := exists_compactSymplectic_mul_exp_of_mem_diagonal g hg
  obtain ⟨x, hx⟩ := hK k.property
  obtain ⟨y, hy⟩ := hExp Z hZ
  refine ⟨x * y, Subtype.ext ?_⟩
  rw [map_mul]
  change (F x : M) * (F y : M) = (g : M)
  rw [hx, hy, hfactor]

end Langlands.RealCoveringGroups
