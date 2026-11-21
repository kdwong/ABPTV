import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors

/-! # Compact matrix brackets for three distinct coordinates -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => (fun i j : ι ↦ single i j (1 : ℝ))

attribute [local instance] LieRing.ofAssociativeRing

theorem skewSingle_chain_bracket (i j k : ι) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    ⁅E i j - E j i, E j k - E k j⁆ = E i k - E k i := by
  simp [Ring.lie_def, sub_mul, mul_sub, hij, hjk, hik, Ne.symm hij, Ne.symm hjk, Ne.symm hik]

/-- The skew matrices on the ordered pairs ((i,j)) and ((j,k)), where
the three coordinates are distinct, satisfy the compact single-edge
double-bracket identities.

Blueprint: unitary_shimura.classical_compact_single_edge_matrix
-/
theorem compactSingleEdge_skewMatrix_brackets (i j k : ι)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let X := E i j - E j i
    let Y := E j k - E k j
    ⁅X, ⁅X, Y⁆⁆ = -Y ∧ ⁅Y, ⁅X, Y⁆⁆ = X := by
  let X := E i j - E j i
  let Y := E j k - E k j
  let Z := E i k - E k i
  have hXY : ⁅X, Y⁆ = Z := skewSingle_chain_bracket i j k hij hjk hik
  have hXZ : ⁅-X, Z⁆ = Y := by
    simpa only [X, Y, Z, neg_sub] using skewSingle_chain_bracket j i k hij.symm hik hjk
  have hYZ : ⁅Y, -Z⁆ = -X := by
    simpa only [X, Y, Z, neg_sub] using skewSingle_chain_bracket j k i hjk hik.symm hij.symm
  change ⁅X, ⁅X, Y⁆⁆ = -Y ∧ ⁅Y, ⁅X, Y⁆⁆ = X
  rw [hXY]
  constructor
  · rw [neg_lie, neg_eq_iff_eq_neg] at hXZ
    exact hXZ
  · rw [lie_neg, neg_inj] at hYZ
    exact hYZ

local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

private def duplicateBlocks : Matrix ι ι ℝ →+ R where
  toFun X := fromBlocks X 0 0 X
  map_zero' := fromBlocks_zero
  map_add' X Y := by simp [fromBlocks_add]

private theorem duplicateBlocks_lie (X Y : Matrix ι ι ℝ) :
    duplicateBlocks ⁅X, Y⁆ = ⁅duplicateBlocks X, duplicateBlocks Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub]
  change fromBlocks (X * Y) 0 0 (X * Y) - fromBlocks (Y * X) 0 0 (Y * X) =
    fromBlocks X 0 0 X * fromBlocks Y 0 0 Y - fromBlocks Y 0 0 Y * fromBlocks X 0 0 X
  simp [fromBlocks_multiply]

omit [Fintype ι] in
private theorem duplicateBlocks_skew (i j : ι) :
    duplicateBlocks (E i j - E j i) =
      symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i) := by
  ext (a | a) (b | b) <;> simp [duplicateBlocks, symplecticMatrixRootVector, Matrix.sub_apply]
  exact sub_eq_neg_add _ _

/-- The compact symplectic generators for the short difference roots
`e_i-e_j` and `e_j-e_k` satisfy the single-edge double-bracket identities.

Blueprint: unitary_shimura.classical_compact_single_edge_matrix
-/
theorem typeC_compactSingleEdge_matrix_brackets (i j k : ι)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let X : R := symplecticMatrixRootVector (.inl i) (.inl j) -
      symplecticMatrixRootVector (.inl j) (.inl i)
    let Y : R := symplecticMatrixRootVector (.inl j) (.inl k) -
      symplecticMatrixRootVector (.inl k) (.inl j)
    ⁅X, ⁅X, Y⁆⁆ = -Y ∧ ⁅Y, ⁅X, Y⁆⁆ = X := by
  obtain ⟨hX, hY⟩ := compactSingleEdge_skewMatrix_brackets i j k hij hjk hik
  dsimp only
  rw [← duplicateBlocks_skew, ← duplicateBlocks_skew]
  constructor
  · simpa only [duplicateBlocks_lie, map_neg] using congrArg duplicateBlocks hX
  · simpa only [duplicateBlocks_lie] using congrArg duplicateBlocks hY

end Langlands.RealCoveringGroups
