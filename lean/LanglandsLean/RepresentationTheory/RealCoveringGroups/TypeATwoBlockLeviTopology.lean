import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLevi
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLieGroup

/-! # The two-block identification in the inherited matrix topology -/

noncomputable section

open Matrix Topology
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

local notation "Levi[" e "]" => typeAParabolicLeviSubgroup (typeATwoBlockWeights (e))

/-- The matrix of the Levi comparison is the reindexed block diagonal matrix. -/
theorem typeATwoBlockLeviMulEquiv_matrix (e : J ≃ A ⊕ D) (x : GL A ℝ × GL D ℝ) :
    (typeATwoBlockLeviMulEquiv e x).val.val =
      (Matrix.fromBlocks (x.1 : Matrix A A ℝ) 0 0 (x.2 : Matrix D D ℝ)).submatrix e e := by
  ext i j
  have h := congrArg (fun M : Matrix (A ⊕ D) (A ⊕ D) ℝ ↦ M (e i) (e j))
    (typeATwoBlockLeviMulEquiv_submatrix e x)
  change (typeATwoBlockLeviMulEquiv e x).val.val (e.symm (e i)) (e.symm (e j)) = _ at h
  simpa only [Matrix.submatrix_apply, e.symm_apply_apply] using h

private theorem typeATwoBlockLeviMulEquiv_symm_blocks (e : J ≃ A ⊕ D) (y : Levi[e]) :
    (((typeATwoBlockLeviMulEquiv e).symm y).1 : Matrix A A ℝ) =
        (y.val.val.submatrix e.symm e.symm).toBlocks₁₁ ∧
      (((typeATwoBlockLeviMulEquiv e).symm y).2 : Matrix D D ℝ) =
        (y.val.val.submatrix e.symm e.symm).toBlocks₂₂ := by
  have h := typeATwoBlockLeviMulEquiv_submatrix e ((typeATwoBlockLeviMulEquiv e).symm y)
  rw [MulEquiv.apply_symm_apply] at h
  exact ⟨(congrArg Matrix.toBlocks₁₁ h).symm, (congrArg Matrix.toBlocks₂₂ h).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original block diagonal comparison is a homeomorphism in the
inherited matrix topologies.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
def typeATwoBlockLeviHomeomorph (e : J ≃ A ⊕ D) : (GL A ℝ × GL D ℝ) ≃ₜ Levi[e] := by
  let E := typeATwoBlockLeviMulEquiv e
  refine ⟨E.toEquiv, ?_, ?_⟩
  · change Continuous (E : GL A ℝ × GL D ℝ → Levi[e])
    apply continuous_induced_rng.mpr
    apply Units.isOpenEmbedding_val.continuous_iff.mpr
    have hA : Continuous (fun x : GL A ℝ × GL D ℝ ↦ (x.1 : Matrix A A ℝ)) :=
      Units.continuous_val.comp continuous_fst
    have hD : Continuous (fun x : GL A ℝ × GL D ℝ ↦ (x.2 : Matrix D D ℝ)) :=
      Units.continuous_val.comp continuous_snd
    exact ((hA.matrix_fromBlocks continuous_const continuous_const hD).matrix_submatrix e e).congr
      fun x ↦ (typeATwoBlockLeviMulEquiv_matrix e x).symm
  · change Continuous (E.symm : Levi[e] → GL A ℝ × GL D ℝ)
    have hM : Continuous (fun y : Levi[e] ↦ (y.val : Matrix J J ℝ)) :=
      Units.continuous_val.comp continuous_subtype_val
    apply Continuous.prodMk
    · apply Units.isOpenEmbedding_val.continuous_iff.mpr
      exact (hM.matrix_submatrix (e.symm ∘ Sum.inl) (e.symm ∘ Sum.inl)).congr
        fun y ↦ (typeATwoBlockLeviMulEquiv_symm_blocks e y).1.symm
    · apply Units.isOpenEmbedding_val.continuous_iff.mpr
      exact (hM.matrix_submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)).congr
        fun y ↦ (typeATwoBlockLeviMulEquiv_symm_blocks e y).2.symm

end Langlands.RealCoveringGroups
