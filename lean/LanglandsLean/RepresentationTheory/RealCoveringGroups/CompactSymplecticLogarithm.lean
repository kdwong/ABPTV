import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexMatrixRealification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitaryMatrixLogarithm
import Mathlib.Topology.Connected.PathConnected

/-! # Skew-symmetric logarithms of orthogonal symplectic matrices

Home node: unitary_shimura.symplectic_orthogonal_complex_action.
-/

namespace Langlands.RealCoveringGroups

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "K" => (symplecticOrthogonalSubgroup ι : Type _)
local notation "C" => Matrix ι ι ℂ
local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

/-- Realification recovers an orthogonal symplectic matrix from its complex coordinates.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem complexMatrixRealification_symplecticOrthogonalComplexMatrix (g : K) :
    complexMatrixRealification (symplecticOrthogonalComplexMatrix g) = (g.val : R) := by
  ext (i | i) (j | j)
  · simp [complexMatrixRealification, symplecticOrthogonalComplexMatrix_entry, Complex.mul_re]
  · simp [complexMatrixRealification, symplecticOrthogonalComplexMatrix_entry, Complex.mul_im,
      (symplecticOrthogonal_column_pair g i j).2]
  · simp [complexMatrixRealification, symplecticOrthogonalComplexMatrix_entry, Complex.mul_im]
  · simp [complexMatrixRealification, symplecticOrthogonalComplexMatrix_entry, Complex.mul_re,
      (symplecticOrthogonal_column_pair g i j).1]

/-- Every orthogonal symplectic matrix is the exponential of a skew-symmetric
element of the symplectic Lie algebra.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem exists_skewSymplectic_log_of_compact_matrix (g : K) :
    ∃ Z : skewAdjointMatricesLieSubalgebra (Matrix.J ι ℝ),
      (Z : R)ᵀ = -(Z : R) ∧ NormedSpace.exp (Z : R) = (g.val : R) := by
  let U : C := symplecticOrthogonalComplexMatrix g
  let f : C →ₐ[ℝ] R := complexMatrixRealification
  have hfU : f U = (g.val : R) := complexMatrixRealification_symplecticOrthogonalComplexMatrix g
  have hU : U ∈ unitary C := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    apply complexMatrixRealification_injective (ι := ι)
    change f (star U * U) = f 1
    rw [map_mul, map_one, show f (star U) = (f U)ᵀ from complexMatrixRealification_star U, hfU]
    exact (Matrix.mem_orthogonalGroup_iff' (A := (g.val : R))).mp g.property
  obtain ⟨L, hL, heL⟩ := exists_skewHermitian_log_of_mem_unitary U hU
  have hskew : (f L)ᵀ = -f L := by
    rw [← show f (star L) = (f L)ᵀ from complexMatrixRealification_star L, hL, map_neg]
  have hsp : f L ∈ skewAdjointMatricesLieSubalgebra (Matrix.J ι ℝ) := by
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, hskew, Matrix.neg_mul, Matrix.mul_neg]
    exact congrArg Neg.neg (complexMatrixRealification_commute_J L).eq
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  refine ⟨⟨f L, hsp⟩, hskew, ?_⟩
  change NormedSpace.exp (f L) = (g.val : R)
  let : NormedAlgebra ℚ C := NormedAlgebra.restrictScalars ℚ ℂ C
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  rw [← NormedSpace.map_exp f hf L, heL, hfU]

/-- In its matrix topology the orthogonal symplectic group is path connected.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem pathConnectedSpace_symplecticOrthogonalSubgroup : PathConnectedSpace K := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  have hjoin (g : K) : Joined 1 g := by
    obtain ⟨Z, hZ, heZ⟩ := exists_skewSymplectic_log_of_compact_matrix g
    obtain ⟨γ, hγ, heγ⟩ := exists_symplectic_exponentialHom (Z : R) Z.property
    have hc (t : ℝ) : γ (Multiplicative.ofAdd t) ∈ symplecticOrthogonalSubgroup ι := by
      change (γ (Multiplicative.ofAdd t) : R) ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ
      rw [Matrix.mem_orthogonalGroup_iff', heγ, ← Matrix.exp_transpose, Matrix.transpose_smul,
        hZ, smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (t • (Z : R))).neg_left,
        neg_add_cancel, NormedSpace.exp_zero]
    let q (t : ℝ) : K := ⟨γ (Multiplicative.ofAdd t), hc t⟩
    have hq : Continuous q := hγ.subtype_mk _
    have h0 : q 0 = 1 := by
      apply Subtype.ext
      exact γ.map_one
    have h1 : q 1 = g := by
      apply Subtype.ext
      apply Subtype.ext
      change (γ (Multiplicative.ofAdd 1) : R) = (g.val : R)
      rw [heγ, one_smul, heZ]
    simpa only [h0, h1] using (PathConnectedSpace.joined (0 : ℝ) 1).map hq
  exact ⟨⟨1⟩, fun a b ↦ (hjoin a).symm.trans (hjoin b)⟩

/-- A compact topology on the orthogonal symplectic group with continuous
matrix entries is connected, since its matrix inclusion is an embedding.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem connectedSpace_symplecticOrthogonalSubgroup_of_continuous_entries
    [TopologicalSpace K] [CompactSpace K]
    (hc : ∀ i j, Continuous (fun g : K ↦ (g.val : R) i j)) : ConnectedSpace K := by
  let f : K → R := fun g ↦ g.val.val
  have hf : Continuous f := continuous_pi fun i ↦ continuous_pi fun j ↦ hc i j
  have hr : IsPreconnected (Set.range f) := by
    letI : TopologicalSpace K := TopologicalSpace.induced (fun g : K ↦ g.val)
      (inferInstance : TopologicalSpace (Matrix.symplecticGroup ι ℝ))
    letI : PathConnectedSpace K := pathConnectedSpace_symplecticOrthogonalSubgroup
    exact (isConnected_range
      (continuous_subtype_val.comp continuous_subtype_val : Continuous f)).isPreconnected
  have he := hf.isClosedEmbedding (fun x y h ↦ Subtype.ext (Subtype.ext h))
  apply connectedSpace_iff_univ.mpr
  exact ⟨Set.univ_nonempty, he.isEmbedding.isInducing.isPreconnected_image.mp
    (by simpa using hr)⟩

end Langlands.RealCoveringGroups
