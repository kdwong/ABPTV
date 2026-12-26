import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.DiagonalBracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors

/-! # The diagonal splitting Cartan of the real symplectic Lie algebra -/

noncomputable section

open Matrix LieAlgebra LieModule Module
open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "J" => ι ⊕ ι
local notation "SMat" => Matrix J J ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

attribute [local instance] LieRing.ofAssociativeRing

theorem diagonal_symplectic_mem (v : ι → ℝ) :
    diagonal (signedDiagonalCoordinate v) ∈ 𝔰𝔭 := by
  have hv : signedDiagonalCoordinate v = Sum.elim v (fun i ↦ -v i) := by
    funext p
    cases p <;> rfl
  rw [hv, ← fromBlocks_diagonal, fromBlocks_mem_symplecticLie_iff]
  simp

/-- The Lie subalgebra of the diagonal infinitesimal symplectic matrices.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
def symplecticDiagonalCartan : LieSubalgebra ℝ 𝔰𝔭 :=
  diagonalPart 𝔰𝔭

/-- The diagonal symplectic Lie subalgebra is a Cartan subalgebra.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem isCartanSubalgebra_symplecticDiagonalCartan :
    (symplecticDiagonalCartan (ι := ι)).IsCartanSubalgebra :=
  isCartanSubalgebra_diagonalPart 𝔰𝔭 signedDiagonalCoordinate
    diagonal_symplectic_mem signedDiagonalCoordinate_separates

set_option maxHeartbeats 1000000 in
/-- The adjoint action of the diagonal symplectic Cartan is triangularizable
over the real numbers.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem isTriangularizable_symplecticDiagonalCartan :
    IsTriangularizable ℝ (symplecticDiagonalCartan (ι := ι)) 𝔰𝔭 := by
  refine ⟨fun H ↦ ?_⟩
  let f := toEnd ℝ SMat SMat ((H : 𝔰𝔭) : SMat)
  have hstable (X : SMat) (hX : X ∈ (𝔰𝔭).toSubmodule) :
      f X ∈ (𝔰𝔭).toSubmodule := (𝔰𝔭).lie_mem (H : 𝔰𝔭).property hX
  let v := signedDiagonalCoordinate
    (fun i ↦ ((H : 𝔰𝔭) : SMat) (.inl i) (.inl i))
  have hdiag : ((H : 𝔰𝔭) : SMat) = diagonal v :=
    diagonal_eq_symplecticDiagonalCoordinate (H : 𝔰𝔭) H.property
  have hspan : (⨆ μ : ℝ, f.genEigenspace μ ⊤) = ⊤ := by
    rw [eq_top_iff, ← (Matrix.stdBasis ℝ J J).span_eq, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [Matrix.stdBasis_eq_single]
    apply (le_iSup (fun μ : ℝ ↦ f.genEigenspace μ ⊤) (v i - v j))
    apply Module.End.eigenspace_le_maxGenEigenspace
    apply Module.End.mem_eigenspace_iff.mpr
    ext p q
    change ⁅((H : 𝔰𝔭) : SMat), single i j (1 : ℝ)⁆ p q =
      ((v i - v j) • single i j (1 : ℝ)) p q
    rw [hdiag, Langlands.diagonal_lie_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hpq : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := hpq
      rfl
    · simp [hpq]
  exact Module.End.genEigenspace_restrict_eq_top hstable hspan

end Langlands.RealCoveringGroups
