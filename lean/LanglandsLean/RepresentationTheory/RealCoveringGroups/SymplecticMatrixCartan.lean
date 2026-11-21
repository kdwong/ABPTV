import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.StdBasis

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
    diagonal (symplecticDiagonalCoordinate v) ∈ 𝔰𝔭 := by
  have hv : symplecticDiagonalCoordinate v = Sum.elim v (fun i ↦ -v i) := by
    funext p
    cases p <;> rfl
  rw [hv, ← fromBlocks_diagonal, fromBlocks_mem_symplecticLie_iff]
  simp

/-- The Lie subalgebra of the diagonal infinitesimal symplectic matrices.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
def symplecticDiagonalCartan : LieSubalgebra ℝ 𝔰𝔭 where
  carrier := {X | (X : SMat).IsDiag}
  add_mem' := fun hX hY ↦ hX.add hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun c _ hX ↦ hX.smul c
  lie_mem' := fun {X Y} hX hY ↦ by
    change ((X : SMat) * (Y : SMat) - (Y : SMat) * (X : SMat)).IsDiag
    rw [← hX.diagonal_diag, ← hY.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)

theorem symplectic_diagonal_bracket_entry (v : J → ℝ) (X : SMat) (p q : J) :
    ⁅diagonal v, X⁆ p q = (v p - v q) * X p q := by
  change (diagonal v * X - X * diagonal v) p q = _
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

omit [Fintype ι] in
private theorem symplecticDiagonalCoordinate_separates {p q : J} (hpq : p ≠ q) :
    ∃ v : ι → ℝ, symplecticDiagonalCoordinate v p ≠ symplecticDiagonalCoordinate v q := by
  rcases p with i | i <;> rcases q with j | j
  · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inl h)
    exact ⟨Pi.single i 1, by simp [symplecticDiagonalCoordinate, hij.symm]⟩
  · refine ⟨Pi.single i 1, ?_⟩
    by_cases hij : i = j
    · subst j
      norm_num [symplecticDiagonalCoordinate]
    · simp [symplecticDiagonalCoordinate, Ne.symm hij]
  · refine ⟨Pi.single i 1, ?_⟩
    by_cases hij : i = j
    · subst j
      norm_num [symplecticDiagonalCoordinate]
    · simp [symplecticDiagonalCoordinate, Ne.symm hij]
  · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inr h)
    exact ⟨Pi.single i 1, by simp [symplecticDiagonalCoordinate, hij.symm]⟩

/-- The diagonal symplectic Lie subalgebra is a Cartan subalgebra.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem isCartanSubalgebra_symplecticDiagonalCartan :
    (symplecticDiagonalCartan (ι := ι)).IsCartanSubalgebra := by
  let a := symplecticDiagonalCartan (ι := ι)
  let : IsLieAbelian a := ⟨by
    intro X Y
    apply Subtype.ext
    apply Subtype.ext
    have hX : ((X : 𝔰𝔭) : SMat).IsDiag := X.property
    have hY : ((Y : 𝔰𝔭) : SMat).IsDiag := Y.property
    change ((X : 𝔰𝔭) : SMat) * ((Y : 𝔰𝔭) : SMat) -
      ((Y : 𝔰𝔭) : SMat) * ((X : 𝔰𝔭) : SMat) = 0
    rw [← hX.diagonal_diag, ← hY.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm, sub_self]⟩
  refine ⟨inferInstance, le_antisymm ?_ a.le_normalizer⟩
  intro X hX p q hpq
  obtain ⟨v, hv⟩ := symplecticDiagonalCoordinate_separates hpq
  let Y : 𝔰𝔭 := ⟨diagonal (symplecticDiagonalCoordinate v), diagonal_symplectic_mem v⟩
  have hY : Y ∈ a := Matrix.isDiag_diagonal _
  have hYX : ((⁅Y, X⁆ : 𝔰𝔭) : SMat).IsDiag := (a.mem_normalizer_iff' X).mp hX Y hY
  have hz := hYX hpq
  change ⁅diagonal (symplecticDiagonalCoordinate v), (X : SMat)⁆ p q = 0 at hz
  rw [symplectic_diagonal_bracket_entry] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hv)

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
  let v := symplecticDiagonalCoordinate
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
    rw [hdiag, symplectic_diagonal_bracket_entry, Matrix.smul_apply, smul_eq_mul]
    by_cases hpq : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := hpq
      rfl
    · simp [hpq]
  exact Module.End.genEigenspace_restrict_eq_top hstable hspan

end Langlands.RealCoveringGroups
