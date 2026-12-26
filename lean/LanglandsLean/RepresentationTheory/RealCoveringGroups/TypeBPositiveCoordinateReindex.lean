import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverBaseEquivalence

/-! The positive compact factor in the original and finite ordinal coordinates. -/

noncomputable section

open Matrix RealCoveringGroup
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option Elab.async false

variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- The relabelled matrix has precisely the relabelled entries. -/
@[simp] theorem specialOrthogonalCoordinateReindex_val (e : J ≃ K)
    (A : Matrix.specialOrthogonalGroup J ℝ) :
    (specialOrthogonalReindex e A).val = Matrix.reindex e e A.val := rfl

/-- The curve depends only on its two ordered plane coordinates, not on
the choice or labelling of the complementary coordinates. -/
theorem typeACompactPlaneRotation_eq_of_ordered_entries
    {B D : Type*} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    (p : (Fin 2 ⊕ B) ≃ J) (q : (Fin 2 ⊕ D) ≃ J)
    (h0 : p (.inl 0) = q (.inl 0)) (h1 : p (.inl 1) = q (.inl 1)) (t : ℝ) :
    typeACompactPlaneRotation p t = typeACompactPlaneRotation q t := by
  apply Subtype.ext
  rw [typeACompactPlaneRotation_matrix_add, typeACompactPlaneRotation_matrix_add, h0, h1]

/-- An arbitrary complementary index set can be replaced by the fixed finite
ordinal complement without changing the full rotation curve. -/
theorem exists_typeACompactPlaneRotation_fixed_complement
    {B : Type*} [Fintype B] [DecidableEq B] (p : (Fin 2 ⊕ B) ≃ J) :
    ∃ q : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J,
      ∀ t, typeACompactPlaneRotation p t = typeACompactPlaneRotation q t := by
  have hne : p (.inl 0) ≠ p (.inl 1) := fun he ↦
    (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (p.injective he))
  obtain ⟨q, hq0, hq1⟩ := exists_typeA_planeIndexEquiv (p (.inl 0)) (p (.inl 1)) hne
  exact ⟨q, typeACompactPlaneRotation_eq_of_ordered_entries p q hq0.symm hq1.symm⟩

/-- The original positive coordinate set and the finite ordinal coordinate
set have the same cardinality. -/
def typeBPositiveCoordinateEquiv (n : ℕ) : (Unit ⊕ Fin (n + 1)) ≃ Fin (n + 2) :=
  Fintype.equivOfCardEq (by simp; omega)

/-- The original positive compact cover in finite ordinal coordinates.
The total group and its distinguished central element are retained. -/
def typeBPositiveCoordinateCover {n : ℕ} {L : Type*} [Group L]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L) :
    AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 2)) ℝ) L :=
  doubleCoverOfBaseEquiv CL
    (specialOrthogonalReindex (typeBPositiveCoordinateEquiv n)).toMulEquiv

/-- Changing the positive orthonormal coordinates preserves the covering
property of the original projection. -/
theorem typeBPositiveCoordinateCover_isCoveringMap {n : ℕ} {L : Type*}
    [Group L] [TopologicalSpace L]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
    (hpL : IsCoveringMap
      (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ)) :
    IsCoveringMap ((typeBPositiveCoordinateCover CL).proj :
      L → Matrix.specialOrthogonalGroup (Fin (n + 2)) ℝ) :=
  hpL.homeomorph_comp
    (specialOrthogonalReindex (typeBPositiveCoordinateEquiv n)).toHomeomorph

end Langlands.RealCoveringGroups
