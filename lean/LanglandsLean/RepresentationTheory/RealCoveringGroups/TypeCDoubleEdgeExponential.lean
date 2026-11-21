import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential

/-! # Exclusion of sign for the type C compact root exponentials -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "KC" => symplecticOrthogonalSubgroup ι

private theorem symplecticPlaneRotation_period :
    symplecticPlaneRotation (2 * Real.pi) = 1 := by
  apply Subtype.ext
  change fromBlocks (sl2Rotation (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    (sl2Rotation (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℝ) = 1
  rw [sl2Rotation_two_pi]
  exact fromBlocks_one

/-- The standard coordinate phase has period $2\pi$.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem symplecticCoordinateRotation_period (i : ι) :
    symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = 1 := by
  apply Subtype.ext
  change (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) : R) = 1
  rw [symplecticCoordinateRotations_coe, ← fromBlocks_one, fromBlocks_inj]
  have hcos (j : ι) : Real.cos ((Pi.single i (2 * Real.pi) : ι → ℝ) j) = 1 := by
    by_cases h : j = i <;> simp [h, Real.cos_two_pi]
  have hsin (j : ι) : Real.sin ((Pi.single i (2 * Real.pi) : ι → ℝ) j) = 0 := by
    by_cases h : j = i <;> simp [h, Real.sin_two_pi]
  simp only [hcos, hsin, Matrix.diagonal_one, Matrix.diagonal_zero, neg_zero, and_self]

private theorem period_of_oriented_parameter {S : Type*} [Group S] (γ : ℝ → S)
    (h0 : γ 0 = 1) (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (h : γ (2 * Real.pi) = 1 ∨ γ (-(2 * Real.pi)) = 1) : γ (2 * Real.pi) = 1 := by
  rcases h with h | h
  · exact h
  · simpa only [neg_add_cancel, h0, h, one_mul] using (hm (-(2 * Real.pi)) (2 * Real.pi)).symm

private theorem shortDifferenceRotation_shape (i j : ι) (hij : i ≠ j) (α : ℝ → KC)
    (hα : let X := symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i)
      (∀ t, (α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (α t).val.val = NormedSpace.exp ((-t) • X))) :
    let e := symplecticPairEquiv i j hij
    (∀ t, (α t).val = symplecticBlockInclusion e (symplecticPlaneRotation t)) ∨
      (∀ t, (α (-t)).val = symplecticBlockInclusion e (symplecticPlaneRotation t)) := by
  let e := symplecticPairEquiv i j hij
  have he (t : ℝ) := symplecticPlaneRotation_eq_exp e t
  simp only [e, symplecticPairEquiv_zero, symplecticPairEquiv_one] at he
  rcases hα with h | h
  · exact Or.inl (fun t ↦ Subtype.ext ((h t).trans (he t).symm))
  · exact Or.inr (fun t ↦ Subtype.ext (by rw [h, neg_neg]; exact (he t).symm))

/-- A compact symplectic short difference exponential in either orientation
has period (2\pi) as a one-parameter subgroup.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem typeC_shortDifferenceRotation_two_pi (i j : ι) (hij : i ≠ j) (α : ℝ → KC)
    (h0 : α 0 = 1) (hm : ∀ s t, α (s + t) = α s * α t)
    (hα : let X := symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i)
      (∀ t, (α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (α t).val.val = NormedSpace.exp ((-t) • X))) :
    α (2 * Real.pi) = 1 := by
  apply period_of_oriented_parameter α h0 hm
  rcases shortDifferenceRotation_shape i j hij α hα with h | h
  · exact Or.inl (Subtype.ext (by
      change (α (2 * Real.pi)).val = 1
      rw [h, symplecticPlaneRotation_period, map_one]))
  · exact Or.inr (Subtype.ext (by
      change (α (-(2 * Real.pi))).val = 1
      rw [h, symplecticPlaneRotation_period, map_one]))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [T2Space ↥(symplecticOrthogonalSubgroup ι)]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact type C double-edge sign exclusion holds for smooth
one-parameter subgroups given by either orientation of the prescribed
matrix exponentials.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem eq_zero_of_typeC_compactDoubleEdge_exp_quarterRotations_neg
    (i j : ι) (hij : i ≠ j)
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (α β₀ : ℝ → KC)
    (hα : let X := symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i)
      (∀ t, (α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (α t).val.val = NormedSpace.exp ((-t) • X)))
    (hβ₀ : let Y := symplecticMatrixRootVector (.inl i) (.inr i) -
        symplecticMatrixRootVector (.inr i) (.inl i)
      (∀ t, (β₀ t).val.val = NormedSpace.exp (t • Y)) ∨
      (∀ t, (β₀ t).val.val = NormedSpace.exp ((-t) • Y)))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β₀)
    (hα₀ : α 0 = 1) (hβ₀₀ : β₀ 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t)
    (hb : ∀ s t, β₀ (s + t) = β₀ s * β₀ t)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β₀ hβ₀₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β₀ (Real.pi / 2)) v = -v) :
    v = 0 := by
  have hα' := shortDifferenceRotation_shape i j hij α hα
  have hβ' : (∀ t, (β₀ t).val = symplecticCoordinateRotations
        (Multiplicative.ofAdd (Pi.single i t))) ∨
      (∀ t, (β₀ (-t)).val = symplecticCoordinateRotations
        (Multiplicative.ofAdd (Pi.single i t))) := by
    have he (t : ℝ) := symplecticCoordinateRotation_single_eq_exp i (-t)
    rcases hβ₀ with h | h
    · exact Or.inr (fun t ↦ Subtype.ext ((h (-t)).trans (by simpa only [neg_neg] using (he t).symm)))
    · exact Or.inl (fun t ↦ Subtype.ext ((h t).trans (by simpa only [neg_neg] using (he t).symm)))
  have hαp := typeC_shortDifferenceRotation_two_pi i j hij α hα₀ ha hα
  have hβp : β₀ (2 * Real.pi) = 1 := by
    apply period_of_oriented_parameter β₀ hβ₀₀ hb
    rcases hβ' with h | h
    · exact Or.inl (Subtype.ext ((h _).trans (symplecticCoordinateRotation_period i)))
    · exact Or.inr (Subtype.ext ((h _).trans (symplecticCoordinateRotation_period i)))
  obtain ⟨D, hDi, hD⟩ := exists_typeC_compactMatrixLieDifferential hEntry
  exact eq_zero_of_typeC_compactDoubleEdge_oriented_quarterRotations_neg i j hij D hDi hD
    α β₀ hα' hβ' hsα hsβ hα₀ hβ₀₀ ha hb hαp hβp hV ρ hρ hlα hlβ v hvα hvβ

end Langlands.RealCoveringGroups
