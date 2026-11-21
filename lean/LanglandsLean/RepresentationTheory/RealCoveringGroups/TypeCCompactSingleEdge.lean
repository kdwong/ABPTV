import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalCompactSingleEdgeMatrix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeExponential

/-! # Compact symplectic sign exclusion at a single edge -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "KC" => symplecticOrthogonalSubgroup ι

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private theorem singleEdge_brackets_of_signs (X Y X' Y' : R)
    (hX : X' = X ∨ X' = -X) (hY : Y' = Y ∨ Y' = -Y)
    (h : ⁅X, ⁅X, Y⁆⁆ = -Y ∧ ⁅Y, ⁅X, Y⁆⁆ = X) :
    ⁅X', ⁅X', Y'⁆⁆ = -Y' ∧ ⁅Y', ⁅X', Y'⁆⁆ = X' := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
    simp only [neg_lie, lie_neg, neg_neg, h.1, h.2, and_self]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The compact type C rotations for the short difference roots
`e_i-e_j` and `e_j-e_k`, in either orientation, have no common negative
quarter eigenvector at level at most two.

Blueprint: unitary_shimura.classical_compact_single_edge_matrix
-/
theorem eq_zero_of_typeC_compactSingleEdge_exp_quarterRotations_neg
    (i j k : ι) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (α β : ℝ → KC)
    (hα : let X := symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i)
      (∀ t, (α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (α t).val.val = NormedSpace.exp ((-t) • X)))
    (hβ : let Y := symplecticMatrixRootVector (.inl j) (.inl k) -
        symplecticMatrixRootVector (.inl k) (.inl j)
      (∀ t, (β t).val.val = NormedSpace.exp (t • Y)) ∨
      (∀ t, (β t).val.val = NormedSpace.exp ((-t) • Y)))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β)
    (hα₀ : α 0 = 1) (hβ₀ : β 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t) (hb : ∀ s t, β (s + t) = β s * β t)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β hβ₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β (Real.pi / 2)) v = -v) :
    v = 0 := by
  obtain ⟨D, hDi, hD⟩ := exists_typeC_compactMatrixLieDifferential hEntry
  have horient (γ : ℝ → KC) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1) (U : R)
      (h : (∀ t, (γ t).val.val = NormedSpace.exp (t • U)) ∨
        (∀ t, (γ t).val.val = NormedSpace.exp ((-t) • U))) :
      D (rootCompactGenerator γ h0) = U ∨ D (rootCompactGenerator γ h0) = -U := by
    rcases h with h | h
    · exact Or.inl (typeC_tangent_eq_of_curve_matrix_exp D hD γ hs h0 U h)
    · exact Or.inr (typeC_tangent_eq_of_curve_matrix_exp D hD γ hs h0 (-U) (fun t ↦ by
        simpa only [neg_smul, smul_neg] using h t))
  have h := singleEdge_brackets_of_signs _ _ _ _
    (horient α hsα hα₀ _ hα) (horient β hsβ hβ₀ _ hβ)
    (typeC_compactSingleEdge_matrix_brackets i j k hij hjk hik)
  have hαp := typeC_shortDifferenceRotation_two_pi i j hij α hα₀ ha hα
  have hβp := typeC_shortDifferenceRotation_two_pi j k hjk β hβ₀ hb hβ
  refine eq_zero_of_compactA2_quarterRotations_neg hV ρ hρ α β hsα hsβ hα₀ hβ₀
    ha hb hαp hβp hlα hlβ ⟨hDi ?_, hDi ?_⟩ v hvα hvβ
  · simpa only [D.map_lie, map_neg] using h.1
  · simpa only [D.map_lie] using h.2

end Langlands.RealCoveringGroups
