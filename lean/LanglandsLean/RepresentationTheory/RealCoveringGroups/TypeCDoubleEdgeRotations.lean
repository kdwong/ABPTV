import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticStandardRootExponentials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeMatrix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPetiteDoubleEdge

/-! # Compact symplectic rotations at a double edge -/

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

section Application

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [T2Space ↥(symplecticOrthogonalSubgroup ι)]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space ↥KC] in
/-- The matrix Lie differential sends the compact tangent of an exponential
curve to its matrix generator.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem typeC_tangent_eq_of_curve_matrix_exp
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ R)
    (hD : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1),
      HasDerivAt (fun t ↦ (η t).val.val) (D (rootCompactGenerator η h₀)) 0)
    (η : ℝ → KC) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1)
    (X : R) (hX : ∀ t, (η t).val.val = NormedSpace.exp (t • X)) :
    D (rootCompactGenerator (I := I) η h₀) = X := by
  let : CompleteSpace R := FiniteDimensional.complete ℝ _
  apply (hD η hs h₀).unique
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [funext hX]
  have h' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X)) X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h
  exact h'

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- In type C, the coordinate short difference rotation and the first long
phase rotation have no common negative quarter eigenspace at level two.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg
    (i j : ι) (hij : i ≠ j)
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ R) (hDi : Function.Injective D)
    (hD : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1),
      HasDerivAt (fun t ↦ (η t).val.val) (D (rootCompactGenerator η h₀)) 0)
    (α β₀ : ℝ → KC)
    (hα : ∀ t, (α t).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
      (symplecticPlaneRotation t))
    (hβ₀ : ∀ t, (β₀ t).val = symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single i t)))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β₀)
    (hα₀ : α 0 = 1) (hβ₀₀ : β₀ 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t)
    (hb : ∀ s t, β₀ (s + t) = β₀ s * β₀ t)
    (hαp : α (2 * Real.pi) = 1) (hβp : β₀ (2 * Real.pi) = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β₀ hβ₀₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β₀ (Real.pi / 2)) v = -v) :
    v = 0 := by
  let e := symplecticPairEquiv i j hij
  let β₁ (t : ℝ) : KC := ⟨symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single j t)),
    symplecticCoordinateRotations_mem_orthogonal _⟩
  have hβ₁ (t : ℝ) : (β₁ t).val = symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single (e (.inl 1)) t)) := by simp [β₁, e]
  obtain ⟨hconj, u, hu⟩ := typeC_compactDoubleEdge_curve_conjugacies e α β₀ β₁ hα
    (by simpa only [e, symplecticPairEquiv_zero] using hβ₀) hβ₁
  have hsβ₁ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β₁ := by
    have h : β₁ = fun t ↦ α (Real.pi / 2) * β₀ t * (α (Real.pi / 2))⁻¹ := funext hconj
    rw [h]
    exact (contMDiff_const.mul hsβ).mul contMDiff_const
  have hβ₁₀ : β₁ 0 = 1 := by rw [hconj, hβ₀₀, mul_one, mul_inv_cancel]
  have hc (s t : ℝ) : β₁ (s + t) = β₁ s * β₁ t := by
    simp only [hconj, hb]
    group
  have hmatα (t : ℝ) : (α t).val.val = NormedSpace.exp (t •
      (symplecticMatrixRootVector (.inl i) (.inl j) - symplecticMatrixRootVector (.inl j) (.inl i))) := by
    rw [hα]
    simpa only [e, symplecticPairEquiv_zero, symplecticPairEquiv_one] using
      symplecticPlaneRotation_eq_exp e t
  have hphase (k : ι) (t : ℝ) :
      (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single k t)) : R) =
        NormedSpace.exp (t • -(symplecticMatrixRootVector (.inl k) (.inr k) -
          symplecticMatrixRootVector (.inr k) (.inl k))) := by
    simpa only [neg_neg, neg_smul, smul_neg] using symplecticCoordinateRotation_single_eq_exp k (-t)
  have hmatβ₀ (t : ℝ) : (β₀ t).val.val = NormedSpace.exp (t •
      -(symplecticMatrixRootVector (.inl i) (.inr i) - symplecticMatrixRootVector (.inr i) (.inl i))) := by
    rw [hβ₀]
    exact hphase i t
  have hmatβ₁ (t : ℝ) : (β₁ t).val.val = NormedSpace.exp (t •
      -(symplecticMatrixRootVector (.inl j) (.inr j) - symplecticMatrixRootVector (.inr j) (.inl j))) :=
    hphase j t
  have hX := typeC_tangent_eq_of_curve_matrix_exp D hD α hsα hα₀ _ hmatα
  have hY := typeC_tangent_eq_of_curve_matrix_exp D hD β₀ hsβ hβ₀₀ _ hmatβ₀
  have hZ := typeC_tangent_eq_of_curve_matrix_exp D hD β₁ hsβ₁ hβ₁₀ _ hmatβ₁
  have hbr := typeC_compactDoubleEdge_matrix_brackets i j hij
  dsimp only at hbr
  refine eq_zero_of_compactDoubleEdge_quarterRotations_neg hV ρ hρ α β₀ β₁ hsα hsβ hsβ₁
    hα₀ hβ₀₀ hβ₁₀ ha hb hc hαp hβp hlα hlβ hconj u hu ?_ v hvα hvβ
  dsimp only
  refine ⟨hDi ?_, hDi ?_, hDi ?_⟩
  · rw [D.map_lie, hY, hZ, map_zero]
    exact hbr.1
  · rw [D.map_lie, map_add, hY, hZ, hX, map_zero]
    exact hbr.2.1
  · simp only [D.map_lie, hY, hX, map_neg]
    exact hbr.2.2


omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [LieGroup I ∞ ↥KC] [T2Space ↥KC] in
private theorem reverseCurve_keeps_neg_and_level (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ KC V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → KC) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator γ h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hv : ρ (γ (Real.pi / 2)) v = -v) :
    (∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (fun t ↦ γ (-t)) (by simpa using h0))).HasEigenvalue z →
        ‖z‖ ≤ 2) ∧ ρ (γ (-(Real.pi / 2))) v = -v := by
  constructor
  · intro z hz
    rw [rootCompactGenerator_reverse γ hs h0, imaginaryFiniteRepresentationDifferential_neg] at hz
    simpa only [norm_neg] using hl (-z) (Module.End.hasEigenvalue_neg_iff.mp hz)
  · have hi : γ (-(Real.pi / 2)) = (γ (Real.pi / 2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hm, neg_add_cancel, h0]
    rw [hi]
    exact representation_inverse_neg_eigenvector ρ _ v hv

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact type C double-edge exclusion is invariant under independent
reversal of the short and long root parameters.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem eq_zero_of_typeC_compactDoubleEdge_oriented_quarterRotations_neg
    (i j : ι) (hij : i ≠ j)
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ R) (hDi : Function.Injective D)
    (hD : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1),
      HasDerivAt (fun t ↦ (η t).val.val) (D (rootCompactGenerator η h₀)) 0)
    (α β₀ : ℝ → KC)
    (hα : (∀ t, (α t).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
        (symplecticPlaneRotation t)) ∨
      (∀ t, (α (-t)).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
        (symplecticPlaneRotation t)))
    (hβ₀ : (∀ t, (β₀ t).val = symplecticCoordinateRotations
        (Multiplicative.ofAdd (Pi.single i t))) ∨
      (∀ t, (β₀ (-t)).val = symplecticCoordinateRotations
        (Multiplicative.ofAdd (Pi.single i t))))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β₀)
    (hα₀ : α 0 = 1) (hβ₀₀ : β₀ 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t)
    (hb : ∀ s t, β₀ (s + t) = β₀ s * β₀ t)
    (hαp : α (2 * Real.pi) = 1) (hβp : β₀ (2 * Real.pi) = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β₀ hβ₀₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β₀ (Real.pi / 2)) v = -v) :
    v = 0 := by
  have hperiod (γ : ℝ → KC) (h0 : γ 0 = 1)
      (hm : ∀ s t, γ (s + t) = γ s * γ t) (hp : γ (2 * Real.pi) = 1) :
      γ (-(2 * Real.pi)) = 1 := by
    have h := hm (-(2 * Real.pi)) (2 * Real.pi)
    simpa only [neg_add_cancel, h0, hp, mul_one] using h.symm
  have hαr := reverseCurve_keeps_neg_and_level hV ρ hρ α hsα hα₀ ha hlα v hvα
  have hβr := reverseCurve_keeps_neg_and_level hV ρ hρ β₀ hsβ hβ₀₀ hb hlβ v hvβ
  have hsαr : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ α (-t)) :=
    hsα.comp contDiff_neg.contMDiff
  have hsβr : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ β₀ (-t)) :=
    hsβ.comp contDiff_neg.contMDiff
  have hα₀r : α (-0) = 1 := by simpa using hα₀
  have hβ₀₀r : β₀ (-0) = 1 := by simpa using hβ₀₀
  have har (s t : ℝ) : α (-(s + t)) = α (-s) * α (-t) := by rw [neg_add, ha]
  have hbr (s t : ℝ) : β₀ (-(s + t)) = β₀ (-s) * β₀ (-t) := by rw [neg_add, hb]
  rcases hα with hα | hα <;> rcases hβ₀ with hβ₀ | hβ₀
  · exact eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg i j hij D hDi hD α β₀ hα hβ₀
      hsα hsβ hα₀ hβ₀₀ ha hb hαp hβp hV ρ hρ hlα hlβ v hvα hvβ
  · exact eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg i j hij D hDi hD
      α (fun t ↦ β₀ (-t)) hα hβ₀ hsα hsβr hα₀ hβ₀₀r ha hbr hαp (hperiod β₀ hβ₀₀ hb hβp)
      hV ρ hρ hlα hβr.1 v hvα hβr.2
  · exact eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg i j hij D hDi hD
      (fun t ↦ α (-t)) β₀ hα hβ₀ hsαr hsβ hα₀r hβ₀₀ har hb (hperiod α hα₀ ha hαp) hβp
      hV ρ hρ hαr.1 hlβ v hαr.2 hvβ
  · exact eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg i j hij D hDi hD
      (fun t ↦ α (-t)) (fun t ↦ β₀ (-t)) hα hβ₀ hsαr hsβr hα₀r hβ₀₀r har hbr
      (hperiod α hα₀ ha hαp) (hperiod β₀ hβ₀₀ hb hβp)
      hV ρ hρ hαr.1 hβr.1 v hαr.2 hβr.2

end Application

end Langlands.RealCoveringGroups
