import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalCompactSingleEdgeMatrix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPetiteRotation

/-! # Compact rank-two sign exclusion in type A -/

noncomputable section

open Matrix Module
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {ι β E H V : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup ι)] [T2Space ↥(specialLinearOrthogonalSubgroup ι)]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "K" => specialLinearOrthogonalSubgroup ι
local notation "J" => (Fin 2 ⊕ β)
local notation "R" => Matrix ι ι ℝ
local notation "X[" i "," j "]" => (Matrix.single i j (1 : ℝ) - Matrix.single j i 1 : R)

attribute [local instance] LieRing.ofAssociativeRing

local instance typeACompactRankTwoRegularity : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth matrix entries give a faithful differential of the compact
special linear subgroup, with the actual entry derivatives on curves.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeA_compactMatrixLieDifferential
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val p q)) :
    ∃ D : GroupLieAlgebra I K →ₗ⁅ℝ⁆ R, Function.Injective D ∧
      ∀ (γ : ℝ → K) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1) (p q : ι),
        HasDerivAt (fun t ↦ (γ t).val.val p q) (D (rootCompactGenerator γ h₀) p q) 0 := by
  let : CompleteSpace R := FiniteDimensional.complete ℝ _
  let q : K →* R :=
    { toFun := fun g ↦ g.val.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let L : (ι → ι → ℝ) →L[ℝ] R := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hq : ContMDiff I 𝓘(ℝ, R) ∞ q :=
    L.contMDiff.comp (contMDiff_pi_space.mpr fun p ↦ contMDiff_pi_space.mpr (hEntry p))
  have hqi : Function.Injective q := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  obtain ⟨D, hDi, hD⟩ := exists_faithfulMatrixLieDifferential q hq hqi
  refine ⟨D, hDi, fun γ hs h₀ p r ↦ ?_⟩
  let F : R →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ p r).toContinuousLinearMap
  exact F.hasFDerivAt.comp_hasDerivAt 0 (hD γ hs h₀)

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [T2Space ↥(specialLinearOrthogonalSubgroup ι)] in
set_option backward.isDefEq.respectTransparency false in
/-- The differential on a standard plane curve is the elementary skew matrix.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem typeA_compactMatrixLieDifferential_plane
    (D : GroupLieAlgebra I K →ₗ⁅ℝ⁆ R)
    (g : J ≃ ι) (γ : ℝ → K) (h₀ : γ 0 = 1)
    (hd : ∀ p q, HasDerivAt (fun t ↦ (γ t).val.val p q) (D (rootCompactGenerator γ h₀) p q) 0)
    (hγ : ∀ t, (γ t).val = specialOrthogonalToSpecialLinear ι (typeACompactPlaneRotation g t)) :
    D (rootCompactGenerator γ h₀) = X[g (.inl 0),g (.inl 1)] := by
  ext p q
  have he : (fun t ↦ (γ t).val.val p q) = fun t ↦ (typeACompactPlaneRotation g t).val p q := by
    funext t
    exact congrArg (fun a : Matrix.SpecialLinearGroup ι ℝ ↦ a.val p q) (hγ t)
  have h := hd p q
  rw [he] at h
  exact h.unique (typeACompactPlaneRotation_entry_hasDerivAt g p q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- For two standard compact plane rotations on successive pairs of a
coordinate triple, the quarter rotations have no common negative eigenvector
in a smooth representation of level at most two along both planes.

Blueprint: unitary_shimura.classical_compact_single_edge_matrix
-/
theorem eq_zero_of_typeA_compactSingleEdge_quarterRotations_neg
    (i j k : ι) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val p q))
    (e f : J ≃ ι) (he₀ : e (.inl 0) = i) (he₁ : e (.inl 1) = j)
    (hf₀ : f (.inl 0) = j) (hf₁ : f (.inl 1) = k)
    (α β' : ℝ → K)
    (hα : ∀ t, (α t).val = specialOrthogonalToSpecialLinear ι (typeACompactPlaneRotation e t))
    (hβ : ∀ t, (β' t).val = specialOrthogonalToSpecialLinear ι (typeACompactPlaneRotation f t))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β')
    (hα₀ : α 0 = 1) (hβ₀ : β' 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t) (hb : ∀ s t, β' (s + t) = β' s * β' t)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β' hβ₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β' (Real.pi / 2)) v = -v) :
    v = 0 := by
  obtain ⟨D, hDi, hD⟩ := exists_typeA_compactMatrixLieDifferential hEntry
  have hX := typeA_compactMatrixLieDifferential_plane D e α hα₀ (hD α hsα hα₀) hα
  have hY := typeA_compactMatrixLieDifferential_plane D f β' hβ₀ (hD β' hsβ hβ₀) hβ
  rw [he₀, he₁] at hX
  rw [hf₀, hf₁] at hY
  obtain ⟨h₁, h₂⟩ := compactSingleEdge_skewMatrix_brackets i j k hij hjk hik
  have hαp : α (2 * Real.pi) = 1 := Subtype.ext (by
    rw [hα, typeACompactPlaneRotation_two_pi, map_one]
    rfl)
  have hβp : β' (2 * Real.pi) = 1 := Subtype.ext (by
    rw [hβ, typeACompactPlaneRotation_two_pi, map_one]
    rfl)
  refine eq_zero_of_compactA2_quarterRotations_neg hV ρ hρ α β' hsα hsβ hα₀ hβ₀
    ha hb hαp hβp hlα hlβ ⟨hDi ?_, hDi ?_⟩ v hvα hvβ
  · simpa only [D.map_lie, map_neg, hX, hY] using h₁
  · simpa only [D.map_lie, hX, hY] using h₂

end Langlands.RealCoveringGroups
