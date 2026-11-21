import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredProductReferenceBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPositiveCoordinateReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel

/-! The reference bounds in the original type B compact coordinates. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {n : ℕ} {L R V B D A : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

variable
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap
    (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ))
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The original projected reference root rotations imply all plane bounds
required by the compact-product classification, after the proved coordinate
comparison. Only the original root-family spectral bounds are assumed. -/
theorem typeBOriginalProduct_plane_bounds_of_reference_root_curves
    (hV : Module.Finite ℂ V) (τ : Representation ℂ (L × R) V)
    (γ : A → ℝ → L × R) (hγ0 : ∀ a, γ a 0 = 1)
    (eL eS : (Fin 2 ⊕ B) ≃ J₀) (eR : (Fin 2 ⊕ D) ≃ Jᵣ)
    (hprojLong : ∀ (d : ℝ), d = 1 ∨ d = -1 → ∃ a,
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalPairedPlaneRotation eL eR d t) ∨
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalPairedPlaneRotation eL eR d (-t)))
    (hprojShort : ∃ a,
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalDoubledPlaneRotation (Q := Jᵣ) eS t) ∨
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalDoubledPlaneRotation (Q := Jᵣ) eS (-t))) (c : ℝ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hτ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) hV τ)
      (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ (γ a)),
      (∀ a z, (imaginaryFiniteRepresentationDifferential hV τ hτ
        (rootCompactGenerator (γ a) (hγ0 a))).HasEigenvalue z → ‖z‖ ≤ c) →
      ∃ fS : Uₗ,
        (∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator (I := (Iₗ).prod Iᵣ)
            (fun t : ℝ ↦ (typeACoveredCompactPlaneRotation CL' hpL' fS (2 * t), (1 : R)))
            (by simp))).HasEigenvalue z → ‖z‖ ≤ c) ∧
        (∀ (fL : Uₗ) (fR : Uᵣ) (d : ℝ), d = 1 ∨ d = -1 →
          let ζ : ℝ → L × R := fun t ↦
            (typeACoveredCompactPlaneRotation CL' hpL' fL t,
              typeACoveredCompactPlaneRotation CR hpR fR (d * t))
          let hζ : ζ 0 = 1 := by simp [ζ]
          ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
            (rootCompactGenerator ζ hζ)).HasEigenvalue z → ‖z‖ ≤ c) := by
  classical
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hτ hγ hbound
  let e := typeBPositiveCoordinateEquiv n
  let F := specialOrthogonalReindex e
  obtain ⟨fL, hfL⟩ := exists_typeACompactPlaneRotation_fixed_complement (eL.trans e)
  obtain ⟨fS, hfS⟩ := exists_typeACompactPlaneRotation_fixed_complement (eS.trans e)
  obtain ⟨fR, hfR⟩ := exists_typeACompactPlaneRotation_fixed_complement eR
  have hlong : ∀ (d : ℝ), d = 1 ∨ d = -1 →
      ∃ (a : A) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL'.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation fL (s * t),
            typeACompactPlaneRotation fR (d * (s * t))) := by
    intro d hd
    obtain ⟨a, he⟩ := hprojLong d hd
    have hsign : ∃ (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation eL (s * t),
            typeACompactPlaneRotation eR (d * (s * t))) := by
      rcases he with he | he
      · exact ⟨1, Or.inl rfl, fun t ↦ by
          simpa only [one_mul, orthogonalPairedPlaneRotation] using he t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by
          simpa only [neg_one_mul, orthogonalPairedPlaneRotation] using he t⟩
    obtain ⟨s, hs, he⟩ := hsign
    refine ⟨a, s, hs, fun t ↦ ?_⟩
    have hh := congrArg (fun k : Matrix.specialOrthogonalGroup J₀ ℝ ×
      Matrix.specialOrthogonalGroup Jᵣ ℝ ↦ (F k.1, k.2)) (he t)
    change (F (CL.proj (γ a t).1), CR.proj (γ a t).2) = _
    simpa only [F, specialOrthogonalCoordinateReindex_plane, hfL, hfR] using hh
  have hshort : ∃ (a : A) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
      (CL'.proj (γ a t).1, CR.proj (γ a t).2) =
        (typeACompactPlaneRotation fS (2 * (s * t)), 1) := by
    obtain ⟨a, he⟩ := hprojShort
    have hsign : ∃ (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation eS (2 * (s * t)), 1) := by
      rcases he with he | he
      · exact ⟨1, Or.inl rfl, fun t ↦ by
          simpa only [one_mul, orthogonalDoubledPlaneRotation] using he t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by
          simpa only [neg_one_mul, orthogonalDoubledPlaneRotation] using he t⟩
    obtain ⟨s, hs, he⟩ := hsign
    refine ⟨a, s, hs, fun t ↦ ?_⟩
    have hh := congrArg (fun k : Matrix.specialOrthogonalGroup J₀ ℝ ×
      Matrix.specialOrthogonalGroup Jᵣ ℝ ↦ (F k.1, k.2)) (he t)
    change (F (CL.proj (γ a t).1), CR.proj (γ a t).2) = _
    simpa only [F, specialOrthogonalCoordinateReindex_plane, hfS] using hh
  exact ⟨fS, typeBCoveredProduct_plane_bounds_of_projected_reference_curves
    CL' hpL' CR hpR hV τ γ hγ0 fL fS fR hlong hshort c hτ hγ hbound⟩

end Langlands.RealCoveringGroups
