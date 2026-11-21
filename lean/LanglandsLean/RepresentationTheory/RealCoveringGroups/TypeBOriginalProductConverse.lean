import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalReferenceBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorPlaneConverse

/-! Petiteness of the compact product from the factor plane bounds. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

local instance originalProductConverseRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance originalProductConverseScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
local instance originalProductConverseTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

variable {n : ℕ} {L R V W A B D : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Every projected paired or doubled root curve has bound two if the
factor plane bounds satisfy twice the left bound at most two and the sum
of the bounds at most two. The original positive coordinates are retained
through the proved coordinate comparison. -/
theorem typeBOriginalProduct_petite_of_factor_plane_bounds
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
    (hpL : IsCoveringMap
      (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    (γ : A → ℝ → L × R) (hγ0 : ∀ a, γ a 0 = 1)
    (hcases : ∀ a,
      (∃ (eL : (Fin 2 ⊕ B) ≃ J₀) (eR : (Fin 2 ⊕ D) ≃ Jᵣ) (d : ℝ),
        (d = 1 ∨ d = -1) ∧
          ((∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
            orthogonalPairedPlaneRotation eL eR d t) ∨
           (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
            orthogonalPairedPlaneRotation eL eR d (-t)))) ∨
      (∃ eS : (Fin 2 ⊕ B) ≃ J₀,
        (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          orthogonalDoubledPlaneRotation (Q := Jᵣ) eS t) ∨
        (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          orthogonalDoubledPlaneRotation (Q := Jᵣ) eS (-t))))
    (cL cR : ℝ) (hshortBound : 2 * cL ≤ 2) (hlongBound : cL + cR ≤ 2) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    let π := Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ)
      (hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance π)
      (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ (γ a)),
      (∀ (e : Uₗ) z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
        (rootCompactGenerator (I := Iₗ) (typeACoveredCompactPlaneRotation CL' hpL' e)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' e))).HasEigenvalue z → ‖z‖ ≤ cL) →
      (∀ (e : Uᵣ) z, (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
        (rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation CR hpR e)
          (typeACoveredCompactPlaneRotation_zero CR hpR e))).HasEigenvalue z → ‖z‖ ≤ cR) →
      HasRepresentationLevelAtMost (I := (Iₗ).prod Iᵣ) inferInstance π hπ
        (fun a ↦ rootCompactGenerator (γ a) (hγ0 a)) 2 := by
  classical
  intro CL' hpL' π
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hρ hσ hπ hγ hL hR
  let e := typeBPositiveCoordinateEquiv n
  let F := specialOrthogonalReindex e
  have hscale (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ s * t) :=
    contMDiff_const.mul contMDiff_id
  have transfer (a : A) (η : ℝ → L × R)
      (hη : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ η) (hη0 : η 0 = 1)
      (s : ℝ) (hs : s = 1 ∨ s = -1)
      (he : ∀ t, (CL'.proj (γ a t).1, CR.proj (γ a t).2) =
        (CL'.proj (η (s * t)).1, CR.proj (η (s * t)).2))
      (hb : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator η hη0)).HasEigenvalue z → ‖z‖ ≤ 2) :
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator (γ a) (hγ0 a))).HasEigenvalue z → ‖z‖ ≤ 2 := by
    apply coveredProduct_rotation_bound_of_projected_time_sign CL' CR hpL' hpR
      inferInstance π hπ η (γ a) hη (hγ a) hη0 (hγ0 a) s hs ?_ 2 hb
    intro t
    have htime : s * (s * t) = t := by rcases hs with rfl | rfl <;> ring
    simpa only [htime] using (he (s * t)).symm
  refine ⟨by norm_num, fun a ↦ ?_⟩
  rcases hcases a with ⟨eL, eR, d, hd, he⟩ | ⟨eS, he⟩
  · obtain ⟨fL, hfL⟩ := exists_typeACompactPlaneRotation_fixed_complement (eL.trans e)
    obtain ⟨fR, hfR⟩ := exists_typeACompactPlaneRotation_fixed_complement eR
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
    let η : ℝ → L × R := fun t ↦
      (typeACoveredCompactPlaneRotation CL' hpL' fL t,
        typeACoveredCompactPlaneRotation CR hpR fR (d * t))
    have hη : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ η :=
      (contMDiff_typeACoveredCompactPlaneRotation CL' hpL' fL).prodMk
        ((contMDiff_typeACoveredCompactPlaneRotation CR hpR fR).comp (hscale d))
    have hη0 : η 0 = 1 := by simp [η]
    refine transfer a η hη hη0 s hs ?_ ?_
    · intro t
      have hh := congrArg (fun k : Matrix.specialOrthogonalGroup J₀ ℝ ×
        Matrix.specialOrthogonalGroup Jᵣ ℝ ↦ (F k.1, k.2)) (he t)
      change (F (CL.proj (γ a t).1), CR.proj (γ a t).2) = _
      simpa only [η, typeACoveredCompactPlaneRotation_proj, F,
        specialOrthogonalCoordinateReindex_plane, hfL, hfR] using hh
    · have hb := externalTensor_paired_rotation_bound_of_factor_bounds ρ σ hρ hσ hπ
        (typeACoveredCompactPlaneRotation CL' hpL' fL)
        (typeACoveredCompactPlaneRotation CR hpR fR)
        (contMDiff_typeACoveredCompactPlaneRotation CL' hpL' fL)
        (contMDiff_typeACoveredCompactPlaneRotation CR hpR fR)
        (typeACoveredCompactPlaneRotation_zero CL' hpL' fL)
        (typeACoveredCompactPlaneRotation_zero CR hpR fR)
        (typeACoveredCompactPlaneRotation_add CL' hpL' fL)
        (typeACoveredCompactPlaneRotation_add CR hpR fR)
        (4 * Real.pi) (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (typeACoveredCompactPlaneRotation_four_pi CL' hpL' fL)
        (typeACoveredCompactPlaneRotation_four_pi CR hpR fR)
        cL cR (hL fL) (hR fR) d hd
      exact fun z hz ↦ (hb z hz).trans hlongBound
  · obtain ⟨fS, hfS⟩ := exists_typeACompactPlaneRotation_fixed_complement (eS.trans e)
    have hsign : ∃ (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation eS (2 * (s * t)), 1) := by
      rcases he with he | he
      · exact ⟨1, Or.inl rfl, fun t ↦ by
          simpa only [one_mul, orthogonalDoubledPlaneRotation] using he t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by
          simpa only [neg_one_mul, orthogonalDoubledPlaneRotation] using he t⟩
    obtain ⟨s, hs, he⟩ := hsign
    let η : ℝ → L × R := fun t ↦
      (typeACoveredCompactPlaneRotation CL' hpL' fS (2 * t), (1 : R))
    have hη : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ η :=
      ((contMDiff_typeACoveredCompactPlaneRotation CL' hpL' fS).comp (hscale 2)).prodMk
        contMDiff_const
    have hη0 : η 0 = 1 := by simp [η]
    refine transfer a η hη hη0 s hs ?_ ?_
    · intro t
      have hh := congrArg (fun k : Matrix.specialOrthogonalGroup J₀ ℝ ×
        Matrix.specialOrthogonalGroup Jᵣ ℝ ↦ (F k.1, k.2)) (he t)
      change (F (CL.proj (γ a t).1), CR.proj (γ a t).2) = _
      simpa only [η, typeACoveredCompactPlaneRotation_proj, map_one, F,
        specialOrthogonalCoordinateReindex_plane, hfS] using hh
    · have hb := externalTensor_doubled_left_rotation_bound ρ σ hρ hπ
        (typeACoveredCompactPlaneRotation CL' hpL' fS)
        (contMDiff_typeACoveredCompactPlaneRotation CL' hpL' fS)
        (typeACoveredCompactPlaneRotation_zero CL' hpL' fS) cL (hL fS)
      exact fun z hz ↦ (hb z hz).trans hshortBound

end Langlands.RealCoveringGroups
