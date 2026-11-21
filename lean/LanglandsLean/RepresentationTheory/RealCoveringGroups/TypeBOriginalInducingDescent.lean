import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalReferenceBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorPlaneConverse
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredCartanComparisons
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactSingleFactorRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinCoveredRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizedPseudosphericalSpin
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactMultiplicityTarget
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# Original inducing types, labelled compact extensions, and Definition 10.5

Unverified draft; see original-inducing-extension-labels-proof.md.
The original Cartan, endpoint and normalizer comparisons are retained.
-/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false

section PlaneBounds

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

local instance originalConverseRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance originalConverseScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
local instance originalConverseTensorGroup (V W : Type*)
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
/-- Every projected paired or doubled root curve has the nonnegative bound c
if twice the left plane bound and the sum of the two factor plane bounds
are at most c. The actual original positive coordinates are retained. -/
theorem typeBOriginalProduct_level_of_factor_plane_bounds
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
    (c cL cR : ℝ) (hc : 0 ≤ c) (hshortBound : 2 * cL ≤ c) (hlongBound : cL + cR ≤ c) :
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
        (fun a ↦ rootCompactGenerator (γ a) (hγ0 a)) c := by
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
        (rootCompactGenerator η hη0)).HasEigenvalue z → ‖z‖ ≤ c) :
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator (γ a) (hγ0 a))).HasEigenvalue z → ‖z‖ ≤ c := by
    apply coveredProduct_rotation_bound_of_projected_time_sign CL' CR hpL' hpR
      inferInstance π hπ η (γ a) hη (hγ a) hη0 (hγ0 a) s hs ?_ c hb
    intro t
    have htime : s * (s * t) = t := by rcases hs with rfl | rfl <;> ring
    simpa only [htime] using (he (s * t)).symm
  refine ⟨hc, fun a ↦ ?_⟩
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

end PlaneBounds

section EndpointCases

open DoubleCoverDifference

variable {n : ℕ} {L R A B D : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Every actual lifted paired or doubled root curve has either the fixed
short half-turn or a half-turn whose square is the diagonal covering element. -/
theorem typeBOriginalProduct_endpoint_cases_of_projected_curves
    (hn : 1 ≤ n)
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → _))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup Jᵣ ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → _))
    (γ : A → ℝ → L × R) (hγ : ∀ a, Continuous (γ a)) (hγ0 : ∀ a, γ a 0 = 1)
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
          orthogonalDoubledPlaneRotation (Q := Jᵣ) eS (-t)))) :
    ∀ a, γ a Real.pi = (CL.z, 1) ∨
      γ a Real.pi * γ a Real.pi = (CL.z, CR.z) := by
  classical
  let e := typeBPositiveCoordinateEquiv n
  let F := specialOrthogonalReindex e
  let CL' := typeBPositiveCoordinateCover CL
  let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
  intro a
  rcases hcases a with ⟨eL, eR, d, hd, he⟩ | ⟨eS, he⟩
  · obtain ⟨fL, hfL⟩ := exists_typeACompactPlaneRotation_fixed_complement (eL.trans e)
    obtain ⟨fR, hfR⟩ := exists_typeACompactPlaneRotation_fixed_complement eR
    have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation eL (s * t), typeACompactPlaneRotation eR (d * (s * t))) := by
      rcases he with he | he
      · exact ⟨1, Or.inl rfl, fun t ↦ by
          simpa only [one_mul, orthogonalPairedPlaneRotation] using he t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by
          simpa only [neg_one_mul, orthogonalPairedPlaneRotation] using he t⟩
    obtain ⟨s, hs, he⟩ := hsign
    have hproj (t : ℝ) : (CL'.proj (γ a t).1, CR.proj (γ a t).2) =
        (typeACompactPlaneRotation fL (s * t), typeACompactPlaneRotation fR ((d * s) * t)) := by
      change (F (CL.proj (γ a t).1), CR.proj (γ a t).2) = _
      have H := congrArg (fun k : Matrix.specialOrthogonalGroup J₀ ℝ ×
        Matrix.specialOrthogonalGroup Jᵣ ℝ ↦ (F k.1, k.2)) (he t)
      simpa only [CL', typeBPositiveCoordinateCover, doubleCoverOfBaseEquiv_proj, F,
        specialOrthogonalCoordinateReindex_plane, hfL, hfR, mul_assoc] using H
    have hcurve := eq_typeBSpinPairedRotation_of_projection CL' CR hpL' hpR
      (γ a) (hγ a) (hγ0 a) fL fR s (d * s) hproj
    have hds : d * s = 1 ∨ d * s = -1 := by
      rcases hd with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
    exact Or.inr (by
      rw [hcurve]
      exact typeBSpinPairedRotation_long_halfTurn_sq CL' CR hpL' hpR fL fR s (d * s) hs hds)
  · obtain ⟨fS, hfS⟩ := exists_typeACompactPlaneRotation_fixed_complement (eS.trans e)
    let i : Jᵣ := ⟨0, by omega⟩
    let j : Jᵣ := ⟨1, by omega⟩
    have hij : i ≠ j := by intro H; have := congrArg Fin.val H; norm_num [i, j] at this
    obtain ⟨fR, _, _⟩ := exists_typeA_planeIndexEquiv i j hij
    have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation eS (2 * (s * t)), 1) := by
      rcases he with he | he
      · exact ⟨1, Or.inl rfl, fun t ↦ by
          simpa only [one_mul, orthogonalDoubledPlaneRotation] using he t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by
          simpa only [neg_one_mul, orthogonalDoubledPlaneRotation] using he t⟩
    obtain ⟨s, hs, he⟩ := hsign
    have hproj (t : ℝ) : (CL'.proj (γ a t).1, CR.proj (γ a t).2) =
        (typeACompactPlaneRotation fS ((2 * s) * t), typeACompactPlaneRotation fR (0 * t)) := by
      change (F (CL.proj (γ a t).1), CR.proj (γ a t).2) = _
      have H := congrArg (fun k : Matrix.specialOrthogonalGroup J₀ ℝ ×
        Matrix.specialOrthogonalGroup Jᵣ ℝ ↦ (F k.1, k.2)) (he t)
      simpa only [CL', typeBPositiveCoordinateCover, doubleCoverOfBaseEquiv_proj, F, specialOrthogonalCoordinateReindex_plane,
        hfS, zero_mul, typeACompactPlaneRotation_zero, mul_assoc] using H
    have hcurve := eq_typeBSpinPairedRotation_of_projection CL' CR hpL' hpR
      (γ a) (hγ a) (hγ0 a) fS fR (2 * s) 0 hproj
    have h2s : 2 * s = 2 ∨ 2 * s = -2 := by rcases hs with rfl | rfl <;> norm_num
    exact Or.inl (by
      rw [hcurve]
      exact typeBSpinPairedRotation_short_halfTurn CL' CR hpL' hpR fS fR (2 * s) h2s)

end EndpointCases

section InducingDescent

open DoubleCoverDifference

variable {J G E L R I V W : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group G] [Group E] [Group L] [Group R]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "T" => Unit ⊕ J
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)

local notation "Pc" => ↥(fiberProduct (G := ↥Ds)
  (doubleCoverPullback (H := ↥Ds) CL
    ((specialOrthogonalFixExtraLine («J» := J)).comp (Ds).subtype))
  (preimageCover CR Ds))

set_option backward.isDefEq.respectTransparency false in
/-- On the literal original Cartan, the endpoint exclusions are exactly
descent to an irreducible genuine right Cartan representation. -/
theorem typeBOriginalCartan_pseudospherical_iff_right
    (C : AlgebraicDoubleCover G E) (M : Subgroup G) (m : C.preimage M ≃* Pc)
    (hz : m (preimageCover C M).z = typeBSpinCartanDiagonal CL CR)
    (x : I → C.preimage M)
    (hshort : ∃ i, m (x i) = typeBSpinCartanShort CL CR)
    (hend : ∀ i, m (x i) = typeBSpinCartanShort CL CR ∨
      m (x i) * m (x i) = typeBSpinCartanDiagonal CL CR)
    (δ : Representation ℂ (C.preimage M) V) [Representation.IsIrreducible δ]
    (hg : (preimageCover C M).IsGenuine δ) :
    (∀ i, ¬ Module.End.HasEigenvalue (δ (x i)) (-1 : ℂ)) ↔
      ∃ σ : Representation ℂ (CR.preimage Ds) V,
        Representation.IsIrreducible σ ∧ (preimageCover CR Ds).IsGenuine σ ∧
        σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ := by
  let δP := δ.comp m.symm.toMonoidHom
  letI : IsIrreducible δP :=
    (irreducible_comp_surjective_iff m.symm.toMonoidHom m.symm.surjective δ).mpr inferInstance
  have hgP : δP (typeBSpinCartanDiagonal CL CR) = -1 := by
    rw [← hz]
    change δ (m.symm (m (preimageCover C M).z)) = -1
    rw [m.symm_apply_apply]
    exact LinearMap.ext hg
  have h := typeBSpinCartan_pseudospherical_iff CL CR (fun i ↦ m (x i)) hshort hend
    δP inferInstance hgP
  constructor
  · intro hp
    have hpP : ∀ i, ¬ Module.End.HasEigenvalue (δP (m (x i))) (-1 : ℂ) := by
      intro i
      simpa only [δP, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, m.symm_apply_apply] using hp i
    obtain ⟨σ, hiσ, hgσ, hσ⟩ := h.mp hpP
    refine ⟨σ, hiσ, hgσ, ?_⟩
    apply DFunLike.ext
    intro y
    have H := DFunLike.congr_fun hσ (m y)
    simpa only [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      δP, m.symm_apply_apply] using H
  · rintro ⟨σ, hiσ, hgσ, hσ⟩ i
    have hpull : σ.comp (typeBSpinCartanRight CL CR) = δP := by
      apply DFunLike.ext
      intro y
      have H := DFunLike.congr_fun hσ (m.symm y)
      simpa only [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        δP, m.apply_symm_apply] using H
    have hpP := h.mpr ⟨σ, hiσ, hgσ, hpull⟩ i
    simpa only [δP, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, m.symm_apply_apply] using hpP

/-- Pullback through a surjection preserves and reflects equivalence of
representations, on the original vector spaces. -/
theorem typeBOriginalInducing_equiv_comp_surjective_iff
    {H K : Type*} [Group H] [Group K] (q : H →* K) (hq : Function.Surjective q)
    (σ : Representation ℂ K V) (τ : Representation ℂ K W) :
    Nonempty (Representation.Equiv (σ.comp q) (τ.comp q)) ↔
      Nonempty (Representation.Equiv σ τ) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨Representation.Equiv.mk e.toLinearEquiv (fun k ↦ by
      obtain ⟨h, rfl⟩ := hq k
      exact e.toIntertwiningMap.isIntertwining' h)⟩
  · rintro ⟨e⟩
    exact ⟨Representation.Equiv.mk e.toLinearEquiv
      (fun h ↦ e.toIntertwiningMap.isIntertwining' (q h))⟩

/-- The descended action on the fixed original vector space is unique. -/
theorem typeBOriginalInducing_comp_surjective_injective
    {H K : Type*} [Group H] [Group K] (q : H →* K) (hq : Function.Surjective q) :
    Function.Injective (fun σ : Representation ℂ K V ↦ σ.comp q) := by
  intro σ τ h
  apply DFunLike.ext
  intro k
  obtain ⟨x, rfl⟩ := hq k
  exact DFunLike.congr_fun h x

end InducingDescent

section CompactExtension

attribute [local instance] LieRing.ofAssociativeRing

local instance originalExtensionRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance originalExtensionScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T

open LieAlgebra
open scoped SpecialOrthogonalCayley

variable {n : ℕ} {L R K H I B D F EK HK : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [Group H] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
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
set_option maxHeartbeats 3200000 in
/-- An actual right half-level extension pulls back to an actual
half-level extension for every original paired or doubled root curve.
The representation remains on the original inducing vector space. -/
theorem typeBOriginalCompact_halfLevel_of_right_extension
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → _))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup Jᵣ ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → _))
    (e : L × R ≃ₜ* K) (iH : H →* K) (δ : Representation ℂ H F) [Representation.IsIrreducible δ]
    (rot : I → ℝ → K) (hrot : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (rot i))
    (hrot0 : ∀ i, rot i 0 = 1)
    (hcases : ∀ i,
      (∃ (eL : (Fin 2 ⊕ B) ≃ J₀) (eR : (Fin 2 ⊕ D) ≃ Jᵣ) (d : ℝ),
        (d = 1 ∨ d = -1) ∧
          ((∀ t, (CL.proj (e.symm (rot i t)).1, CR.proj (e.symm (rot i t)).2) =
            orthogonalPairedPlaneRotation eL eR d t) ∨
           (∀ t, (CL.proj (e.symm (rot i t)).1, CR.proj (e.symm (rot i t)).2) =
            orthogonalPairedPlaneRotation eL eR d (-t)))) ∨
      (∃ eS : (Fin 2 ⊕ B) ≃ J₀,
        (∀ t, (CL.proj (e.symm (rot i t)).1, CR.proj (e.symm (rot i t)).2) =
          orthogonalDoubledPlaneRotation (Q := Jᵣ) eS t) ∨
        (∀ t, (CL.proj (e.symm (rot i t)).1, CR.proj (e.symm (rot i t)).2) =
          orthogonalDoubledPlaneRotation (Q := Jᵣ) eS (-t))))
    (σ : Representation ℂ R F)
    (hres : (σ.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)).comp iH = δ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ),
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun f : Uᵣ ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation CR hpR f)
          (typeACoveredCompactPlaneRotation_zero CR hpR f)) (1 / 2) →
      let μ := σ.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)
      ∃ hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
        HasRepresentationLevelAtMost (I := IK) inferInstance μ hμ
          (fun i ↦ rootCompactGenerator (I := IK) (rot i) (hrot0 i)) (1 / 2) ∧
        μ.comp iH = δ ∧ IsIrreducible μ := by
  classical
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hσ hσlevel μ
  have hei : ContMDiff IK ((Iₗ).prod Iᵣ) ∞ e.symm.toMulEquiv.toMonoidHom :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ e.symm.continuous
  let η (i : I) (t : ℝ) := e.symm (rot i t)
  have hη (i : I) : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ (η i) := hei.comp (hrot i)
  have hη0 (i : I) : η i 0 = 1 := by simp only [η, hrot0, map_one]
  let ρ := Representation.trivial ℂ L ℂ
  let π := Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
  let T := ℂ ⊗[ℂ] F
  letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
  have hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ :=
    trivialComplexRepresentation_smooth
  let lid : Representation.Equiv π (σ.comp (MonoidHom.snd L R)) :=
    Representation.TensorProduct.lid ℂ (σ.comp (MonoidHom.snd L R))
  have hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance π :=
    isSmoothFiniteRepresentation_of_representationEquiv (hσ.comp _ contMDiff_snd) lid.symm
  have hρzero := trivialComplexRepresentation_level_zero (I := Iₗ) (G := L)
    (fun f : Uₗ ↦ rootCompactGenerator (I := Iₗ) (typeACoveredCompactPlaneRotation CL' hpL' f)
      (typeACoveredCompactPlaneRotation_zero CL' hpL' f))
  have hπlevel := typeBOriginalProduct_level_of_factor_plane_bounds CL hpL CR hpR ρ σ
    η hη0 hcases (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    hρ hσ hπ hη hρzero.2 hσlevel.2
  have hπK := hπ.comp e.symm.toMulEquiv.toMonoidHom hei
  have hπKlevel := hasRepresentationLevelAtMost_comp_of_restricted_rotations
    inferInstance π hπ e.symm.toMulEquiv.toMonoidHom hei (fun i : I ↦ i) η rot
    hη hrot hη0 hrot0 (fun _ _ ↦ rfl) (1 / 2) hπlevel
  let lidK : Representation.Equiv (π.comp e.symm.toMulEquiv.toMonoidHom) μ :=
    Representation.Equiv.mk lid.toLinearEquiv
      (fun k ↦ lid.toIntertwiningMap.isIntertwining' (e.symm k))
  have hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ :=
    isSmoothFiniteRepresentation_of_representationEquiv hπK lidK
  have hμlevel := (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hπK hμ lidK
    (fun i ↦ rootCompactGenerator (I := IK) (rot i) (hrot0 i)) (1 / 2)).mp hπKlevel
  letI : IsIrreducible (μ.comp iH) := hres.symm ▸ inferInstance
  exact ⟨hμ, hμlevel, hres, isIrreducible_of_restriction μ iH⟩

end CompactExtension

/-- Every projected root curve is a paired compact-plane rotation or a
positive doubled compact-plane rotation, with either orientation. -/
abbrev TypeBOriginalProjectedRootCases
    {n : ℕ} {L R K A : Type*} [Group L] [Group R] [Group K]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (e : L × R ≃* K) (rot : A → ℝ → K) : Prop :=
  ∀ α : A,
    (∃ (eL : (Fin 2 ⊕ (Unit ⊕ Fin (Fintype.card (Fin (n + 1)) - 2))) ≃ (Unit ⊕ Fin (n + 1))) (eR : (Fin 2 ⊕ (Fin (Fintype.card (Fin (n + 1)) - 2))) ≃ (Fin (n + 1))) (d : ℝ),
      (d = 1 ∨ d = -1) ∧
        ((∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
          orthogonalPairedPlaneRotation eL eR d t) ∨
         (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
          orthogonalPairedPlaneRotation eL eR d (-t)))) ∨
    (∃ eS : (Fin 2 ⊕ (Unit ⊕ Fin (Fintype.card (Fin (n + 1)) - 2))) ≃ (Unit ⊕ Fin (n + 1)),
      (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
        orthogonalDoubledPlaneRotation (Q := (Fin (n + 1))) eS t) ∨
      (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
        orthogonalDoubledPlaneRotation (Q := (Fin (n + 1))) eS (-t)))

end Langlands.RealCoveringGroups
