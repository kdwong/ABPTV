import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCayleyReferencePlane
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductFactorWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit

/-! # Exterior powers for an irreducible orthogonal compact product type -/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {P Q U V : Type*} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq V]
  [LinearOrder P] [LinearOrder Q]

local notation "K₁" => Matrix.specialOrthogonalGroup P ℝ
local notation "K₂" => Matrix.specialOrthogonalGroup Q ℝ
local notation "K" => (↥K₁ × ↥K₂)
local notation "S₁" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so P ℝ)
local notation "S₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Q ℝ)
local notation "I₁₂" => (ModelWithCorners.prod 𝓘(ℝ, ↥S₁) 𝓘(ℝ, ↥S₂))

local notation "firstProjection" => MonoidHom.fst ↥K₁ ↥K₂
local notation "secondProjection" => MonoidHom.snd ↥K₁ ↥K₂

private local instance orthogonalExteriorRealModule (A : Type*) [AddCommGroup A] [Module ℂ A] : Module ℝ A :=
  Module.restrictScalars ℝ ℂ A

private local instance orthogonalExteriorScalarTower (A : Type*) [AddCommGroup A] [Module ℂ A] : IsScalarTower ℝ ℂ A :=
  IsScalarTower.restrictScalars ℝ ℂ A

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The two reference long-root bounds at level two yield a product
of two exterior realizations or a single remaining orthogonal factor
with reference-plane bound two. A doubled positive reference bound
excludes the exceptional case with the positive factor remaining.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_orthogonalProductExteriorReduction_of_referenceRotationBounds
    (τ : FDRep ℂ K) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := I₁₂) inferInstance τ.ρ)
    (e : (Fin 2 ⊕ U) ≃ P) (f : (Fin 2 ⊕ V) ≃ Q)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (rootCompactGenerator (I := I₁₂) (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let short : Prop := ∃ a : (Fin 2 ⊕ U) ≃ P,
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (rootCompactGenerator (I := I₁₂) (orthogonalDoubledPlaneRotation (Q := Q) a)
          (orthogonalDoubledPlaneRotation_zero a))).HasEigenvalue z → ‖z‖ ≤ 2
    ∃ (δ : FDRep ℂ ↥K₁) (η : FDRep ℂ ↥K₂)
      (hδ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥S₁)) inferInstance δ.ρ)
      (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥S₂)) inferInstance η.ρ),
      Representation.IsIrreducible δ.ρ ∧ Representation.IsIrreducible η.ρ ∧
      Nonempty ((Representation.tprod (δ.ρ.comp firstProjection)
        (η.ρ.comp secondProjection)).Equiv τ.ρ) ∧
      let B₁ (m : ℝ) := ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance δ.ρ hδ
        (rootCompactGenerator (typeACompactPlaneRotation e)
          (typeACompactPlaneRotation_zero e))).HasEigenvalue z → ‖z‖ ≤ m
      let B₂ (m : ℝ) := ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance η.ρ hη
        (rootCompactGenerator (typeACompactPlaneRotation f)
          (typeACompactPlaneRotation_zero f))).HasEigenvalue z → ‖z‖ ≤ m
      (∃ (r s : ℕ), r ≤ Fintype.card P / 2 ∧ s ≤ Fintype.card Q / 2 ∧
        ∃ (i : Representation.IntertwiningMap δ.ρ (compactExteriorPowerRepresentation (ι := P) r))
          (j : Representation.IntertwiningMap η.ρ (compactExteriorPowerRepresentation (ι := Q) s)),
          Function.Injective i ∧ Function.Injective j) ∨
      (δ.ρ = 1 ∧ B₂ 2) ∨ (η.ρ = 1 ∧ B₁ 2 ∧ ¬ short) := by
  classical
  intro short
  obtain ⟨δ, η, hδ, hη, hδi, hηi, ⟨F⟩, h₂δ, h₂η, hcases⟩ :=
    exists_orthogonalProductFactors_of_referenceLongRotationBounds τ hτ e f
      (fun _ : Unit ↦ e) (fun _ : Unit ↦ f) hl
  let : Representation.IsIrreducible δ.ρ := hδi
  let : Representation.IsIrreducible η.ρ := hηi
  refine ⟨δ, η, hδ, hη, hδi, hηi, ⟨F⟩, ?_⟩
  have leftExterior (m : ℤ) (hm : m ≤ 1)
      (h : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance δ.ρ hδ
        (rootCompactGenerator (typeACompactPlaneRotation e)
          (typeACompactPlaneRotation_zero e))).HasEigenvalue z → ‖z‖ ≤ (m : ℝ)) :
      ∃ r ≤ Fintype.card P / 2,
        ∃ j : Representation.IntertwiningMap δ.ρ (compactExteriorPowerRepresentation (ι := P) r),
          Function.Injective j ∧ (m = 0 → δ.ρ = 1) := by
    obtain ⟨r, hr, j, hj, ht⟩ :=
      exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_reference_bound
        e inferInstance δ.ρ hδ m hm h
    exact ⟨r, hr, j, hj, fun h₀ ↦ (ht h₀).2⟩
  have rightExterior (m : ℤ) (hm : m ≤ 1)
      (h : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance η.ρ hη
        (rootCompactGenerator (typeACompactPlaneRotation f)
          (typeACompactPlaneRotation_zero f))).HasEigenvalue z → ‖z‖ ≤ (m : ℝ)) :
      ∃ s ≤ Fintype.card Q / 2,
        ∃ j : Representation.IntertwiningMap η.ρ (compactExteriorPowerRepresentation (ι := Q) s),
          Function.Injective j ∧ (m = 0 → η.ρ = 1) := by
    obtain ⟨s, hs, j, hj, ht⟩ :=
      exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_reference_bound
        f inferInstance η.ρ hη m hm h
    exact ⟨s, hs, j, hj, fun h₀ ↦ (ht h₀).2⟩
  rcases hcases with ⟨hδ₁, hη₁⟩ | hδ₀ | hη₀
  · obtain ⟨r, hr, i, hi, _⟩ := leftExterior 1 (by norm_num) (by simpa using hδ₁ ())
    obtain ⟨s, hs, j, hj, _⟩ := rightExterior 1 (by norm_num) (by simpa using hη₁ ())
    exact Or.inl ⟨r, s, hr, hs, i, j, hi, hj⟩
  · obtain ⟨_, _, _, _, ht⟩ := leftExterior 0 (by norm_num) (by simpa using hδ₀ ())
    exact Or.inr (Or.inl ⟨ht rfl, h₂η ()⟩)
  · obtain ⟨s, hs, j, hj, ht⟩ := rightExterior 0 (by norm_num) (by simpa using hη₀ ())
    by_cases h : short
    · obtain ⟨a, ha⟩ := h
      let : Nontrivial (Representation.asModule η.ρ) := IsSimpleModule.nontrivial ℂ[↥K₂] _
      let : Nontrivial η := (Representation.asModuleEquiv η.ρ).symm.toEquiv.nontrivial
      let π := Representation.tprod (δ.ρ.comp firstProjection) (η.ρ.comp secondProjection)
      have hπ : IsSmoothFiniteRepresentation (I := I₁₂) inferInstance π :=
        isSmoothFiniteRepresentation_of_injective_intertwining inferInstance inferInstance τ.ρ π
          hτ F.toLinearMap F.injective (F.toIntertwiningMap.isIntertwining _ _)
      let Z (_ : Unit) := rootCompactGenerator (I := I₁₂) (orthogonalDoubledPlaneRotation (Q := Q) a)
        (orthogonalDoubledPlaneRotation_zero a)
      have hτZ : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 :=
        ⟨by norm_num, fun _ ↦ ha⟩
      have hπZ := (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance π τ.ρ
        hπ hτ F Z 2).mpr hτZ
      have hδ₁ := externalTensor_orthogonalDoubledPlaneWeightBound δ.ρ η.ρ hδ hη hπ a e (hπZ.2 ())
      obtain ⟨r, hr, i, hi, _⟩ := leftExterior 1 (by norm_num) (by simpa using hδ₁)
      exact Or.inl ⟨r, s, hr, hs, i, j, hi, hj⟩
    · exact Or.inr (Or.inr ⟨ht rfl, h₂δ (), h⟩)

end Langlands.RealCoveringGroups
