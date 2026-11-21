import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothExternalTensorGroupDecomposition

/-! # The compact factors of an irreducible orthogonal product type -/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {P Q U V U' V' : Type*} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  [Fintype U'] [Fintype V'] [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq V]
  [DecidableEq U'] [DecidableEq V']

local notation "K₁" => Matrix.specialOrthogonalGroup P ℝ
local notation "K₂" => Matrix.specialOrthogonalGroup Q ℝ
local notation "S₁" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so P ℝ)
local notation "S₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Q ℝ)
local notation "I₁₂" => (ModelWithCorners.prod 𝓘(ℝ, ↥S₁) 𝓘(ℝ, ↥S₂))

local instance orthogonalProductFactorWeightsRealModule
    (A : Type*) [AddCommGroup A] [Module ℂ A] : Module ℝ A :=
  Module.restrictScalars ℝ ℂ A

local instance orthogonalProductFactorWeightsScalarTower
    (A : Type*) [AddCommGroup A] [Module ℂ A] : IsScalarTower ℝ ℂ A :=
  IsScalarTower.restrictScalars ℝ ℂ A

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- An irreducible compact product type satisfying the two reference
long-root bounds decomposes into smooth irreducible factors satisfying
the paired-plane weight alternatives.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem exists_orthogonalProductFactors_of_referenceLongRotationBounds
    {ι κ : Type*} [Nonempty ι] [Nonempty κ]
    (τ : FDRep ℂ (↥K₁ × ↥K₂)) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := I₁₂) inferInstance τ.ρ)
    (e : (Fin 2 ⊕ U) ≃ P) (f : (Fin 2 ⊕ V) ≃ Q)
    (p : ι → (Fin 2 ⊕ U') ≃ P) (q : κ → (Fin 2 ⊕ V') ≃ Q)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2) :
    ∃ (δ : FDRep ℂ ↥K₁) (η : FDRep ℂ ↥K₂)
      (hδ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥S₁)) inferInstance δ.ρ)
      (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥S₂)) inferInstance η.ρ),
      Representation.IsIrreducible δ.ρ ∧ Representation.IsIrreducible η.ρ ∧
      Nonempty ((Representation.tprod (δ.ρ.comp (MonoidHom.fst ↥K₁ ↥K₂))
        (η.ρ.comp (MonoidHom.snd ↥K₁ ↥K₂))).Equiv τ.ρ) ∧
      let D₁ (i : ι) := imaginaryFiniteRepresentationDifferential inferInstance δ.ρ hδ
        (rootCompactGenerator (typeACompactPlaneRotation (p i)) (typeACompactPlaneRotation_zero (p i)))
      let D₂ (j : κ) := imaginaryFiniteRepresentationDifferential inferInstance η.ρ hη
        (rootCompactGenerator (typeACompactPlaneRotation (q j)) (typeACompactPlaneRotation_zero (q j)))
      let B₁ (n : ℝ) := ∀ i z, (D₁ i).HasEigenvalue z → ‖z‖ ≤ n
      let B₂ (n : ℝ) := ∀ j z, (D₂ j).HasEigenvalue z → ‖z‖ ≤ n
      B₁ 2 ∧ B₂ 2 ∧ ((B₁ 1 ∧ B₂ 1) ∨ B₁ 0 ∨ B₂ 0) := by
  obtain ⟨δ, η, hδi, hηi, hδ, hη, ⟨F⟩⟩ := exists_smooth_irreducible_externalTensorProduct_factors τ hτ
  let : Representation.IsIrreducible δ.ρ := hδi
  let : Representation.IsIrreducible η.ρ := hηi
  let : Nontrivial (Representation.asModule δ.ρ) := IsSimpleModule.nontrivial ℂ[↥K₁] _
  let : Nontrivial (Representation.asModule η.ρ) := IsSimpleModule.nontrivial ℂ[↥K₂] _
  let : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  let : Nontrivial η := (Representation.asModuleEquiv η.ρ).symm.toEquiv.nontrivial
  let π := Representation.tprod (δ.ρ.comp (MonoidHom.fst ↥K₁ ↥K₂))
    (η.ρ.comp (MonoidHom.snd ↥K₁ ↥K₂))
  have hπ : IsSmoothFiniteRepresentation (I := I₁₂) inferInstance π :=
    isSmoothFiniteRepresentation_of_injective_intertwining inferInstance inferInstance τ.ρ π
      hτ F.toLinearMap F.injective (F.toIntertwiningMap.isIntertwining _ _)
  let Z (d : {d : ℝ // d = 1 ∨ d = -1}) := rootCompactGenerator (I := I₁₂)
    (orthogonalPairedPlaneRotation e f d.val) (orthogonalPairedPlaneRotation_zero e f d.val)
  have hτZ : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 :=
    ⟨by norm_num, fun d ↦ hl d.val d.property⟩
  have hπZ := (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance π τ.ρ hπ hτ
    F Z 2).mpr hτZ
  exact ⟨δ, η, hδ, hη, hδi, hηi, ⟨F⟩,
    externalTensor_orthogonalPairedPlaneWeightBounds δ.ρ η.ρ hδ hη hπ e f p q
      (fun d hd ↦ hπZ.2 ⟨d, hd⟩)⟩

end Langlands.RealCoveringGroups
