import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalReferenceBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBProductPetiteDichotomy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBProductCentralScalars

/-! The compact-factor dichotomy from the original reference roots and Cartan occurrence. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

local instance originalDichotomyRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T

local instance originalDichotomyScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T

local instance originalDichotomyTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

variable {n : ℕ} {L R V W Z H B D A : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [Group H]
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
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine Cartan occurrence and the petite bounds on the original root
family force the two compact-factor alternatives. The plane bounds and
the factor scalars are conclusions, not additional assumptions. -/
theorem typeBOriginalProduct_petite_factor_dichotomy
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
    (hpL : IsCoveringMap
      (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    [IsIrreducible ρ] [IsIrreducible σ]
    (δ : Representation ℂ H Z) (i : H →* L × R) (m : H)
    (hm : i m = (CL.z, 1)) (hδ : δ m = 1)
    (f : IntertwiningMap
      ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R))).comp i) δ) (hf : f ≠ 0)
    (hg : (Representation.tprod (ρ.comp (MonoidHom.fst L R))
      (σ.comp (MonoidHom.snd L R))) (CL.z, CR.z) = -1)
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
        orthogonalDoubledPlaneRotation (Q := Jᵣ) eS (-t))) :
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
      (∀ a z, (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator (γ a) (hγ0 a))).HasEigenvalue z → ‖z‖ ≤ 2) →
      ρ CL.z = 1 ∧ CR.IsGenuine σ ∧
      ∃ fS : Uₗ,
        HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
          (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
            (typeACoveredCompactPlaneRotation CL' hpL' fS)
            (typeACoveredCompactPlaneRotation_zero CL' hpL' fS)) 1 ∧
        ((ρ = 1 ∧ HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
          (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation CR hpR fR)
            (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (3 / 2)) ∨
         HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
          (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation CR hpR fR)
            (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (1 / 2)) := by
  intro CL' hpL' π
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hρ hσ hπ hγ hbound
  obtain ⟨hzL, hgR⟩ := typeBCoveredProduct_factor_scalars_of_cartan_occurrence
    CL CR ρ σ δ i m hm hδ f hf hg
  obtain ⟨fS, hshort, hlong⟩ := typeBOriginalProduct_plane_bounds_of_reference_root_curves
    CL hpL CR hpR inferInstance π γ hγ0 eL eS eR hprojLong hprojShort 2 hπ hγ hbound
  refine ⟨hzL, hgR, fS, ?_⟩
  exact typeBCoveredProduct_petite_factor_dichotomy CL' hpL' CR hpR ER hzER hxER
    ρ σ hzL hgR fS hρ hσ hπ hshort (hlong fS)

end Langlands.RealCoveringGroups
