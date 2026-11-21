import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBGenuinePlanePeriod
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredPlaneGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRotationDifferential

/-! Irreducibility on the actual right finite monomial normalizer. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

local instance rightNormalizerIrreducibilityRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ} {R V : Type*}
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hz hx in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the actual finite right monomial normalizer preserves
irreducibility for every genuine smooth irreducible compact representation
whose coordinate-plane level is at most two. -/
theorem isIrreducible_typeBRightCompactNormalizer_of_petite
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ R V) [IsIrreducible ρ]
    (hg : C.IsGenuine ρ) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iᵣ) hV ρ),
      HasRepresentationLevelAtMost (I := Iᵣ) hV ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) 2 →
      IsIrreducible (ρ.comp (typeBRightCompactNormalizer C).subtype) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  apply isIrreducible_comp_of_genuine_petite_quarter_rotations hV ρ hρ
    (fun e : U ↦ typeACoveredCompactPlaneRotation C hp e)
    (fun e ↦ contMDiff_typeACoveredCompactPlaneRotation C hp e)
    (typeACoveredCompactPlaneRotation_zero C hp)
    (typeACoveredCompactPlaneRotation_add C hp)
    (typeACoveredCompactPlaneRotation_four_pi C hp)
    (fun e ↦ genuine_typeBCoveredCompactPlaneRotation_two_pi C hp E hz hx ρ hg e)
    hlevel.2 (closure_typeBCoveredCompactPlaneRotations_eq_top C hp)
    (typeBRightCompactNormalizer C).subtype
  intro e
  obtain ⟨q, hq, _⟩ := typeBRightCompactQuarter_rotation_data C hp e
  exact ⟨q, hq⟩

include hz hx in
/-- The right three-halves bound in the trivial-left branch therefore
gives an irreducible representation of the actual right normalizer. -/
theorem isIrreducible_typeBRightCompactNormalizer_of_three_halves
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ R V) [IsIrreducible ρ]
    (hg : C.IsGenuine ρ) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iᵣ) hV ρ),
      HasRepresentationLevelAtMost (I := Iᵣ) hV ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (3 / 2) →
      IsIrreducible (ρ.comp (typeBRightCompactNormalizer C).subtype) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  exact isIrreducible_typeBRightCompactNormalizer_of_petite C hp E hz hx hV ρ hg hρ
    (hlevel.mono (by norm_num))

end Langlands.RealCoveringGroups
