import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactSingleFactorRows

/-!
# The right compact factors of the single-factor rows

The realization and multiplicity theorems of Lemma 12.10 retain the
given inducing action. Changing groups along the actual right Weyl
isomorphism gives the multiplicity on the coordinate permutation group.
-/

noncomputable section

open CliffordAlgebra LieAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {n : ℕ} {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [T2Space R] [ConnectedSpace R]

local notation "J" => Fin (n + 1)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
local notation "Uᵣ" => ((Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J)
local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "N" => typeBRightCompactNormalizer CR
local notation "D" => (typeBRightCompactNormalizerPermutation CR).ker
local notation "W" => typeBRightCompactWeylEquiv CR
local notation "Γ" => CR.preimage Dₛ
local notation "Z" => fun v : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
  (typeACoveredCompactPlaneRotation CR hpR v) (typeACoveredCompactPlaneRotation_zero CR hpR v)

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
/-- Transport the contravariant multiplicity in Lemma 12.10 from the
actual right Weyl quotient to its coordinate permutation group. -/
theorem typeBRightCompactTwoRow_contravariantMultiplicity
    (κ σ : FDRep ℂ R) [IsIrreducible (κ.ρ.comp (Γ).subtype)] (k : ℕ)
    (hTensor : HasTypeBRightCompactTwoRowRestriction CR κ.ρ k σ.ρ) :
    Nonempty (Representation.Equiv ((normalizerMultiplicityRepresentation D
      (σ.ρ.comp (N).subtype) (κ.ρ.comp (N).subtype)).comp (W).symm.toMonoidHom)
      (typeATwoRowFDRep n k).ρ) := by
  obtain ⟨e⟩ := (typeBRightCompactTwoRow_multiplicities CR κ.ρ k σ.ρ hTensor).2
  refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun g ↦ ?_)⟩
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using
    e.isIntertwining' ((W).symm g)

include hpR in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5300000 in
/-- For every permitted two-row degree, the given right inducing
extension occurs in an irreducible genuine right compact representation
of level at most three halves with the prescribed multiplicity. -/
theorem exists_typeBRightSingleFactorForTwoRow
    (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ (n + 1) / 2)
    (κ : FDRep ℂ R) [IsIrreducible κ.ρ] (hgκ : CR.IsGenuine κ.ρ) :
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hκ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance κ.ρ),
      HasRepresentationLevelAtMost _ κ.ρ hκ Z (1 / 2) →
      ∃ (σ : FDRep ℂ R) (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ.ρ),
        IsIrreducible σ.ρ ∧ CR.IsGenuine σ.ρ ∧
        HasRepresentationLevelAtMost _ σ.ρ hσ Z (3 / 2) ∧
        Nonempty (Representation.Equiv ((normalizerMultiplicityRepresentation D
          (σ.ρ.comp (N).subtype) (κ.ρ.comp (N).subtype)).comp (W).symm.toMonoidHom)
          (typeATwoRowFDRep n k).ρ) := by
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hκ hκhalf
  letI : IsIrreducible (κ.ρ.comp (Γ).subtype) :=
    isIrreducible_typeBCartan_of_half_level CR hpR inferInstance κ.ρ hκ hκhalf
  obtain ⟨ρ, ⟨hgρ, hiρ, hρ, hlevel⟩, hTensor⟩ :=
    exists_typeBRightCompactTwoRow_petite CR hpR ER hzER hxER hn κ.ρ hgκ ⟨hκ, hκhalf⟩ k hk
  let σ : FDRep ℂ R := FDRep.of ρ
  exact ⟨σ, hρ, hiρ, hgρ, hlevel,
    typeBRightCompactTwoRow_contravariantMultiplicity CR κ σ k hTensor⟩

end Langlands.RealCoveringGroups
