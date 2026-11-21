import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalTableRowMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightSingleFactorRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorTrivialFactor

/-!
# The single-factor branch of Table 6 on the original cover

Removal of the trivial left factor reduces the nonzero inducing occurrence
to the actual right Cartan. The right two-row classification then gives the
first row of Table 6 with the prescribed inducing label.
-/

noncomputable section

open CliffordAlgebra LieAlgebra Matrix RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false
attribute [local instance] tensorAddCommGroup

variable {n : ℕ} {E L R : Type} [Group E] [Group L] [Group R]
  [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R]
  {F : Type*} [AddCommGroup F] [Module ℂ F]

set_option hygiene false in
local notation "J" => Fin (n + 1)
set_option hygiene false in
local notation "P" => Unit ⊕ J
set_option hygiene false in
local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local notation "Uᵣ" => ((Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J)
local notation "insertRight" => (Function.Embedding.inr : J ↪ P)
local notation "Nₘ" => orthogonalProductSplitNormalizer insertRight

variable [TopologicalSpace (CliffordAlgebra Qℝ)] [IsModuleTopology ℝ (CliffordAlgebra Qℝ)]
  (A K : Subgroup E) (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)

private local instance {G : Type*} [Group G] (ρ : FDRep ℂ G) : Module ℝ ρ :=
  Module.restrictScalars ℝ ℂ ρ
private local instance {G : Type*} [Group G] (ρ : FDRep ℂ G) : IsScalarTower ℝ ℂ ρ :=
  IsScalarTower.restrictScalars ℝ ℂ ρ

local notation "N" => K ⊓ Subgroup.normalizer (A : Set E)
local notation "W" => ↥N ⧸ A.subgroupOf N
local notation "p" => CL.proj.prodMap CR.proj
local notation "w₀" => (orthogonalProductSplitWeylAction insertRight).comp ((p).subgroupComap Nₘ)
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "Γ" => CR.preimage Dₛ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- Exhaustion in the trivial left-factor branch, with the inducing label
fixed by the inducing type in Table 6. -/
theorem exists_typeB_originalSingleFactorTableRow_of_trivial_left
    (hn : 1 ≤ n) (e : L × R ≃* K) (dN : ↥N ≃* (Nₘ).comap p) (u : W ≃* SignedPermutation J)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hker : (w₀).ker.comap dN.toMonoidHom = A.subgroupOf N)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) = w₀ (dN g))
    (hpR : IsCoveringMap (CR.proj : R → SO[J])) (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (label : TypeASpinLabel n)
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (hδ : κ.comp iM = δ)
    (κᵣ : FDRep ℂ R) [IsIrreducible κᵣ.ρ] (hgκ : CR.IsGenuine κᵣ.ρ)
    (hκ : Representation.Equiv (κ.comp e.toMonoidHom) (κᵣ.ρ.comp (MonoidHom.snd L R)))
    (μ : FDRep ℂ K) (leftRep : FDRep ℂ L) (rightRep : FDRep ℂ R)
    [IsIrreducible leftRep.ρ] [IsIrreducible rightRep.ρ] (htriv : leftRep.ρ = 1) (hg : CR.IsGenuine rightRep.ρ)
    (eμ : Representation.Equiv (μ.ρ.comp e.toMonoidHom)
      (Representation.tprod (leftRep.ρ.comp (MonoidHom.fst L R)) (rightRep.ρ.comp (MonoidHom.snd L R))))
    (hOcc : Nontrivial (CompactMultiplicity A K δ μ.ρ)) :
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    let Zᵣ := fun v : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
      (typeACoveredCompactPlaneRotation CR hpR v) (typeACoveredCompactPlaneRotation_zero CR hpR v)
    ∀ (hsκ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance κᵣ.ρ)
      (hsμ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance rightRep.ρ),
      HasRepresentationLevelAtMost _ κᵣ.ρ hsκ Zᵣ (1 / 2) →
      HasRepresentationLevelAtMost _ rightRep.ρ hsμ Zᵣ (3 / 2) →
      ∃ r : TypeBSpinTableSixRow n, r.inducingLabel = label ∧
        Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ.ρ) hδ)
          (r.weylRepresentation.ρ.comp u.toMonoidHom)) := by
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro Zᵣ hsκ hsμ hκhalf hμpetite
  obtain ⟨eProjection⟩ := exists_tensorEquiv_comp_of_trivial_left
    (MonoidHom.fst L R) (MonoidHom.snd L R) leftRep.ρ rightRep.ρ htriv
  let eμRight := compactRightTargetEquiv e μ.ρ rightRep.ρ rightRep.ρ
    (eμ.trans eProjection) (Representation.Equiv.refl _)
  let eκRight := compactRightTargetEquiv e κ κᵣ.ρ κᵣ.ρ hκ (Representation.Equiv.refl _)
  obtain ⟨f, hf⟩ := exists_typeB_rightCartanIntertwiner_of_originalMultiplicity
    A K CL CR e dN hdN hker δ κ μ.ρ hδ κᵣ.ρ rightRep.ρ eκRight eμRight hOcc
  let δᵣ := κᵣ.ρ.comp (Γ).subtype
  letI : IsIrreducible δᵣ :=
    isIrreducible_typeBCartan_of_half_level CR hpR inferInstance κᵣ.ρ hsκ hκhalf
  have hgδ : (preimageCover CR Dₛ).IsGenuine δᵣ := fun v ↦ hgκ v
  letI : IsKilling ℝ (LieAlgebra.SpecialLinear.sl J ℝ) := isKilling_typeASpecialLinear
  obtain ⟨κ', hres, _, _, ⟨hsκ', hκ'half⟩, k, hk, hTensor⟩ :=
    exists_typeBRightCompactTwoRow_of_cartan_quotient CR hpR ER hzER hxER
      (LieEquiv.refl : LieAlgebra.SpecialLinear.sl J ℝ ≃ₗ⁅ℝ⁆
        LieAlgebra.SpecialLinear.sl J ℝ) hn rightRep.ρ
      ⟨hg, inferInstance, hsμ, hμpetite⟩ δᵣ hgδ f hf
  have heq : κ' = κᵣ.ρ := eq_typeBCompact_of_half_level_cartan CR hpR inferInstance
    κ' κᵣ.ρ hsκ' hsκ hκ'half hκhalf hres
  rw [heq] at hTensor
  obtain ⟨eq⟩ := typeBRightCompactTwoRow_contravariantMultiplicity CR κᵣ rightRep k hTensor
  exact typeB_originalSingleFactorTableRow A K CL CR e dN u hdN hker hu label k hk
    δ κ μ.ρ hδ κᵣ.ρ rightRep.ρ eκRight eμRight eq

section PetiteFactors

variable [TopologicalSpace L] [IsTopologicalGroup L]

local notation "P₀" => Fin (n + 2)
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so P₀ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Uₗ" => ((Fin 2 ⊕ Fin (Fintype.card P₀ - 2)) ≃ P₀)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
/-- For the fixed inducing extension, the two alternatives of the
compact-factor dichotomy give the exhaustion assertion of Table 6. -/
theorem exists_typeB_originalTableRow_of_petiteFactors
    (hn : 1 ≤ n) (e : L × R ≃* K) (dN : ↥N ≃* (Nₘ).comap p) (u : W ≃* SignedPermutation J)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hker : (w₀).ker.comap dN.toMonoidHom = A.subgroupOf N)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) = w₀ (dN g))
    (hpL : IsCoveringMap (CL.proj : L → SO[P])) (hpR : IsCoveringMap (CR.proj : R → SO[J]))
    (ER : R ≃ₜ* spinGroup Qℝ) (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (hδ : κ.comp iM = δ)
    (κᵣ : FDRep ℂ R) [IsIrreducible κᵣ.ρ] (hgκ : CR.IsGenuine κᵣ.ρ)
    (hκ : Representation.Equiv (κ.comp e.toMonoidHom) (κᵣ.ρ.comp (MonoidHom.snd L R))) :
    let CL₀ := typeBPositiveCoordinateCover CL
    let hpL₀ := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI : ChartedSpace ↥Sₗ L := typeACoveredCompactChartedSpace CL₀ hpL₀
    letI : LieGroup Iₗ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
    letI : ChartedSpace ↥Sᵣ R := typeACoveredCompactChartedSpace CR hpR
    letI : LieGroup Iᵣ ∞ R := typeACoveredCompactLieGroup CR hpR
    let Zᵣ := fun v : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
      (typeACoveredCompactPlaneRotation CR hpR v) (typeACoveredCompactPlaneRotation_zero CR hpR v)
    ∀ (hsκ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance κᵣ.ρ),
      HasRepresentationLevelAtMost _ κᵣ.ρ hsκ Zᵣ (1 / 2) →
      ∃ label : TypeASpinLabel n,
        TypeBOriginalRightSpinLabel ER.toMulEquiv κᵣ.ρ label ∧
        ∀ (μ : FDRep ℂ K), Nontrivial (CompactMultiplicity A K δ μ.ρ) →
          (∃ (leftRep : FDRep ℂ L) (rightRep : FDRep ℂ R),
            IsIrreducible leftRep.ρ ∧ IsIrreducible rightRep.ρ ∧
            ∃ (h₁ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance leftRep.ρ)
              (h₂ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance rightRep.ρ),
            let π := Representation.tprod (leftRep.ρ.comp (MonoidHom.fst L R)) (rightRep.ρ.comp (MonoidHom.snd L R))
            Nonempty (Representation.Equiv π (μ.ρ.comp e.toMonoidHom)) ∧
            leftRep.ρ CL.z = 1 ∧ CR.IsGenuine rightRep.ρ ∧
            ∃ v : Uₗ, HasRepresentationLevelAtMost _ leftRep.ρ h₁
              (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
                (typeACoveredCompactPlaneRotation CL₀ hpL₀ v)
                (typeACoveredCompactPlaneRotation_zero CL₀ hpL₀ v)) 1 ∧
              ((leftRep.ρ = 1 ∧ HasRepresentationLevelAtMost _ rightRep.ρ h₂ Zᵣ (3 / 2)) ∨
                HasRepresentationLevelAtMost _ rightRep.ρ h₂ Zᵣ (1 / 2))) →
          ∃ r : TypeBSpinTableSixRow n, r.inducingLabel = label ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ.ρ) hδ)
              (r.weylRepresentation.ρ.comp u.toMonoidHom)) := by
  intro CL₀ hpL₀
  letI : ChartedSpace ↥Sₗ L := typeACoveredCompactChartedSpace CL₀ hpL₀
  letI : LieGroup Iₗ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
  letI : ChartedSpace ↥Sᵣ R := typeACoveredCompactChartedSpace CR hpR
  letI : LieGroup Iᵣ ∞ R := typeACoveredCompactLieGroup CR hpR
  intro Zᵣ hsκ hκhalf
  obtain ⟨label, hLabel, hExterior⟩ := exists_typeB_originalExteriorTableRow_for_inducing A K CL CR
    e dN u hdN hker hu hpL hpR ER hzER hxER δ κ hδ κᵣ hgκ hκ hsκ hκhalf
  refine ⟨label, hLabel, ?_⟩
  rintro μ hOcc ⟨leftRep, rightRep, hi₁, hi₂, hs₁, hs₂, ⟨eμ⟩, hz, hg, v, hLeft, hRight⟩
  letI := hi₁
  letI := hi₂
  by_cases htriv : leftRep.ρ = 1
  · have hpetite : HasRepresentationLevelAtMost _ rightRep.ρ hs₂ Zᵣ (3 / 2) :=
      hRight.elim And.right (fun h ↦ h.mono (by norm_num))
    exact exists_typeB_originalSingleFactorTableRow_of_trivial_left A K CL CR hn e dN u
      hdN hker hu hpR ER hzER hxER label δ κ hδ κᵣ hgκ hκ
      μ leftRep rightRep htriv hg eμ.symm hOcc hsκ hs₂ hκhalf hpetite
  · have hhalf := hRight.resolve_left (fun h ↦ htriv h.1)
    exact hExterior μ leftRep rightRep hs₁ hs₂ hi₁ hi₂ hz htriv hg eμ.symm ⟨v, hLeft⟩ hhalf

end PetiteFactors

end Langlands.RealCoveringGroups
