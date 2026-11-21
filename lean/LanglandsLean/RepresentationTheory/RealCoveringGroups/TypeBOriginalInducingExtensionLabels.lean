import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalInducingDescent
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

section OriginalNormalizedData

open LieAlgebra LieAlgebra.Orthogonal LieModule DoubleCoverDifference
open Langlands.ClassicalAndExceptionalGroups
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan

variable {n : ℕ} {EG HG EK HK EA HA G E L R : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "VL" => Unit ⊕ Fin (Fintype.card J - 2)
local notation "VR" => Fin (Fintype.card J - 2)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

local instance originalInducingTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalInducingRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance (priority := 2000) originalInducingMatrixTopology : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable (C : AlgebraicDoubleCover G E)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (B : Subgroup G)

local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  [IsKilling ℝ (GroupLieAlgebra IG G)] [IsKilling ℝ (typeB (Fin (n + 1)) ℝ)]

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

variable (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))

variable (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))

variable (hR : IsNormalizedRootFamily (IG := IG) («IK» := IK) («IA» := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ rot)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap (CL.proj : L → _))

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → _))

variable (e : L × R ≃ₜ* (C.preimage (cartanFixedSubgroup θ)))

local notation "Pc" => ↥(fiberProduct (G := ↥Ds)
  (doubleCoverPullback (H := ↥Ds) CL
    ((specialOrthogonalFixExtraLine («J» := J)).comp (Ds).subtype))
  (preimageCover CR Ds))

variable (hcases : TypeBOriginalProjectedRootCases CL CR e.toMulEquiv rot)

include hs hi hR in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The original normalized root data and the original matrix realization
construct the projected-curve hypothesis used in the extension theorem. -/
theorem typeBOriginalInducing_projected_root_cases
    (hn : 1 ≤ n) (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd₀ : ∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat))
    (hθd : ∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d₀ (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu₀ : ∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hblock : ∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (he : ∀ k : L × R, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2)) :
    ∀ α : a.root,
      (∃ (eL : (Fin 2 ⊕ VL) ≃ T) (eR : (Fin 2 ⊕ VR) ≃ J) (d : ℝ),
        (d = 1 ∨ d = -1) ∧
          ((∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
            orthogonalPairedPlaneRotation eL eR d t) ∨
           (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
            orthogonalPairedPlaneRotation eL eR d (-t)))) ∨
      (∃ eS : (Fin 2 ⊕ VL) ≃ T,
        (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
          orthogonalDoubledPlaneRotation (Q := J) eS t) ∨
        (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
          orthogonalDoubledPlaneRotation (Q := J) eS (-t))) := by
  classical
  let i : J := ⟨0, by omega⟩
  let j : J := ⟨1, by omega⟩
  have hij : i ≠ j := by intro H; have := congrArg Fin.val H; norm_num [i, j] at this
  obtain ⟨q₀, _, _⟩ := exists_typeA_planeIndexEquiv i j hij
  let idG := MonoidHom.id G
  have hid (X : 𝔤) : LieGroups.homLieDifferential (I := IG) («J» := IG) idG X = X :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := IG) (G := G)) X
  have hidS : Function.Surjective (LieGroups.homLieDifferential (I := IG) («J» := IG) idG) :=
    fun X ↦ ⟨X, hid X⟩
  have hD (X : 𝔤) : matrixGroupLieDifferential F hF X =
      (d₀ (LieGroups.homLieDifferential (I := IG) («J» := IG) idG X) : Mat) := by rw [hid, hd₀]
  have hp (α : a.root) (t : ℝ) :
      (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
        c ((preimageCover C K₀).proj (rot α t)) := by
    have H := he (e.symm (rot α t))
    rw [e.apply_symm_apply] at H
    exact H.symm
  intro α
  have H := ((hR.2.2.2.2.2 α).2.1).typeB_compactCurve_eq_standard a θ hs hi ha α
    (hR.2.2.2.2.2 α).1 d₀ hθd x hx u₀ hu₀ q₀ idG contMDiff_id
    Function.injective_id hidS F hF hD
    (fun t ↦ C.proj (rot α t : E)) (fun _ ↦ rfl)
    (fun t ↦ c ((preimageCover C K₀).proj (rot α t)))
    (fun t ↦ hblock ((preimageCover C K₀).proj (rot α t)))
  simpa only [hp] using H

include hR hpL hpR hcases in
set_option backward.isDefEq.respectTransparency false in
theorem typeBOriginalInducing_endpoint_alternative (hn : 1 ≤ n) :
    ∀ α : a.root, e.symm (rot α Real.pi) = (CL.z, 1) ∨
      e.symm (rot α Real.pi) * e.symm (rot α Real.pi) = (CL.z, CR.z) := by
  exact typeBOriginalProduct_endpoint_cases_of_projected_curves hn CL hpL CR hpR
    (fun α t ↦ e.symm (rot α t))
    (fun α ↦ e.symm.continuous.comp (hR.2.2.2.2.2 α).2.1.1.continuous)
    (fun α ↦ by rw [(hR.2.2.2.2.2 α).2.1.2.1, map_one]) hcases

include hR hpL hpR hcases in
set_option backward.isDefEq.respectTransparency false in
theorem typeBOriginalInducing_four_pi (hn : 1 ≤ n) : ∀ α : a.root, rot α (4 * Real.pi) = 1 := by
  intro α
  let γ (t : ℝ) := e.symm (rot α t)
  have hadd (s t : ℝ) : γ (s + t) = γ s * γ t := by
    dsimp only [γ]
    rw [(hR.2.2.2.2.2 α).2.1.2.2.1, map_mul]
  have h2 : γ (2 * Real.pi) = γ Real.pi * γ Real.pi := by
    rw [← hadd, ← two_mul]
  have h4 : γ (4 * Real.pi) = γ (2 * Real.pi) * γ (2 * Real.pi) := by
    rw [← hadd, show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring]
  apply e.symm.injective
  change γ (4 * Real.pi) = e.symm 1
  rw [map_one, h4, h2]
  rcases typeBOriginalInducing_endpoint_alternative C θ hs hi B a φ rot hR CL hpL CR hpR e hcases
      hn α with H | H
  · change γ Real.pi = (CL.z, 1) at H
    rw [H]
    simp [CL.z_mul_z]
  · change γ Real.pi * γ Real.pi = (CL.z, CR.z) at H
    rw [H]
    exact Prod.ext CL.z_mul_z CR.z_mul_z

variable (m : (C.preimage (compactCartanIntersection θ B)) ≃*
  ↥(fiberProduct
    (G := ↥(diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range)
    (doubleCoverPullback
      (H := ↥(diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range) CL
      ((specialOrthogonalFixExtraLine («J» := Fin (n + 1))).comp
      (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range.subtype))
    (preimageCover CR (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range)))

variable (hm : ∀ y : C.preimage (compactCartanIntersection θ B),
  ((m y).val.1.val.2, (m y).val.2.val) = e.symm (coveredCartanInclusion hR y))

variable (hmz : m (preimageCover C (compactCartanIntersection θ B)).z =
  typeBSpinCartanDiagonal CL CR)

variable (α₀ : a.root)

variable (hms : m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR)

include hR hpL hpR hcases hm hmz hms in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- All genuine original inducing types are precisely the pullbacks of
the actual genuine irreducible right Cartan types. -/
theorem typeBOriginalInducing_pseudospherical_iff_right
    (hn : 1 ≤ n) {F : Type*} [AddCommGroup F] [Module ℂ F]
    (δ : Representation ℂ M̃ F) [Representation.IsIrreducible δ]
    (hg : (preimageCover C M₀).IsGenuine δ) :
    IsPseudosphericalMType hR δ ↔
      ∃ σ : Representation ℂ (CR.preimage Ds) F,
        Representation.IsIrreducible σ ∧ (preimageCover CR Ds).IsGenuine σ ∧
        σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ := by
  have hend (α : a.root) : m (prescribedRootElements hR α) = typeBSpinCartanShort CL CR ∨
      m (prescribedRootElements hR α) * m (prescribedRootElements hR α) =
        typeBSpinCartanDiagonal CL CR := by
    have H := hm (prescribedRootElements hR α)
    change ((m (prescribedRootElements hR α)).val.1.val.2,
      (m (prescribedRootElements hR α)).val.2.val) = e.symm (rot α Real.pi) at H
    rcases typeBOriginalInducing_endpoint_alternative C θ hs hi B a φ rot hR CL hpL CR hpR e
        hcases hn α with hs | hl
    · left
      apply (typeBSpinProductCartanEquiv CL CR).symm.injective
      exact Subtype.ext (Subtype.ext (H.trans hs))
    · right
      apply (typeBSpinProductCartanEquiv CL CR).symm.injective
      exact Subtype.ext (Subtype.ext ((congrArg (fun p : L × R ↦ p * p) H).trans hl))
  have h := typeBOriginalCartan_pseudospherical_iff_right CL CR C M₀ m hmz
    (prescribedRootElements hR) ⟨α₀, hms⟩ hend δ hg
  exact ⟨fun H ↦ h.mp H.2, fun H ↦ ⟨inferInstance, h.mpr H⟩⟩

local instance originalInducingMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
local instance originalInducingCentralRadical : HasCentralRadical ℝ 𝔤 :=
  hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)

private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

local notation "qComplex" => QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
local notation "bComplex" => Pi.basisFun ℂ J

private theorem originalInducingNegativeComplex_ortho (i j : J) (hij : i ≠ j) :
    (qComplex).IsOrtho (bComplex i) (bComplex j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (ER : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hzER : (ER CR.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hR hpL hpR hcases hm hmz hms hzER hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- Every original genuine pseudospherical inducing type has its actual
right Cartan type, its labelled right spin extension, and its canonical
original compact extension. The last sign is fixed by the proved paired
highest weight. The original extension is unique on its original carrier.

-/
theorem exists_typeBOriginalInducingExtensionLabels
    (hn : 1 ≤ n) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hpR)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (σ : Representation ℂ (CR.preimage Ds) δ)
          (hiσ : IsIrreducible σ) (hgσ : (preimageCover CR Ds).IsGenuine σ)
          (μR : Representation ℂ R δ)
          (hsR : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μR),
          σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          μR.comp (CR.preimage Ds).subtype = σ ∧ CR.IsGenuine μR ∧ IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
          HasTypeBRightCompactRowHighestWeight CR hpR Ξ
            (label (Quotient.mk _ ⟨FDRep.of σ, hiσ, hgσ⟩)) 0 μR ∧
          (∀ ho : Odd (Fintype.card J), Nonempty (Representation.Equiv μR
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom ER.toMulEquiv)))) ∧
          (∀ he : Even (Fintype.card J), ∃ ε : ℂ, ε * ε = 1 ∧
            Nonempty (Representation.Equiv μR
              ((evenCliffordVolumeAction (qComplex) (bComplex) originalInducingNegativeComplex_ortho
                (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
                (typeBRightComplexCliffordHom ER.toMulEquiv)))) ∧
          let μ := μR.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)
          ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
            μ.comp (coveredCartanInclusion hR) = δ.ρ ∧
            (preimageCover C K₀).IsGenuine μ ∧ IsIrreducible μ ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance μ hsμ
              (compactRootVectors hR) (1 / 2) ∧
            ∀ (ν : Representation ℂ K̃ δ)
              (hsν : IsSmoothFiniteRepresentation (I := IK) inferInstance ν),
              ν.comp (coveredCartanInclusion hR) = δ.ρ →
              HasRepresentationLevelAtMost (I := IK) inferInstance ν hsν
                (compactRootVectors hR) (1 / 2) → ν = μ := by
  classical
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨Ξ, label, Hright⟩ := exists_typeBRightCompactSingleFactorRows CR hpR ER hzER hxER hn
  refine ⟨Ξ, label, ?_⟩
  intro δ hps hgδ
  letI : IsIrreducible δ.ρ := hps.1
  obtain ⟨σ, hiσ, hgσ, hσδ⟩ :=
    (typeBOriginalInducing_pseudospherical_iff_right C θ hs hi B a φ rot hR CL hpL CR hpR
      e hcases m hm hmz α₀ hms hn δ.ρ hgδ).mp hps
  letI : IsIrreducible σ := hiσ
  obtain ⟨μR, hresR, hgR, hiR, hhalfR, hweightR, _⟩ := Hright (FDRep.of σ) hiσ hgσ
  letI : IsIrreducible μR := hiR
  obtain ⟨hsR, hlevelR⟩ := hhalfR
  let q := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
  let qK := (MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom
  let μ := μR.comp qK
  have hq (y : M̃) : (q y : R) = (e.symm (coveredCartanInclusion hR y)).2 :=
    congrArg Prod.snd (hm y)
  have hresμ : μ.comp (coveredCartanInclusion hR) = δ.ρ := by
    apply DFunLike.ext
    intro y
    have H := DFunLike.congr_fun hresR (q y)
    change μR (q y : R) = σ (q y) at H
    rw [hq] at H
    exact H.trans (DFunLike.congr_fun hσδ y)
  obtain ⟨hsμ, hlevelμ, _, hiμ⟩ := typeBOriginalCompact_halfLevel_of_right_extension
    CL hpL CR hpR e (coveredCartanInclusion hR) δ.ρ rot
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.1)
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1) hcases μR hresμ hsR hlevelR
  have hgμ : (preimageCover C K₀).IsGenuine μ := by
    intro v
    have H := hm (preimageCover C M₀).z
    rw [hmz] at H
    change (CL.z, CR.z) = e.symm (preimageCover C K₀).z at H
    change μR (e.symm (preimageCover C K₀).z).2 v = -v
    rw [← H]
    exact hgR v
  have hgen : Subgroup.closure (Set.range fun p : a.root × ℝ ↦ rot p.1 p.2) = ⊤ := by
    rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hp hproj ha]
    apply SetLike.coe_injective
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have hperiod := typeBOriginalInducing_four_pi C θ hs hi B a φ rot hR CL hpL CR hpR e hcases hn
  refine ⟨σ, hiσ, hgσ, μR, hsR, hσδ, hresR, hgR, hiR, ⟨hsR, hlevelR⟩, hweightR,
    (fun ho ↦ typeBRightCompact_genuine_half_level_equiv_spin CR hpR ER hzER hxER
      ho μR hgR hsR hlevelR),
    (fun he ↦ typeBRightCompact_genuine_half_level_equiv_halfSpin CR hpR ER hzER hxER
      he μR hgR hsR hlevelR), hsμ, hresμ, hgμ, hiμ, hlevelμ, ?_⟩
  intro ν hsν hνres hνlevel
  exact eq_of_pseudospherical_compact_restriction_eq hR hp hproj ha
    inferInstance hperiod ν μ hsν hsμ hνlevel hlevelμ (hνres.trans hresμ.symm)

include hR hpL hpR hcases hm hmz hms in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual genuine irreducible right Cartan representation gives
an original genuine pseudospherical inducing representation. -/
theorem typeBOriginalInducing_pullback_is_pseudospherical
    (hn : 1 ≤ n) {F : Type*} [AddCommGroup F] [Module ℂ F]
    (σ : Representation ℂ (CR.preimage Ds) F) [IsIrreducible σ]
    (hgσ : (preimageCover CR Ds).IsGenuine σ) :
    let q := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
    IsPseudosphericalMType hR (σ.comp q) ∧
      (preimageCover C M₀).IsGenuine (σ.comp q) := by
  intro q
  have hqs : Function.Surjective q := (typeBSpinCartanRight_surjective CL CR).comp m.surjective
  letI : IsIrreducible (σ.comp q) :=
    (irreducible_comp_surjective_iff q hqs σ).mpr inferInstance
  have hqz : q (preimageCover C M₀).z = (preimageCover CR Ds).z := by
    change typeBSpinCartanRight CL CR (m (preimageCover C M₀).z) = _
    rw [hmz]
    rfl
  have hg : (preimageCover C M₀).IsGenuine (σ.comp q) := by
    intro v
    change σ (q (preimageCover C M₀).z) v = -v
    rw [hqz]
    exact hgσ v
  exact ⟨(typeBOriginalInducing_pseudospherical_iff_right C θ hs hi B a φ rot hR CL hpL CR hpR
    e hcases m hm hmz α₀ hms hn (σ.comp q) hg).mpr ⟨σ, inferInstance, hgσ, rfl⟩, hg⟩

include hR hpL hpR hcases hm hmz hms in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Every spin label occurs among the original genuine pseudospherical
inducing types. Pullback through the actual Cartan projection reflects
equivalence by `typeBOriginalInducing_equiv_comp_surjective_iff`. -/
theorem typeBOriginalInducing_every_spin_label
    (hn : 1 ≤ n)
    (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n) :
    ∀ b : TypeASpinLabel n, ∃ (σ : FDRep ℂ (CR.preimage Ds))
      (hiσ : IsIrreducible σ.ρ) (hgσ : (preimageCover CR Ds).IsGenuine σ.ρ),
      label (Quotient.mk _ ⟨σ, hiσ, hgσ⟩) = b ∧
      IsPseudosphericalMType hR
        (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) ∧
      (preimageCover C M₀).IsGenuine
        (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) := by
  intro b
  obtain ⟨x, hx⟩ := Quotient.exists_rep (label.symm b)
  letI : IsIrreducible x.obj.ρ := x.property.1
  have H := typeBOriginalInducing_pullback_is_pseudospherical
    C θ hs hi B a φ rot hR CL hpL CR hpR e hcases m hm hmz α₀ hms hn x.obj.ρ x.property.2
  exact ⟨x.obj, x.property.1, x.property.2,
    (congrArg label hx).trans (label.apply_symm_apply b), H.1, H.2⟩

section ExplicitTargets

variable {F U V : Type*} [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- A full right spin equivalence gives a full original compact
equivalence for the actual canonical pullback. -/
def typeBOriginalInducing_spinTargetEquiv
    (μR : Representation ℂ R F) (μ₀ : Representation ℂ K̃ F)
    (hμ₀ : μ₀ = μR.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom))
    (S : Representation ℂ R U) (Tspin : Representation.Equiv μR S) :
    Representation.Equiv μ₀
      (S.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)) :=
  Representation.Equiv.mk Tspin.toLinearEquiv (fun k ↦ by
    rw [hμ₀]
    exact Tspin.toIntertwiningMap.isIntertwining'
      (((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom) k))

set_option backward.isDefEq.respectTransparency false in
/-- The target comparison of Definition 10.5 is instantiated on the
original Cartan, compact group and normalizer quotient, using the full
original compact spin equivalence. -/
def typeBOriginalInducing_literalMultiplicityEquiv
    (δ : Representation ℂ M̃ F) (μR : Representation ℂ R F)
    (μ₀ : Representation ℂ K̃ F)
    (hμ₀ : μ₀ = μR.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom))
    (hres : μ₀.comp (coveredCartanInclusion hR) = δ)
    (μ : Representation ℂ K̃ V) (S : Representation ℂ R U)
    (Tspin : Representation.Equiv μR S) :
    let hδ : μ₀.comp (Subgroup.inclusion
      (inf_le_right : C.preimage A₀ ⊓ K̃ ≤ K̃)) = δ := hres
    Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ)
      (normalizerMultiplicityRepresentation D̃
        (compactNormalizerTypeRestriction (C.preimage A₀) K̃ μ)
        (compactNormalizerTypeRestriction (C.preimage A₀) K̃
          (S.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)))) := by
  intro hδ
  let T₀ := typeBOriginalInducing_spinTargetEquiv («C» := C) («θ» := θ) (e := e) μR μ₀ hμ₀ S Tspin
  exact compactMultiplicityRepresentation_targetEquivNormalizer (C.preimage A₀) K̃
    δ μ₀ μ _ hδ T₀

end ExplicitTargets

section LabelTransport

variable {F U : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
  [FiniteDimensional ℂ U]

/-- The actual explicit spin or half-spin target has the same paired
highest-weight label as the constructed right compact extension. -/
theorem typeBOriginalInducing_spinTarget_highestWeight
    (Ξ : TypeBRightCompactRowCoordinates CR hpR) (b : TypeASpinLabel n)
    (μR : Representation ℂ R F) (S : Representation ℂ R U)
    (Tspin : Representation.Equiv μR S)
    (H : HasTypeBRightCompactRowHighestWeight CR hpR Ξ b 0 μR) :
    HasTypeBRightCompactRowHighestWeight CR hpR Ξ b 0 S := by
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨hsR, hweight⟩ := H
  have hsS := isSmoothFiniteRepresentation_of_representationEquiv hsR Tspin
  exact ⟨hsS, HasPairedCompactHighestWeight.of_equiv Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d
    inferInstance μR hsR inferInstance S hsS
    (fun i ↦ (typeAGenuinePetiteDoubledWeight ((n + 1) / 2) 0
      (typeAPetiteLastNegative b 0) i : ℂ) / 2) Tspin hweight⟩

end LabelTransport

include hR hpL hpR hm hmz hms hzER hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The original matrix and normalized-root coordinates construct all the
projected curves required by the inducing classification. The Cartan and
compact maps are the actual maps constructed in the preceding original
Cartan-normalizer application; no projected-curve hypothesis is supplied.

-/
theorem exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
    (hn : 1 ≤ n) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd₀ : ∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat))
    (hθd : ∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d₀ (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu₀ : ∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hblock : ∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (he : ∀ k : L × R, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2)) :
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hpR)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (σ : Representation ℂ (CR.preimage Ds) δ)
          (hiσ : IsIrreducible σ) (hgσ : (preimageCover CR Ds).IsGenuine σ)
          (μR : Representation ℂ R δ)
          (hsR : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μR),
          σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          μR.comp (CR.preimage Ds).subtype = σ ∧ CR.IsGenuine μR ∧ IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
          HasTypeBRightCompactRowHighestWeight CR hpR Ξ
            (label (Quotient.mk _ ⟨FDRep.of σ, hiσ, hgσ⟩)) 0 μR ∧
          (∀ ho : Odd (Fintype.card J), Nonempty (Representation.Equiv μR
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom ER.toMulEquiv)))) ∧
          (∀ he : Even (Fintype.card J), ∃ ε : ℂ, ε * ε = 1 ∧
            Nonempty (Representation.Equiv μR
              ((evenCliffordVolumeAction (qComplex) (bComplex) originalInducingNegativeComplex_ortho
                (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
                (typeBRightComplexCliffordHom ER.toMulEquiv)))) ∧
          let μ := μR.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)
          ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
            μ.comp (coveredCartanInclusion hR) = δ.ρ ∧
            (preimageCover C K₀).IsGenuine μ ∧ IsIrreducible μ ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance μ hsμ
              (compactRootVectors hR) (1 / 2) ∧
            ∀ (ν : Representation ℂ K̃ δ)
              (hsν : IsSmoothFiniteRepresentation (I := IK) inferInstance ν),
              ν.comp (coveredCartanInclusion hR) = δ.ρ →
              HasRepresentationLevelAtMost (I := IK) inferInstance ν hsν
                (compactRootVectors hR) (1 / 2) → ν = μ := by
  have hcases' := typeBOriginalInducing_projected_root_cases
    («C» := C) («θ» := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (CR := CR) (e := e)
    hn ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  exact exists_typeBOriginalInducingExtensionLabels
    («C» := C) («θ» := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
    (hcases := hcases') (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
    (ER := ER) (hzER := hzER) (hxER := hxER) hn hp hproj ha

end OriginalNormalizedData

end Langlands.RealCoveringGroups
