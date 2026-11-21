import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalSingleFactorExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactPseudosphericalRight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizedProductConverse
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalPrescribedCompactFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightSingleFactorRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanMultiplicityContainment
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredCompactGenuineness
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupIrreducibility

/-!
# Exhaustion of Table 6 for the original normalized root family

The half-level compact extension supplies the right inducing factor.
For each petite occurrence, the actual short root endpoint and the
covering involution supply the hypotheses of the compact-factor
dichotomy. The same signed quotient is used throughout.
-/

noncomputable section

open CliffordAlgebra LieAlgebra LieAlgebra.Orthogonal LieModule Matrix Representation
open RealCoveringGroup Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan

private def signedSubsetDegreeEquiv {H I : Type*} [Group H] [Fintype I] [DecidableEq I]
    (u : H →* SignedPermutation I) {k l : ℕ} (h : k = l) :
    Representation.Equiv ((signedSubsetRepresentation (ι := I) k).comp u)
      ((signedSubsetRepresentation (ι := I) l).comp u) := by
  subst l
  exact Representation.Equiv.refl _

private def signedSubsetProductDegreeEquiv {H I : Type*}
    [Group H] [Fintype I] [DecidableEq I]
    (u : H →* SignedPermutation I) (k : ℕ) {d l : ℕ} (h : d = l) :
    Representation.Equiv
      (((signedSubsetRepresentation (ι := I) k).prod (signedSubsetRepresentation d)).comp u)
      (((signedSubsetRepresentation (ι := I) k).prod (signedSubsetRepresentation l)).comp u) := by
  subst l
  exact Representation.Equiv.refl _

variable {n : ℕ} {G E L R : Type} [Group G] [Group E] [Group L] [Group R]
  {EG HG EK HK EA HA : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R] [CompactSpace R]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  (C : AlgebraicDoubleCover G E) (θ : MulAut G) (B : Subgroup G)

set_option hygiene false in
local notation "A" => borelThetaIntersection θ B
set_option hygiene false in
local notation "K" => cartanFixedSubgroup θ
local notation "M" => compactCartanIntersection θ B
local notation "Ac" => C.preimage A
set_option hygiene false in
local notation "Kc" => C.preimage K
local notation "Mc" => C.preimage M
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "W" => ↥N ⧸ (Ac).subgroupOf N
local notation "𝔤" => GroupLieAlgebra IG G
set_option hygiene false in
local notation "J" => Fin (n + 1)
local notation "P" => Unit ⊕ J
local notation "Mat" => Matrix (P ⊕ J) (P ⊕ J) ℝ
local notation "insertRight" => (Function.Embedding.inr : J ↪ P)
local notation "SO[" T "]" => (Matrix.specialOrthogonalGroup T ℝ : Type)
set_option hygiene false in
local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local notation "Uᵣ" => ((Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J)

variable [ChartedSpace HA A] [LieGroup IA ∞ A]
  [ChartedSpace HK Kc] [LieGroup IK ∞ Kc] [CompactSpace Kc]
  [TopologicalSpace (CliffordAlgebra Qℝ)] [IsModuleTopology ℝ (CliffordAlgebra Qℝ)]

private local instance : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ EG)
private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
private local instance (priority := 2000) : TopologicalSpace Mat :=
  let T : NormedAddCommGroup Mat := inferInstance
  T.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
private local instance : CompleteSpace Mat := FiniteDimensional.complete ℝ _
private local instance : ChartedSpace Mat Matˣ := Units.instChartedSpace
private local instance {H : Type*} [Group H] (V : FDRep ℂ H) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance {H : Type*} [Group H] (V : FDRep ℂ H) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Exhaustion in Table 6 for the prescribed normalized root family and
the original inducing extension. This is the forward assertion used
in Proposition 12.11 for type B. -/
theorem exists_typeB_originalTableRow_of_normalized_family
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [Finite ↥(Ac ⊓ Kc)]
    (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (rot : a.root → ℝ → Kc)
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA) C B K M θ hs hi a φ rot)
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (hpL : IsCoveringMap (CL.proj : L → SO[P])) (hpR : IsCoveringMap (CR.proj : R → SO[J]))
    (e : (L × R) ≃ₜ* Kc) (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (α₀ : a.root)
    (hm : coveredCartanInclusion hR (prescribedRootElements hR α₀) = e (CL.z, 1))
    (hz : e (CL.z, CR.z) = (preimageCover C K).z)
    (dN : ↥N ≃* (orthogonalProductSplitNormalizer insertRight).comap (CL.proj.prodMap CR.proj))
    (u : W ≃* SignedPermutation J)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hker :
      let w₀ := (orthogonalProductSplitWeylAction insertRight).comp
        ((CL.proj.prodMap CR.proj).subgroupComap (orthogonalProductSplitNormalizer insertRight))
      (w₀).ker.comap dN.toMonoidHom = (Ac).subgroupOf N)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) =
      orthogonalProductSplitWeylAction insertRight
        ((CL.proj.prodMap CR.proj).subgroupComap (orthogonalProductSplitNormalizer insertRight) (dN g)))
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' P J ℝ)
    (hdθ : ∀ X, (d (mulAutDifferential θ hs hi X) : Mat) = -(d X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal insertRight (x X))
        (orthogonalProductSplitDiagonal insertRight (x X))ᵀ 0)
    (r : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hr : ∀ α (X : a), α.1 X = (r α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat))
    (hb : ∀ k : L × R, (F (C.proj ((e k).val)) : Mat) =
      orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
    (δ : FDRep ℂ Mc) (hδp : IsPseudosphericalMType hR δ.ρ)
    (hδg : (preimageCover C M).IsGenuine δ.ρ)
    (κ : Representation ℂ Kc δ)
    (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ)
    (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ)
    (hκhalf : HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2)) :
    ∃ (κᵣ : FDRep ℂ R) (label : TypeASpinLabel n),
      IsIrreducible κᵣ.ρ ∧ CR.IsGenuine κᵣ.ρ ∧
      Nonempty (Representation.Equiv (κ.comp e.toMulEquiv.toMonoidHom)
        (κᵣ.ρ.comp (MonoidHom.snd L R))) ∧
      TypeBOriginalRightSpinLabel ER.toMulEquiv κᵣ.ρ label ∧
      (letI := typeACoveredCompactChartedSpace CR hpR
       letI := typeACoveredCompactLieGroup CR hpR
       ∃ hsκᵣ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance κᵣ.ρ,
         HasRepresentationLevelAtMost _ κᵣ.ρ hsκᵣ
           (fun v : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
             (typeACoveredCompactPlaneRotation CR hpR v)
             (typeACoveredCompactPlaneRotation_zero CR hpR v)) (1 / 2)) ∧
      ∀ (μ : FDRep ℂ Kc) (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
        IsIrreducible μ.ρ → HasRepresentationLevelAtMost _ μ.ρ hμ (compactRootVectors hR) 2 →
        Nontrivial (CompactMultiplicity Ac Kc δ.ρ μ.ρ) →
        ∃ row : TypeBSpinTableSixRow n, row.inducingLabel = label ∧
          Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ.ρ) hδ)
            (row.weylRepresentation.ρ.comp u.toMonoidHom)) := by
  letI : IsKilling ℝ (typeB J ℝ) := isKilling_typeB
  letI : IsTriangularizable ℝ a 𝔤 := hR.2.2.2.2.1
  let s := coveredCartanInclusion hR
  have hsinj : Function.Injective s := by
    intro v w hv
    apply Subtype.ext
    exact congrArg (fun y : Kc ↦ (y : E)) hv
  let m := prescribedRootElements hR α₀
  have hmδ := hδp.2 α₀
  let j := C.proj.comp (Kc).subtype
  have hφ α := (hR.2.2.2.2.2 α).1
  have hrot α := (hR.2.2.2.2.2 α).2.1
  letI : IsIrreducible δ.ρ := hδp.1
  have hDeck (μ : FDRep ℂ Kc) [IsIrreducible μ.ρ]
      (hOcc : Nontrivial (CompactMultiplicity Ac Kc δ.ρ μ.ρ)) :
      μ.ρ (preimageCover C K).z = -1 := by
    obtain ⟨f, hf⟩ := (nontrivial_compactMultiplicity_iff_contains Ac Kc).mp hOcc
    have hg := compact_isGenuine_of_cartan_embedding C A K μ.ρ δ.ρ hδg f hf
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.neg_apply, Module.End.one_apply] using hg v
  letI : IsIrreducible (κ.comp s) := by rw [show κ.comp s = δ.ρ from hδ]; infer_instance
  letI : IsIrreducible κ := isIrreducible_of_restriction κ s
  let τ : FDRep ℂ Kc := FDRep.of κ
  letI : IsIrreducible τ.ρ := inferInstanceAs (IsIrreducible κ)
  let fκ : CompactMultiplicity Ac Kc δ.ρ τ.ρ :=
    ⟨LinearMap.id, fun g ↦ by
      change κ (coveredCartanInclusion hR g) = δ.ρ g
      exact DFunLike.congr_fun hδ g⟩
  letI : Nontrivial (Representation.asModule δ.ρ) :=
    IsSimpleModule.nontrivial ℂ[Mc] (Representation.asModule δ.ρ)
  letI : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  have hfκ : fκ ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : δ)
    intro h
    exact hv (congrArg (fun f : CompactMultiplicity Ac Kc δ.ρ τ.ρ ↦ f v) h)
  have hgκ := hDeck τ ⟨fκ, 0, hfκ⟩
  obtain ⟨κᵣ, hiκᵣ, hsκᵣ, hgκᵣ, hκᵣhalf, ⟨eκ⟩⟩ :=
    exists_typeBOriginalCompact_pseudospherical_right_factor
      hn CL hpL CR hpR e τ hκ s hsinj m hm δ.ρ hmδ fκ hfκ (preimageCover C K).z hz hgκ
      a θ hs hi ha d hdθ x hx r hr F hF hd j hb φ rot hφ hrot hκhalf
  letI := hiκᵣ
  obtain ⟨label, hLabel, hRows⟩ := exists_typeB_originalTableRow_of_petiteFactors Ac Kc CL CR
    hn e.toMulEquiv dN u hdN hker hu hpL hpR ER hzER hxER δ.ρ κ hδ κᵣ hgκᵣ
    eκ hsκᵣ hκᵣhalf
  refine ⟨κᵣ, label, hiκᵣ, hgκᵣ, ⟨eκ⟩, hLabel, ⟨hsκᵣ, hκᵣhalf⟩, ?_⟩
  intro μ hμ hiμ hPetite hOcc
  letI := hiμ
  letI := hOcc
  obtain ⟨f, hf⟩ := exists_ne (0 : CompactMultiplicity Ac Kc δ.ρ μ.ρ)
  have hgμ := hDeck μ hOcc
  exact hRows μ hOcc (exists_typeBOriginalCompact_petite_factors_of_normalized_roots
    hn CL hpL CR hpR ER hzER hxER e μ hμ s hsinj m hm δ.ρ hmδ f hf
    (preimageCover C K).z hz hgμ a θ hs hi ha d hdθ x hx r hr F hF hd j hb
    φ rot hφ hrot hPetite)

section ProductRealization

open scoped SpecialOrthogonalCayley

local notation "P₀" => Fin (n + 2)
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so P₀ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Uₗ" => ((Fin 2 ⊕ Fin (Fintype.card P₀ - 2)) ≃ P₀)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Irreducible compact factors with the prescribed plane bounds
give a petite compact type for the original normalized root family. -/
theorem exists_typeB_originalPetite_of_compactFactors
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤]
    (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kc)
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA) C B K M θ hs hi a φ rot)
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (hpL : IsCoveringMap (CL.proj : L → SO[P])) (hpR : IsCoveringMap (CR.proj : R → SO[J]))
    (e : (L × R) ≃ₜ* Kc)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' P J ℝ)
    (hdθ : ∀ X, (d (mulAutDifferential θ hs hi X) : Mat) = -(d X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal insertRight (x X))
        (orthogonalProductSplitDiagonal insertRight (x X))ᵀ 0)
    (r : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hr : ∀ α (X : a), α.1 X = (r α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat))
    (hb : ∀ k : L × R, (F (C.proj ((e k).val)) : Mat) =
      orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
    (ρ : FDRep ℂ L) (σ : FDRep ℂ R) [IsIrreducible ρ.ρ] [IsIrreducible σ.ρ]
    (cL cR : ℝ) (hshort : 2 * cL ≤ 2) (hlong : cL + cR ≤ 2) :
    let CL₀ := typeBPositiveCoordinateCover CL
    let hpL₀ := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL₀ hpL₀
    letI := typeACoveredCompactLieGroup CL₀ hpL₀
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R)) (σ.ρ.comp (MonoidHom.snd L R))
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ.ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ.ρ),
      HasRepresentationLevelAtMost _ ρ.ρ hρ
        (fun v : Uₗ ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL₀ hpL₀ v)
          (typeACoveredCompactPlaneRotation_zero CL₀ hpL₀ v)) cL →
      HasRepresentationLevelAtMost _ σ.ρ hσ
        (fun v : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hpR v)
          (typeACoveredCompactPlaneRotation_zero CR hpR v)) cR →
      ∃ (μ : FDRep ℂ Kc) (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
        IsIrreducible μ.ρ ∧ HasRepresentationLevelAtMost _ μ.ρ hμ (compactRootVectors hR) 2 ∧
          Nonempty (Representation.Equiv (μ.ρ.comp e.toMulEquiv.toMonoidHom) π) := by
  intro CL₀ hpL₀
  letI : ChartedSpace ↥Sₗ L := typeACoveredCompactChartedSpace CL₀ hpL₀
  letI : LieGroup Iₗ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
  letI : ChartedSpace ↥Sᵣ R := typeACoveredCompactChartedSpace CR hpR
  letI : LieGroup Iᵣ ∞ R := typeACoveredCompactLieGroup CR hpR
  intro π hρ hσ hL hRgt
  letI : IsKilling ℝ (typeB J ℝ) := isKilling_typeB
  letI : IsTriangularizable ℝ a 𝔤 := hR.2.2.2.2.1
  let IP := (Iₗ).prod Iᵣ
  have hfst : ContMDiff IP Iₗ ∞ (MonoidHom.fst L R : L × R → L) := contMDiff_fst
  have hsnd : ContMDiff IP Iᵣ ∞ (MonoidHom.snd L R : L × R → R) := contMDiff_snd
  obtain ⟨hFin, hπ⟩ := isSmoothFiniteRepresentation_tprod
    (ρ.ρ.comp (MonoidHom.fst L R)) (σ.ρ.comp (MonoidHom.snd L R)) inferInstance inferInstance
    (hρ.comp (MonoidHom.fst L R) hfst) (hσ.comp (MonoidHom.snd L R) hsnd)
  letI := hFin
  have hiπ : IsIrreducible π := irreducible_externalTensorProduct ρ.ρ σ.ρ
  let j := C.proj.comp (Kc).subtype
  have hnorm α := normalizedRootData_pullback_compact_equiv (IP := IP) e j a θ hs hi α
    (φ α) (rot α) (hR.2.2.2.2.2 α).1 (hR.2.2.2.2.2 α).2.1
  have hlevel := typeBOriginalProduct_petite_of_normalized_roots_and_plane_bounds
    hn CL hpL CR hpR ρ.ρ σ.ρ a θ hs hi ha d hdθ x hx r hr F hF hd cL cR hshort hlong
    (j.comp e.toMulEquiv.toMonoidHom) hb φ (fun α t ↦ e.symm (rot α t))
    (fun α ↦ (hnorm α).1) (fun α ↦ (hnorm α).2) hρ hσ hπ hL.2 hRgt.2
  let j₀ := e.symm.toMulEquiv.toMonoidHom
  have hj₀ : ContMDiff IK IP ∞ j₀ :=
    (typeBOriginalCompactProduct_smooth (IK := IK) CL hpL CR hpR e).2
  let μ : FDRep ℂ Kc := FDRep.of (π.comp j₀)
  let hμ := hπ.comp j₀ hj₀
  have hiμ : IsIrreducible μ.ρ := (irreducible_comp_surjective_iff j₀ e.symm.surjective π).mpr hiπ
  have hμlevel := hasRepresentationLevelAtMost_comp_of_restricted_rotations _ π hπ j₀ hj₀ id
    (fun α t ↦ e.symm (rot α t)) rot (fun α ↦ (hnorm α).2.1)
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.1)
    (fun α ↦ (hnorm α).2.2.1) (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1)
    (fun _ _ ↦ rfl) 2 hlevel
  have heq : μ.ρ.comp e.toMulEquiv.toMonoidHom = π := by
    apply MonoidHom.ext
    intro k
    change π (e.symm (e k)) = π k
    rw [e.symm_apply_apply]
  refine ⟨μ, hμ, hiμ, hμlevel, ?_⟩
  rw [heq]
  exact ⟨Representation.Equiv.refl π⟩

local notation "Pₗ" => Unit ⊕ₗ J
local notation "dim" => Fintype.card J
local notation "Qℂ" => QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
local notation "spinSign" => typeBHalfSpinSign
local notation "B[" k "]" => signedSubsetRepresentation (ι := J) k

private local instance : FiniteDimensional ℂ (ExteriorAlgebra ℂ (Fin (dim / 2) → ℂ)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (dim / 2))).ExteriorAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10000000 in
/-- Every prescribed exterior row for the fixed inducing label occurs
on the original cover with its full Weyl multiplicity. -/
theorem exists_typeB_originalPetiteForExteriorTableRow
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤]
    (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kc)
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA) C B K M θ hs hi a φ rot)
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (hpL : IsCoveringMap (CL.proj : L → SO[P])) (hpR : IsCoveringMap (CR.proj : R → SO[J]))
    (e : (L × R) ≃ₜ* Kc) (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (dN : ↥N ≃* (orthogonalProductSplitNormalizer insertRight).comap (CL.proj.prodMap CR.proj))
    (u : W ≃* SignedPermutation J)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hker :
      let w₀ := (orthogonalProductSplitWeylAction insertRight).comp
        ((CL.proj.prodMap CR.proj).subgroupComap (orthogonalProductSplitNormalizer insertRight))
      (w₀).ker.comap dN.toMonoidHom = (Ac).subgroupOf N)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) =
      orthogonalProductSplitWeylAction insertRight
        ((CL.proj.prodMap CR.proj).subgroupComap (orthogonalProductSplitNormalizer insertRight) (dN g)))
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' P J ℝ)
    (hdθ : ∀ X, (d (mulAutDifferential θ hs hi X) : Mat) = -(d X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal insertRight (x X))
        (orthogonalProductSplitDiagonal insertRight (x X))ᵀ 0)
    (r : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hr : ∀ α (X : a), α.1 X = (r α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat))
    (hb : ∀ k : L × R, (F (C.proj ((e k).val)) : Mat) =
      orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
    (δ : FDRep ℂ Mc) (κ : Representation ℂ Kc δ)
    (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ)
    (κᵣ : FDRep ℂ R)
    (hκ : Representation.Equiv (κ.comp e.toMulEquiv.toMonoidHom) (κᵣ.ρ.comp (MonoidHom.snd L R)))
    (label : TypeASpinLabel n) (hModel : TypeBOriginalRightSpinLabel ER.toMulEquiv κᵣ.ρ label)
    (row : TypeBSpinTableSixRow n) (hLabel : row.inducingLabel = label)
    (hExterior : row.leftHighestWeight ≠ .trivial) :
    ∃ (μ : FDRep ℂ Kc) (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
      IsIrreducible μ.ρ ∧ HasRepresentationLevelAtMost _ μ.ρ hμ (compactRootVectors hR) 2 ∧
        Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ.ρ) hδ)
          (row.weylRepresentation.ρ.comp u.toMonoidHom)) := by
  let CL₀ := typeBPositiveCoordinateCover CL
  let hpL₀ := typeBPositiveCoordinateCover_isCoveringMap CL hpL
  letI : ChartedSpace ↥Sₗ L := typeACoveredCompactChartedSpace CL₀ hpL₀
  letI : LieGroup Iₗ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
  letI : ChartedSpace ↥Sᵣ R := typeACoveredCompactChartedSpace CR hpR
  letI : LieGroup Iᵣ ∞ R := typeACoveredCompactLieGroup CR hpR
  have hP : Fintype.card Pₗ = dim + 1 := by simp [Nat.add_comm]
  let build := exists_typeB_originalPetite_of_compactFactors C θ B hn hs hi a ha φ rot hR
    CL CR hpL hpR e d hdθ x hx r hr F hF hd hb
  rcases hModel with ⟨ho, _, ⟨eInducing⟩⟩ | ⟨he, ⟨eInducing⟩⟩
  · have ho' : Odd (n + 1) := by simpa only [Fintype.card_fin] using ho
    let f := typeBRightOddCliffordExteriorEquiv («J» := J) ho
    let σ : FDRep ℂ R := FDRep.of
      (f.toAlgHom.toMonoidHom.comp (typeBRightComplexCliffordHom ER.toMulEquiv))
    have eκ := compactRightTargetEquiv e.toMulEquiv κ κᵣ.ρ σ.ρ hκ eInducing
    obtain ⟨hsσ, hiσ, _, hσ⟩ := exists_levelHalf_typeBOriginalOddSpinFactor CR hpR ER hzER hxER ho
    letI : IsIrreducible σ.ρ := hiσ
    cases row with
    | singleFactor => exact False.elim (hExterior rfl)
    | evenExterior he' => exact False.elim ((Nat.not_even_iff_odd.mpr ho') he')
    | evenExteriorOther he' => exact False.elim ((Nat.not_even_iff_odd.mpr ho') he')
    | oddExterior _ k hk =>
      have hsmall : 2 * k < dim := by
        obtain ⟨m, hm⟩ := ho'
        have hk' := hk.2
        simp only [Fintype.card_fin]
        omega
      let ρ : FDRep ℂ L := FDRep.of
        ((compactExteriorPowerRepresentation (ι := Pₗ) k).comp CL.proj)
      letI : IsIrreducible ρ.ρ :=
        irreducible_typeBOriginalExteriorFactor CL k (by omega)
      obtain ⟨hsρ, hρ⟩ := exists_levelOne_typeBOriginalExteriorFactor CL hpL k
      obtain ⟨μ, hμ, hiμ, hlevel, ⟨eq⟩⟩ :=
        build ρ σ 1 (1 / 2) (by norm_num) (by norm_num) hsρ hsσ hρ hσ
      have eμ := compactRepresentationEquiv_of_product («K» := Kc) (e := e.toMulEquiv) μ.ρ eq
      have eq := typeB_originalOddExteriorMultiplicityEquiv Ac Kc CL CR e.toMulEquiv dN u
        hdN hker hu ER.toMulEquiv hxER f ho k hk.1 hsmall δ.ρ κ μ.ρ hδ eκ eμ
      have hd : dim + 1 - k = n + 2 - k := by simp only [Fintype.card_fin]
      have eq' := eq.trans (signedSubsetProductDegreeEquiv u.toMonoidHom k hd)
      exact ⟨μ, hμ, hiμ, hlevel, ⟨by
        simpa only [TypeBSpinTableSixRow.weylRepresentation, FDRep.of_ρ'] using eq'⟩⟩
    | oddMiddle _ negative =>
      let m := (n + 1) / 2
      have hm : dim = 2 * m + 1 := by
        obtain ⟨t, ht⟩ := ho'
        simp only [Fintype.card_fin, m]
        omega
      have hmid : 2 * (m + 1) = Fintype.card Pₗ := by omega
      let z := if negative then -(Complex.I ^ (m + 1)) else Complex.I ^ (m + 1)
      have hsq : Complex.I ^ (m + 1) * Complex.I ^ (m + 1) = (-1 : ℂ) ^ (m + 1) := by
        rw [← mul_pow, Complex.I_mul_I]
      have hphase : z * z = (-1 : ℂ) ^ (m + 1) := by
        cases negative <;> simp [z, hsq]
      let H := compactMiddleExteriorEigenspace («J» := Pₗ) (m + 1) hmid z
      letI : AddCommGroup H.toSubmodule := Submodule.addCommGroup _
      let ρ : FDRep ℂ L := FDRep.of (H.toRepresentation.comp CL.proj)
      obtain ⟨hsρ, hiρ, hρ⟩ := exists_levelOne_typeBOriginalMiddleExteriorFactor
        CL hpL (m + 1) hmid z hphase
      letI : IsIrreducible ρ.ρ := hiρ
      obtain ⟨μ, hμ, hiμ, hlevel, ⟨eq⟩⟩ :=
        build ρ σ 1 (1 / 2) (by norm_num) (by norm_num) hsρ hsσ hρ hσ
      have eμ := compactRepresentationEquiv_of_product («K» := Kc) (e := e.toMulEquiv) μ.ρ eq
      have eq := typeB_originalOddMiddleMultiplicityEquiv Ac Kc CL CR e.toMulEquiv dN u
        hdN hker hu ER.toMulEquiv hxER f m hm z hphase δ.ρ κ μ.ρ hδ eκ eμ
      have hdeg : (n + 2) / 2 = m + 1 := by
        simp only [Fintype.card_fin] at hm
        omega
      have eq' := eq.trans (signedSubsetDegreeEquiv u.toMonoidHom hdeg.symm)
      exact ⟨μ, hμ, hiμ, hlevel, ⟨by
        simpa only [TypeBSpinTableSixRow.weylRepresentation, FDRep.of_ρ'] using eq'⟩⟩
  · have he' : Even (n + 1) := by simpa only [Fintype.card_fin] using he
    let f := typeBRightEvenCliffordExteriorEquiv («J» := J) he
    have eκ := compactRightTargetEquiv e.toMulEquiv κ κᵣ.ρ _ hκ eInducing
    have hEven (k m : ℕ) (negative : Bool) (hk : 2 * k ≤ dim) (hm : 2 * m ≤ dim)
        (hkm : k = m ∨ k = m + 1) (hpar : (-1 : ℂ) ^ m * spinSign negative = spinSign label.val) :
        ∃ (μ : FDRep ℂ Kc) (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
          IsIrreducible μ.ρ ∧ HasRepresentationLevelAtMost _ μ.ρ hμ (compactRootVectors hR) 2 ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ.ρ) hδ)
              ((B[if k = m then m else dim - m]).comp u.toMonoidHom)) := by
      let ε := spinSign negative
      have hε : ε * ε = 1 := by cases negative <;> norm_num [ε, typeBHalfSpinSign]
      have hOrth (i j : J) (hij : i ≠ j) : (Qℂ).IsOrtho (Pi.basisFun ℂ J i) (Pi.basisFun ℂ J j) := by
        simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij
      let σ : FDRep ℂ R := FDRep.of
        ((evenCliffordVolumeAction Qℂ (Pi.basisFun ℂ J) hOrth f ε).toMonoidHom.comp
          (typeBRightComplexCliffordHom ER.toMulEquiv))
      obtain ⟨hsσ, hiσ, _, hσ⟩ :=
        exists_levelHalf_typeBOriginalEvenHalfSpinFactor CR hpR ER hzER hxER he ε hε
      letI : IsIrreducible σ.ρ := hiσ
      let ρ : FDRep ℂ L := FDRep.of
        ((compactExteriorPowerRepresentation (ι := Pₗ) k).comp CL.proj)
      letI : IsIrreducible ρ.ρ := irreducible_typeBOriginalExteriorFactor CL k (by omega)
      obtain ⟨hsρ, hρ⟩ := exists_levelOne_typeBOriginalExteriorFactor CL hpL k
      obtain ⟨μ, hμ, hiμ, hlevel, ⟨eq⟩⟩ :=
        build ρ σ 1 (1 / 2) (by norm_num) (by norm_num) hsρ hsσ hρ hσ
      have eμ := compactRepresentationEquiv_of_product («K» := Kc) (e := e.toMulEquiv) μ.ρ eq
      exact ⟨μ, hμ, hiμ, hlevel, ⟨typeB_originalEvenExteriorMultiplicityEquiv Ac Kc CL CR
        e.toMulEquiv dN u hdN hker hu ER.toMulEquiv hxER he f ε (spinSign label.val) hε
        k m hk hm hkm hpar δ.ρ κ μ.ρ hδ eκ eμ⟩⟩
    cases row with
    | singleFactor => exact False.elim (hExterior rfl)
    | oddExterior ho => exact False.elim ((Nat.not_even_iff_odd.mpr ho) he')
    | oddMiddle ho => exact False.elim ((Nat.not_even_iff_odd.mpr ho) he')
    | evenExterior _ k hk negative =>
      have hdegree : 2 * k ≤ dim := by
        have h := hk.2
        simp only [Fintype.card_fin]
        omega
      have hpar : (-1 : ℂ) ^ k * spinSign negative = spinSign label.val :=
        (typeBHalfSpinSign_xor_parity k negative).symm.trans
          (congrArg (fun v : TypeASpinLabel n ↦ spinSign v.val) hLabel)
      obtain ⟨μ, hμ, hiμ, hlevel, ⟨eq⟩⟩ :=
        hEven k k negative hdegree hdegree (Or.inl rfl) hpar
      have eq' := eq.trans (signedSubsetDegreeEquiv u.toMonoidHom (if_pos rfl))
      exact ⟨μ, hμ, hiμ, hlevel, ⟨by
        simpa only [TypeBSpinTableSixRow.weylRepresentation, FDRep.of_ρ'] using eq'⟩⟩
    | evenExteriorOther _ k hk negative =>
      let m := k - 1
      have hpos := hk.1
      have hdegree : 2 * k ≤ dim := by
        have h := hk.2
        simp only [Fintype.card_fin]
        omega
      have hp : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (k + 1) := by
        rw [show k + 1 = m + 2 by omega, pow_add]
        norm_num
      have hpar : (-1 : ℂ) ^ m * spinSign negative = spinSign label.val := by
        rw [hp]
        exact (typeBHalfSpinSign_xor_parity (k + 1) negative).symm.trans
          (congrArg (fun v : TypeASpinLabel n ↦ spinSign v.val) hLabel)
      have hdeg : dim - m = n + 2 - k := by simp only [Fintype.card_fin]; omega
      obtain ⟨μ, hμ, hiμ, hlevel, ⟨eq⟩⟩ :=
        hEven k m negative hdegree (by omega) (Or.inr (by omega)) hpar
      have eq' := eq.trans (signedSubsetDegreeEquiv u.toMonoidHom
        (by rw [if_neg (show k ≠ m by omega), hdeg]))
      exact ⟨μ, hμ, hiμ, hlevel, ⟨by
        simpa only [TypeBSpinTableSixRow.weylRepresentation, FDRep.of_ρ'] using eq'⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- Every single-factor row for the prescribed inducing extension is
realized by an original irreducible petite compact type. -/
theorem exists_typeB_originalPetiteForSingleFactorTableRow
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤]
    (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kc)
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA) C B K M θ hs hi a φ rot)
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (hpL : IsCoveringMap (CL.proj : L → SO[P])) (hpR : IsCoveringMap (CR.proj : R → SO[J]))
    (e : (L × R) ≃ₜ* Kc) (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (dN : ↥N ≃* (orthogonalProductSplitNormalizer insertRight).comap (CL.proj.prodMap CR.proj))
    (u : W ≃* SignedPermutation J)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hker :
      let w₀ := (orthogonalProductSplitWeylAction insertRight).comp
        ((CL.proj.prodMap CR.proj).subgroupComap (orthogonalProductSplitNormalizer insertRight))
      (w₀).ker.comap dN.toMonoidHom = (Ac).subgroupOf N)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) =
      orthogonalProductSplitWeylAction insertRight
        ((CL.proj.prodMap CR.proj).subgroupComap (orthogonalProductSplitNormalizer insertRight) (dN g)))
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' P J ℝ)
    (hdθ : ∀ X, (d (mulAutDifferential θ hs hi X) : Mat) = -(d X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal insertRight (x X))
        (orthogonalProductSplitDiagonal insertRight (x X))ᵀ 0)
    (r : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hr : ∀ α (X : a), α.1 X = (r α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat))
    (hb : ∀ k : L × R, (F (C.proj ((e k).val)) : Mat) =
      orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
    (δ : FDRep ℂ Mc) (κ : Representation ℂ Kc δ)
    (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ)
    (κᵣ : FDRep ℂ R) [IsIrreducible κᵣ.ρ] (hgκ : CR.IsGenuine κᵣ.ρ)
    (hκ : Representation.Equiv (κ.comp e.toMulEquiv.toMonoidHom) (κᵣ.ρ.comp (MonoidHom.snd L R)))
    (label : TypeASpinLabel n) (k : Fin ((n + 1) / 2 + 1)) :
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hsκᵣ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance κᵣ.ρ),
      HasRepresentationLevelAtMost _ κᵣ.ρ hsκᵣ
        (fun v : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hpR v)
          (typeACoveredCompactPlaneRotation_zero CR hpR v)) (1 / 2) →
      ∃ (μ : FDRep ℂ Kc) (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
        IsIrreducible μ.ρ ∧ HasRepresentationLevelAtMost _ μ.ρ hμ (compactRootVectors hR) 2 ∧
          Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ.ρ) hδ)
            ((TypeBSpinTableSixRow.singleFactor label k).weylRepresentation.ρ.comp u.toMonoidHom)) := by
  let CL₀ := typeBPositiveCoordinateCover CL
  let hpL₀ := typeBPositiveCoordinateCover_isCoveringMap CL hpL
  letI : ChartedSpace ↥Sₗ L := typeACoveredCompactChartedSpace CL₀ hpL₀
  letI : LieGroup Iₗ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
  letI : ChartedSpace ↥Sᵣ R := typeACoveredCompactChartedSpace CR hpR
  letI : LieGroup Iᵣ ∞ R := typeACoveredCompactLieGroup CR hpR
  intro hsκᵣ hκᵣhalf
  obtain ⟨σ, hsσ, hiσ, _, hσ, ⟨eRight⟩⟩ :=
    exists_typeBRightSingleFactorForTwoRow CR hpR ER hzER hxER hn k.val
      (Nat.le_of_lt_succ k.isLt) κᵣ hgκ hsκᵣ hκᵣhalf
  let ρ : FDRep ℂ L := FDRep.of (Representation.trivial ℂ L ℂ)
  obtain ⟨hsρ, hiρ, hρ⟩ := exists_levelZero_typeBOriginalTrivialFactor CL hpL
  letI : IsIrreducible ρ.ρ := hiρ
  letI : IsIrreducible σ.ρ := hiσ
  obtain ⟨μ, hμ, hiμ, hlevel, ⟨eμ⟩⟩ := exists_typeB_originalPetite_of_compactFactors
    C θ B hn hs hi a ha φ rot hR CL CR hpL hpR e d hdθ x hx r hr F hF hd hb
    ρ σ 0 (3 / 2) (by norm_num) (by norm_num) hsρ hsσ hρ hσ
  obtain ⟨removeLeft⟩ := exists_tensorEquiv_comp_of_trivial_left
    (MonoidHom.fst L R) (MonoidHom.snd L R) ρ.ρ σ.ρ rfl
  let eμRight := compactRepresentationEquiv_of_product («K» := Kc) (e := e.toMulEquiv)
    μ.ρ (eμ.trans removeLeft)
  let eκRight := compactRepresentationEquiv_of_product («K» := Kc) (e := e.toMulEquiv) κ hκ
  refine ⟨μ, hμ, hiμ, hlevel, ⟨?_⟩⟩
  exact typeB_originalSingleFactorMultiplicityEquiv Ac Kc CL CR e.toMulEquiv dN u hdN hker hu
    k.val δ.ρ κ μ.ρ hδ κᵣ.ρ σ.ρ eκRight eμRight eRight

end ProductRealization

end Langlands.RealCoveringGroups
