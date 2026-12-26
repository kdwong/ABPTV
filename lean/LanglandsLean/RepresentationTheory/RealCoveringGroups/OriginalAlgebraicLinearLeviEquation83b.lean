import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviComparisonApplications
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleFactorBorelNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviProductCriteria
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction

/-! # Equation (8.3)(b) on the original associated linear Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData Langlands.Tori
open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule RealCoveringGroup Representation
open Topology
open scoped CategoryTheory.MonObj Classical ContDiff DirectSum Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ (Grp.X G))
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)
local notation "ChartV" E:arg => 𝓘(ℝ, E)
local notation "TangentV" E:arg G:arg => GroupLieAlgebra (ChartV E) G
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

open scoped RealGroupPoints
attribute [local instance] originalComponentIsogenyConnected originalComponentIsogenyRegularity RealGroupPoints.topologicalGroup tangentFiniteDimensional realVectorGroupChartedSpace realVectorGroupLieGroup openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] originalCompactComponentsAlgClosure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 250000
private abbrev OriginalAlgebraicLinearLeviStatement : Prop :=
    ∀ {E_B E_K V EndA : Type}
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [CompleteSpace E_B] [FiniteDimensional ℝ E_B]
    [NormedAddCommGroup E_K] [NormedSpace ℝ E_K] [FiniteDimensional ℝ E_K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedRing EndA] [NormedAlgebra ℝ EndA] [CompleteSpace EndA]
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)] [IsSimple ℝ (Tangent G)]
    (B_alg T : Subobject G)
    (hB_alg : IsClosedSubgroupScheme G B_alg)
    [IsAffine (B_alg : Grp (Over S)).X.left] [Smooth (B_alg : Grp (Over S)).X.hom]
    [GeometricallyConnected (B_alg : Grp (Over S)).X.hom]
    (hT : IsGeometricMaximalTorus ℝ ℂ G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (j : (T : Grp (Over S)) ⟶ (B_alg : Grp (Over S))) (hj : j ≫ B_alg.arrow = T.arrow)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (RP G)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ) (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hθC : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (hneg : ∀ x : a, mulAutDifferential θ hθ hθi (x : Tangent G) = -(x : Tangent G))
    (c : a ≃ₗ[ℝ] V) (ν : a →ₗ[ℝ] ℂ)
    (Δ : (rootSystem a).Base) (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (coroot α.val)).im)
    (Y : a) (hY : ∀ α : a.root, α.val Y ≠ 0) (hYsimple : ∀ α : Δ.support, 0 < α.val.val Y)
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G)
    (p : a.root → SL →* RP G) (hp : ∀ α, ContMDiff IS (Chart G) ∞ (p α))
    (hdp : ∀ α (x : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (p α) x = φ α (sl2TangentLieEquiv x))
    (ρ : RP G →* EndAˣ) (hρ : ContMDiff (Chart G) 𝓘(ℝ, EndA) ∞ ρ)
    (hρi : Function.Injective ρ) (hρd : Function.Injective (homLieHom ρ hρ))
    (pos : Multiplicative V →* RP G) (hposi : Function.Injective pos)
    (hpos : ∀ v : V, pos (Multiplicative.ofAdd v) = lieGroupExp (I := Chart G) (c.symm v : Tangent G)),
    let B := subgroupSchemePoints G B_alg pt
    let A := borelThetaIntersection θ B
    let K := cartanFixedSubgroup θ
    let I := imaginaryParameterElement a ν
    let s := lieGroupExp (I := Chart G) (I : Tangent G)
    let L_alg := algebraicRealPointCentralizer G s
    let L := subgroupSchemePoints G L_alg pt
    let BL := B.comap L.subtype
    let KL := K.comap L.subtype
    let R₀ : Set a.root := {α ∈ Δ.support | (ν (coroot α.val)).im = 0}
    let rₛ := Relation.EqvGen.setoid (fun x y : R₀ ↦ x ≠ y ∧ (rootSystem a).pairing x y ≠ 0)
    let J := Quotient rₛ
    let E (i : J) : Set R₀ := {x | Quotient.mk rₛ x = i}
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
    A = subgroupSchemePoints G T pt →
    (homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule →
    ∀ [ChartedSpace E_B B] [LieGroup 𝓘(ℝ, E_B) ∞ B]
      [ChartedSpace E_K K] [CompactSpace K] [Finite ↥(B ⊓ K)]
      (hB : ContMDiff 𝓘(ℝ, E_B) (Chart G) ∞ B.subtype)
      (hK : ContMDiff 𝓘(ℝ, E_K) (Chart G) ∞ K.subtype),
    Function.Injective (homLieHom B.subtype hB) →
    (homLieHom B.subtype hB).toLinearMap.range = a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) →
    ∀ (m : B →* ↥(B ⊓ K)) [ContractibleSpace m.ker],
    Continuous m → (∀ z, m (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (ℓ : B →* Multiplicative V),
    ContMDiff 𝓘(ℝ, E_B) 𝓘(ℝ, V) ∞ (fun x ↦ (ℓ x).toAdd) →
    (∀ z : ↥(B ⊓ K), ℓ (Subgroup.inclusion inf_le_left z) = 1) →
    (∀ (x : GroupLieAlgebra 𝓘(ℝ, E_B) B) (hx : homLieHom B.subtype hB x ∈ a),
      mfderiv 𝓘(ℝ, E_B) 𝓘(ℝ, V) (fun b ↦ (ℓ b).toAdd) 1 x = c ⟨homLieHom B.subtype hB x, hx⟩) →
    ∀ (b : RP G → B) (k : RP G → K),
    ContMDiff (Chart G) 𝓘(ℝ, E_B) ∞ b → ContMDiff (Chart G) 𝓘(ℝ, E_K) ∞ k →
    (∀ x, (b x : RP G) * (k x : RP G) = x ∧ m (b x) = 1) →
    (∀ α, φ α ≠ 0) →
    (∀ α, φ α sl2E ∈ weightSpace (Tangent G) (α.val : a → ℝ)) →
    (∀ α X, φ α (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ α X)) →
    ∀ (κ : Representation ℂ K ℂ),
    (∀ z : (Subgroup.connectedComponentOfOne (RP G)).comap K.subtype, κ (z : K) = 1) →
    ∀ (H : J → Grp (Over S))
      [∀ i, IsAffine (H i).X.left] [∀ i, Smooth (H i).X.hom] [∀ i, GeometricallyConnected (H i).X.hom]
      [∀ i, ConnectedSpace (RP (H i))] [∀ i, IsKilling ℝ (Tangent (H i))] [∀ i, IsSimple ℝ (Tangent (H i))]
      (T_H : ∀ i, Subobject (H i)) (hT_H : ∀ i, IsClosedSubgroupScheme (H i) (T_H i))
      (hSplit_H : ∀ i, IsSplitTorus ℝ (T_H i : Grp (Over S)))
      (θ_H : ∀ i, MulAut (RP (H i))) (B_alg_H : ∀ i, Subobject (H i)),
    let B_H i := subgroupSchemePoints (H i) (B_alg_H i) pt
    (∀ i, borelThetaIntersection (θ_H i) (B_H i) = subgroupSchemePoints (H i) (T_H i) pt) →
    ∀ (aH : ∀ i, LieSubalgebra ℝ (Tangent (H i))) [∀ i, (aH i).IsCartanSubalgebra]
      [∀ i, IsTriangularizable ℝ (aH i) (Tangent (H i))]
      (ΔH : ∀ i, (rootSystem (aH i)).Base) (eH : ∀ i, E i ≃ (ΔH i).support)
      (YH : ∀ i, aH i),
    (∀ i (α : (ΔH i).support), 0 < α.val.val (YH i)) →
    (∀ i, IsAlgebraicallySimplyConnected ℝ (H i).X.left) →
    (∀ i (α β : E i), (rootSystem (aH i)).pairing (eH i α) (eH i β) =
      (rootSystem a).pairing α.val.val β.val.val) →
    (∀ i,
      let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
      let : IsAffine (T_H i : Grp (Over S)).X.left := isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
      let : Smooth (T_H i : Grp (Over S)).X.hom := (hSplit_H i).smooth
      (homLieDifferential (I := Chart (T_H i : Grp (Over S))) (J := Chart (H i))
        (realGroupHom (T_H i).arrow)).toLinearMap.range = (aH i).toSubmodule) →
    let K_H i := cartanFixedSubgroup (θ_H i)
    let : ∀ i, IsAffine (T_H i : Grp (Over S)).X.left := fun i ↦
      let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
      isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
    let : ∀ i, Smooth (T_H i : Grp (Over S)).X.hom := fun i ↦ (hSplit_H i).smooth
    ∀ (factorBorel : ∀ i, OriginalSimpleFactorBorelRealization
      (H i) (T_H i) (B_alg_H i) (θ_H i) (aH i) (YH i)),
    let A_H i := Model (T_H i : Grp (Over S))
    let F_B i := Fin (factorBorel i).borelDimension → ℝ
    let F_K i := Fin (factorBorel i).compactDimension → ℝ
    let : ∀ i, ChartedSpace (F_B i) (B_H i) := fun i ↦ (factorBorel i).borelChart
    let : ∀ i, ChartedSpace (F_K i) (K_H i) := fun i ↦ (factorBorel i).compactChart
    let : ∀ i, LieGroup 𝓘(ℝ, F_B i) ∞ (B_H i) := fun i ↦ (factorBorel i).borelGroup
    let : ∀ i, LieGroup 𝓘(ℝ, F_K i) ∞ (K_H i) := fun i ↦ (factorBorel i).compactGroup
    let norm i := (factorBorel i).normalization
    let cH i := (norm i).coordinates
    let m_H (i : J) : B_H i →* ↥(B_H i ⊓ K_H i) := (norm i).retraction
    let ℓH (i : J) : B_H i →* Multiplicative (A_H i) := (norm i).logarithm
    let rH (i : J) := (Finset.univ.filter (fun α : (aH i).root ↦ 0 < α.val (YH i))).image
      (fun α ↦ (α.val : aH i →ₗ[ℝ] ℝ).comp (cH i).symm.toLinearMap)
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    let νV := ν.comp c.symm.toLinearMap
    let roots₀ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val Y ∧ (ν (coroot α.val)).im = 0)).image
      (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ∃ (n : ℕ) (cL : ChartedSpace (Fin n → ℝ) L), letI := cL
    ∃ lL : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ L, letI := lL
    ∃ (m_L : BL →* ↥(BL ⊓ KL)) (d : ∀ i, A_H i →L[ℝ] V),
        Continuous m_L ∧
        (∀ z, m_L (Subgroup.inclusion inf_le_left z) = z) ∧
        (∀ i (x : (ΔH i).support), d i (cH i ((rootSystem (aH i)).coroot x)) =
          c (coroot ((eH i).symm x).val.val.val)) ∧
        let κ₀ := κ.comp (L.subtype.subgroupComap K)
        let δ₀ := κ₀.comp (Subgroup.inclusion (show BL ⊓ KL ≤ KL from inf_le_right))
        let ℓ₀ := ℓ.comp (L.subtype.subgroupComap B)
        let ν_H i := νV.comp (d i).toLinearMap
        let leviTest := normalizedPrincipalSeriesUnitarizable (F := Fin n → ℝ)
          BL KL m_L ℓ₀ δ₀ roots₀ νV κ₀
        (leviTest ↔ (∀ x : Z, (νV (x : V)).re = 0) ∧
          ∀ i, SphericalPrincipalSeriesUnitarizable (F := Model (H i))
            (B_H i) (K_H i) (m_H i) (ℓH i) (rH i) (ν_H i))

/-- Equation (8.3)(b) on the original associated linear Levi of a dominant
imaginary parameter. Construct its positive center and the simple-factor
multiplication, and restrict the original linear compact character to the
actual Levi and simple factor compact subgroups.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalAlgebraicLevi_linear_unitarity : OriginalAlgebraicLinearLeviStatement := by
  intro E_B E_K V EndA _ _ _ _ _ _ _ _ _ _ _ _ _
    G _ _ _ _ _ B_alg T hB_alg _ _ _ hT hSplit j hj ϑ hϑ θ hreal hc hθ hθi hθC
    a _ _ hneg c ν Δ hdom Y hY hYsimple φ p hp hdp ρ hρ hρi hρd pos hposi hpos
  classical
  intro B A K I s L_alg L BL KL R₀ rₛ J E iT aT sT hCartan ha
  intro _ _ _ _ _ hB hK hBi hBr m _ hm hret ℓ hℓ hℓM hBLog b k hb hk hBK
  have hInduction := exists_originalLevi_inducing_data_at_exponential
    G B_alg T hB_alg hT.1 hSplit j hj ϑ hϑ θ hreal hθ a ν Δ hdom Y hYsimple ha
    hCartan (hneg I) (EB := E_B) (EK := E_K) (A := V) hB hK hBr m hm hret ℓ hℓM b k hb hk hBK
  have hSmoothL := hInduction.1
  have hData := hInduction.2
  obtain ⟨nL, cL, nB, cBL, nK, cKL, lL, lBL, lKL, hcompactL, hfiniteL,
    m_L, b_L, k_L, hm_L, hret_L, hqBLevi, hℓM_L, hb_L, hk_L, hBK_L, hL, ⟨cI, lI, hIinc⟩, hsc_L, hlpc_L⟩ :=
    hData
  let := cL
  let := cBL
  let := cKL
  let := cI
  let := lL
  let := lBL
  let := lKL
  let := lI
  let := hcompactL
  let := hfiniteL
  let : DiscreteTopology ↥(B ⊓ K) := Finite.instDiscreteTopology
  let := hsc_L
  let := hlpc_L
  let : IsClosedImmersion L_alg.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  let : IsAffine (L_alg : Grp (Over S)).X.left := isAffine_of_isAffineHom L_alg.arrow.hom.hom.left
  let : Smooth (L_alg : Grp (Over S)).X.hom := hSmoothL
  intro hφ hφE hφτ κ hκ
  intro H _ _ _ _ _ _ T_H hT_H hSplit_H θ_H B_alg_H B_H hCartan_H
    aH _ _ ΔH eH YH hYH hH hpair hTor K_H affineTor smoothTor factorBorel A_H F_B F_K chartB chartK lieB lieK norm cH m_H ℓH rH
  letI compactK (i : J) : CompactSpace (K_H i) := (factorBorel i).compact
  letI scKer (i : J) : SimplyConnectedSpace (m_H i).ker := (norm i).kernelSimplyConnected
  letI lpKer (i : J) : LocallyPathConnectedSpace (m_H i).ker := (norm i).kernelLocallyPathConnected
  have hBH (i : J) : ContMDiff 𝓘(ℝ, F_B i) (Chart (H i)) ∞ (B_H i).subtype :=
    (norm i).borelSmooth
  have hBHi (i : J) : Function.Injective (homLieHom (B_H i).subtype (hBH i)) :=
    (norm i).borelDifferentialInjective
  have hBHr (i : J) : (homLieHom (B_H i).subtype (hBH i)).toLinearMap.range =
      (aH i).toSubmodule ⊔ ⨆ α : {α : (aH i).root // 0 < α.val (YH i)},
        (rootSpace (aH i) α.val.val).toSubmodule := (norm i).borelTangentImage
  have hm_H (i : J) : Continuous (m_H i) := (norm i).retractionContinuous
  have hret_H (i : J) (z : ↥(B_H i ⊓ K_H i)) :
      m_H i (Subgroup.inclusion inf_le_left z) = z := (norm i).retractionFixesCartan z
  let bH (i : J) : RP (H i) → B_H i := (norm i).borelFactor
  let kH (i : J) : RP (H i) → K_H i := (norm i).compactFactor
  have hbH (i : J) : ContMDiff (Chart (H i)) 𝓘(ℝ, F_B i) ∞ (bH i) := (norm i).borelFactorSmooth
  have hkH (i : J) : ContMDiff (Chart (H i)) 𝓘(ℝ, F_K i) ∞ (kH i) := (norm i).compactFactorSmooth
  have hBK_H (i : J) (g : RP (H i)) :
      (bH i g : RP (H i)) * (kH i g : RP (H i)) = g ∧ m_H i (bH i g) = 1 := (norm i).product g
  let dlog (i : J) := mfderiv 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) (fun b : B_H i ↦ (ℓH i b).toAdd) 1
  have hℓH (i : J) : ContMDiff 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) ∞
      (fun b : B_H i ↦ (ℓH i b).toAdd) := (norm i).logarithmSmooth
  have hBHLog (i : J) (x : GroupLieAlgebra 𝓘(ℝ, F_B i) (B_H i))
      (hx : homLieHom (B_H i).subtype (hBH i) x ∈ aH i) :
      dlog i x = cH i ⟨homLieHom (B_H i).subtype (hBH i) x, hx⟩ :=
    (norm i).logarithmDifferential x hx
  have htrace_H (i : J) (x : GroupLieAlgebra 𝓘(ℝ, F_B i) (B_H i)) :
      (∑ α ∈ rH i, α) (dlog i x) = LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x) :=
    (norm i).logarithmTrace x
  intro Z νV roots₀
  let ψ (i : J) (α : (ΔH i).support) := (factorBorel i).rootLieHom α.val
  let q (i : J) (α : (ΔH i).support) := (factorBorel i).rootHom α.val
  let hψ (i : J) (α : (ΔH i).support) := (factorBorel i).rootLieHomNonzero α.val
  let hψE (i : J) (α : (ΔH i).support) := (factorBorel i).upperRoot α.val
  have hψF (i : J) (α : (ΔH i).support) :
      ψ i α sl2F ∈ rootSpace (aH i) (-α.val.val : Weight ℝ (aH i) (Tangent (H i))) := by
    simpa only [LieModule.Weight.coe_neg] using (factorBorel i).lowerRoot α.val
  let hψτ (i : J) (α : (ΔH i).support) := (factorBorel i).rootInvolution α.val
  let hq (i : J) (α : (ΔH i).support) := (factorBorel i).rootHomSmooth α.val
  let hdq (i : J) (α : (ΔH i).support) := (factorBorel i).rootHomDifferential α.val
  let (i : J) : Finite ↥(B_H i ⊓ K_H i) := by
    rw [← compactCartanIntersection_eq (θ_H i) (B_H i)]
    exact (compactCartanIntersection_finite_and_sq_eq_one (H i) (T_H i) (hT_H i)
      (hSplit_H i) (θ_H i) (B_H i) (hCartan_H i)).1
  let (i : J) : DiscreteTopology ↥(B_H i ⊓ K_H i) := Finite.instDiscreteTopology
  let (i : J) : ConnectedSpace (m_H i).ker := inferInstance
  have hComponents :=
    exists_originalLevi_componentMaps_with_cartan_data G T hT.1 hSplit B hB θ hθ hθi hθC hCartan
      a hneg ν L_alg rfl φ hφ hφE hφτ p hp hdp Δ hdom Y hYsimple hBr ha hL
      H T_H hT_H hSplit_H θ_H (fun i ↦ (factorBorel i).involutionSmooth)
      (fun i ↦ (factorBorel i).inverseInvolutionSmooth) B_H hCartan_H aH ΔH eH YH hYH ψ q hH
      (fun i ↦ (norm i).centerFinite) hpair hψ hψE hψF hψτ hq hdq hTor hBH hBHr m m_H hm hm_H hret
      (fun i y ↦ ⟨⟨bH i y, (hBK_H i y).2⟩, kH i y, (hBK_H i y).1⟩) (fun i ↦ (norm i).center_le_compact)
  obtain ⟨hfin, hrad, hdi, hLrange, jL, u, _, hu, _, huFin, hui, huRange,
    e, he, _, hFactors⟩ := hComponents
  let := hfin
  let : Fintype J := Fintype.ofFinite J
  let := hrad
  let (i : J) : Finite (u i).ker := huFin i
  let f i := L.subtype.comp (u i)
  let hSubgroups i := (hFactors i).1
  have hf (i : J) : ContMDiff (Chart (H i)) (Chart G) ∞ (f i) := hL.comp (hu i)
  have hdiff (i : J) : homLieHom (f i) (hf i) =
      (homLieHom L.subtype hL).comp (homLieHom (u i) (hu i)) :=
    homLieHom_comp (u i) L.subtype (hu i) hL
  have hfi (i : J) : Function.Injective (homLieHom (f i) (hf i)) := by
    rw [hdiff]
    exact hdi.comp (hui i)
  let hBf (i : J) : B_H i ≤ B.comap (f i) := (hSubgroups i).1.symm.le
  have eB : B_H = fun i ↦ B.comap (f i) := funext fun i ↦ (hSubgroups i).1.symm
  have eK : K_H = fun i ↦ K.comap (f i) := funext fun i ↦ (hSubgroups i).2.1.symm
  have hsq : ∀ z : ↥(B ⊓ K), z ^ 2 = 1 := by
    rw [← compactCartanIntersection_eq θ B]
    exact (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ B hCartan).2
  have hcoords (i : J) := by
    let : ConnectedSpace (m_H i).ker := inferInstance
    let : Finite (B_H i ⧸ Subgroup.connectedComponentOfOne (B_H i)) :=
      finite_components_of_finite_character_connected_kernel (m_H i)
    exact originalLeviFactor_logarithm_coordinates_of_cartan_map (f i) (hf i) (hfi i)
      B hB a (aH i) (ΔH i) (fun α ↦ (e ⟨i, α⟩).val.val)
      (hFactors i).2.1.1 (hFactors i).2.1.2 (YH i) c (cH i) ℓ hℓ
      (B_H i) (hBf i) (hBH i) (hBHi i) (ℓH i) (hℓH i) (hBHr i) hBLog (hBHLog i)
  choose d _ _ hcoroot hlog using hcoords
  have haF (i : J) :
      aH i ≤ (a.comap (homLieHom L.subtype hL)).comap (homLieHom (u i) (hu i)) := by
    intro x hx
    change (homLieHom L.subtype hL) ((homLieHom (u i) (hu i)) x) ∈ a
    exact (DFunLike.congr_fun (hdiff i) x) ▸ (hFactors i).2.1.1 hx
  have hCartanL := originalLevi_ambient_compactCartan_and_components G T hT hSplit
    ϑ hϑ θ hreal hc hθ hθi B hCartan a ν hneg ha hL hdi hLrange
  obtain ⟨hML, _, hM_L, hBS⟩ := hCartanL

  let LeviModel := Fin nL → ℝ
  let LeviBorelModel := Fin nB → ℝ
  let LeviCompactModel := Fin nK → ℝ
  let dL := homLieHom L.subtype hL
  let aL := a.comap dL
  have hCartanEquiv := exists_cartanEquiv_imaginaryParameterLevi a ν dL hdi hLrange
  obtain ⟨haL, eL, _⟩ := hCartanEquiv
  let : aL.IsCartanSubalgebra := haL
  let : IsLieAbelian aL := (show Function.Injective eL.toLieHom from eL.injective).isLieAbelian inferInstance
  have haLab (x : TangentV LeviModel L) (hx : x ∈ aL) (y : TangentV LeviModel L) (hy : y ∈ aL) :
      ⁅x, y⁆ = 0 := congrArg Subtype.val (trivial_lie_zero aL aL ⟨x, hx⟩ ⟨y, hy⟩)
  have hCentre :=
    exists_originalLevi_splitCentralCoordinate (E := Model G) (E_L := LeviModel) (E_B := E_B) L B hL hB a c ν θ hθ hneg pos hposi hpos ℓ hℓ
      hdi hLrange hBi (hBr.symm ▸ le_sup_left) hBLog
  obtain ⟨uZ, huZ, huZi, huZd, huZRange, hZAbelian, hZCartan, hBZ, hKZ, hlogZ, _⟩ := hCentre
  let : ChartedSpace LeviBorelModel (B.comap L.subtype) := ‹ChartedSpace LeviBorelModel BL›
  let : LieGroup (ChartV LeviBorelModel) ∞ (B.comap L.subtype) := ‹LieGroup (ChartV LeviBorelModel) ∞ BL›
  have hLogLevi := originalLinearLeviBorel_logarithmic_surjective_and_trace
    B L (ED := LeviBorelModel) hB hL hIinc a Y hY ν c ℓ hℓ hBr hLrange hBLog
  let : ChartedSpace (Fin nB → ℝ) ↥(B.subgroupOf L) := cBL
  let : ChartedSpace (Fin nK → ℝ) ↥(K.subgroupOf L) := cKL
  let : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ ↥(B.subgroupOf L) := lBL
  let : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ ↥(K.subgroupOf L) := lKL
  let : CompactSpace ↥(K.subgroupOf L) := hcompactL
  let : Finite ↥(B.subgroupOf L ⊓ K.subgroupOf L) := hfiniteL
  let mL : B.subgroupOf L →* ↥(B.subgroupOf L ⊓ K.subgroupOf L) := m_L
  let : SimplyConnectedSpace mL.ker := hsc_L
  let : LocallyPathConnectedSpace mL.ker := hlpc_L
  have hAmbient := originalLevi_linear_and_covering_criteria
    (G := RP G) (J := J) (Hreal := fun i ↦ RP (H i)) (V := V) (EndA := EndA)
    (LeviModel := LeviModel) (LeviBorelModel := LeviBorelModel) (LeviCompactModel := LeviCompactModel)
    B L θ u hML (ρ.comp L.subtype) (hρ.comp hL) (hρi.comp L.subtype_injective) jL
  have hDecomposition := hAmbient aL haLab hM_L hBS mL hm_L hret_L b_L k_L hb_L hk_L hBK_L
  have hℓSub := hℓ.comp hqBLevi
  note_checked_application hCentreCriteria := hDecomposition [
    ℓ, roots₀, νV, hℓSub, hLogLevi.1, hLogLevi.2, Z, uZ, huZ, huZi,
    huZd, huZRange, hZAbelian, (hZCartan aL), hBZ, hKZ, hlogZ]
  have hNormalization := hCentreCriteria
    (FactorModel := fun i ↦ Model (H i)) (F_B := F_B) (F_K := F_K) (A_H := A_H)
    B_H K_H eB eK
  have hFactorsLie := hNormalization hu hui huRange aH haF
  have hFactorData := hFactorsLie
    (fun i ↦ (norm i).centerFinite) (fun i ↦ (norm i).center_le_compact) (fun i ↦ (hSubgroups i).2.2.1)
    m_H hm_H hret_H bH kH hbH hkH hBK_H
  have hPair := hFactorData ℓH rH d hlog hℓH (fun i ↦ (norm i).logarithmDifferentialSurjective) htrace_H
  have hCriterion := hPair.1 hsq κ hκ
  refine ⟨nL, cL, lL, m_L, d, hm_L, hret_L, ?_, ?_⟩
  · intro i α
    exact (hcoroot i α).trans (congrArg (fun β : a.root ↦ c (coroot β.val)) (he i α))
  · close_checked_with hCriterion

end Langlands.RealCoveringGroups
