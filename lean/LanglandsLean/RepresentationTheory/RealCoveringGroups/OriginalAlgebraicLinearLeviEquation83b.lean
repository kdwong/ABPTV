import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleFactorBorelNormalization
import Mathlib.RingTheory.PiTensorProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation84
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorGroupHom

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

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth originalComponentIsogenyConnected originalComponentIsogenyAlgebraicGroup
  RealGroupPoints.charts RealGroupPoints.lieGroup RealGroupPoints.hausdorff
  originalComponentIsogenyRegularity RealGroupPoints.topologicalGroup tangentFiniteDimensional
  realVectorGroupChartedSpace realVectorGroupLieGroup openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance algebraicLinearLeviEquation83b_isAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 48000000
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
  obtain ⟨hSmoothL, hData⟩ := exists_originalLevi_inducing_data_at_exponential
    G B_alg T hB_alg hT.1 hSplit j hj ϑ hϑ θ hreal hθ a ν Δ hdom Y hYsimple ha
    hCartan (hneg I) (EB := E_B) (EK := E_K) (A := V) hB hK hBr m hm hret ℓ hℓM b k hb hk hBK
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
  obtain ⟨hfin, hrad, hdi, hLrange, jL, u, _, hu, _, huFin, hui, huRange,
    e, he, _, hFactors⟩ :=
    exists_originalLevi_componentMaps_with_cartan_data G T hT.1 hSplit B hB θ hθ hθi hθC hCartan
      a hneg ν L_alg rfl φ hφ hφE hφτ p hp hdp Δ hdom Y hYsimple hBr ha hL
      H T_H hT_H hSplit_H θ_H (fun i ↦ (factorBorel i).involutionSmooth)
      (fun i ↦ (factorBorel i).inverseInvolutionSmooth) B_H hCartan_H aH ΔH eH YH hYH ψ q hH
      (fun i ↦ (norm i).centerFinite) hpair hψ hψE hψF hψτ hq hdq hTor hBH hBHr m m_H hm hm_H hret
      (fun i y ↦ ⟨⟨bH i y, (hBK_H i y).2⟩, kH i y, (hBK_H i y).1⟩) (fun i ↦ (norm i).center_le_compact)
  let := hfin
  let : Fintype J := Fintype.ofFinite J
  let := hrad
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
  let hKf (i : J) : K_H i ≤ K.comap (f i) := (hSubgroups i).2.1.symm.le
  have hsq : ∀ z : ↥(B ⊓ K), z ^ 2 = 1 := by
    rw [← compactCartanIntersection_eq θ B]
    exact (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ B hCartan).2
  have hℓM_H (i : J) (z : ↥(B_H i ⊓ K_H i)) :
      ℓH i (Subgroup.inclusion inf_le_left z) = 1 :=
    DFunLike.congr_fun (vectorCharacter_eq_one_of_finite ((ℓH i).comp
      (Subgroup.inclusion (show B_H i ⊓ K_H i ≤ B_H i from inf_le_left)))) z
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
  obtain ⟨_, _, hM₀, hBS⟩ := originalLevi_ambient_compactCartan_and_components G T hT hSplit
    ϑ hϑ θ hreal hc hθ hθi B hCartan a ν hneg ha hL hdi hLrange
  let κ₀ := κ.comp (L.subtype.subgroupComap K)
  let δ₀ := κ₀.comp (Subgroup.inclusion (show BL ⊓ KL ≤ KL from inf_le_right))
  let ℓ₀ := ℓ.comp (L.subtype.subgroupComap B)
  let leviTest : Prop :=
    normalizedPrincipalSeriesUnitarizable (F := Fin nL → ℝ) BL KL m_L ℓ₀ δ₀ roots₀ νV κ₀
  have hunitSpherical : leviTest ↔ (∀ x : Z, (νV (x : V)).re = 0) ∧
      ∀ i, SphericalPrincipalSeriesUnitarizable (F := Model (H i))
        (B_H i) (K_H i) (m_H i) (ℓH i) (rH i) (νV.comp (d i).toLinearMap) := by
    let LeviModel := Fin nL → ℝ
    let LeviBorelModel := Fin nB → ℝ
    let LeviCompactModel := Fin nK → ℝ
    let factorBorelMap (i : J) : B_H i →* B :=
      ((f i).subgroupComap B).comp (Subgroup.inclusion (hBf i))
    obtain ⟨_, htrace₀⟩ := originalLinearLeviBorel_logarithmic_surjective_and_trace
      (ED := LeviBorelModel) B L hB hL hIinc a Y hY ν c ℓ hℓ hBr hLrange hBLog
    let qB := L.subtype.subgroupComap B
    let aL := a.comap (homLieHom L.subtype hL)
    obtain ⟨hCartanL, eL, _⟩ := exists_cartanEquiv_imaginaryParameterLevi a ν
      (homLieHom L.subtype hL) hdi hLrange
    let : aL.IsCartanSubalgebra := hCartanL
    let : IsLieAbelian aL := (show Function.Injective eL.toLieHom from eL.injective).isLieAbelian inferInstance
    have hLab (x : TangentV LeviModel L) (hx : x ∈ aL) (y : TangentV LeviModel L) (hy : y ∈ aL) :
        ⁅x, y⁆ = 0 := congrArg Subtype.val (trivial_lie_zero aL aL ⟨x, hx⟩ ⟨y, hy⟩)
    let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
    let : IsTopologicalGroup (Multiplicative Z) := topologicalGroup_of_lieGroup (ChartV Z) ∞
    let : IsAddTorsionFree Z := IsAddTorsionFree.of_isTorsionFree ℝ Z
    obtain ⟨zL, hzL, hzLi, hzLd, hzLr, hZAbelian, hZCartan, hBZ, hKZ, hlogZ, _⟩ :=
      exists_originalLevi_splitCentralCoordinate L B hL hB a c ν θ hθ hneg pos hposi hpos
        ℓ hℓ hdi hLrange hBi (hBr.symm ▸ le_sup_left) hBLog
    let C := Multiplicative Z
    let B_Z : Subgroup C := ⊤
    let K_Z : Subgroup C := ⊥
    let : Fact (IsOpen (B_Z : Set C)) := ⟨isOpen_univ⟩
    letI cBZ : ChartedSpace Z B_Z := openSubgroupChartedSpace B_Z
    let lBZ : LieGroup (ChartV Z) ∞ B_Z := openSubgroupLieGroup (ChartV Z) B_Z
    let cKZ : ChartedSpace (Fin 0 → ℝ) K_Z := ChartedSpace.ofDiscreteTopology
    obtain ⟨lKZ, hcmpZ, hfinZ, hmZ, hretZ, hbZ, hkZ, hBK_Z, hℓZ, hℓMZ, hsurjZ, htraceZ, hscZ, _⟩ :=
      splitCentralVectorGroup_inducingData Z B_Z K_Z rfl rfl
    let H_F (j : Option J) := j.elim (β := Type) C (fun i ↦ RP (H i))
    let E_F (j : Option J) := j.elim (β := Type) Z (fun i ↦ Model (H i))
    let J_F (j : Option J) := j.elim (β := Type) Z F_B
    let W_F (j : Option J) := j.elim (β := Type) (Fin 0 → ℝ) F_K
    let A_F (j : Option J) := j.elim (β := Type) Z A_H
    letI groupHF (j : Option J) : Group (H_F j) := by cases j <;> dsimp [H_F] <;> infer_instance
    let (j : Option J) : TopologicalSpace (H_F j) := by cases j <;> dsimp [H_F] <;> infer_instance
    let (j : Option J) : IsTopologicalGroup (H_F j) := by cases j <;> dsimp [H_F] <;> infer_instance
    let (j : Option J) : T2Space (H_F j) := by cases j <;> dsimp [H_F] <;> infer_instance
    let (j : Option J) : NormedAddCommGroup (E_F j) := by cases j <;> dsimp [E_F] <;> infer_instance
    let (j : Option J) : NormedSpace ℝ (E_F j) := by cases j <;> dsimp [E_F] <;> infer_instance
    let (j : Option J) : CompleteSpace (E_F j) := by cases j <;> dsimp [E_F] <;> infer_instance
    let (j : Option J) : FiniteDimensional ℝ (E_F j) := by cases j <;> dsimp [E_F] <;> infer_instance
    letI chartHF (j : Option J) : ChartedSpace (E_F j) (H_F j) :=
      Option.rec (realVectorGroupChartedSpace Z) (fun i ↦ RealGroupPoints.charts (H i)) j
    letI lieHF (j : Option J) : LieGroup (ChartV (E_F j)) ∞ (H_F j) :=
      Option.rec (realVectorGroupLieGroup Z) (fun i ↦ RealGroupPoints.lieGroup (H i)) j
    letI lieHFMin (j : Option J) :=
      @LieGroup.of_le ℝ _ (E_F j) _ (E_F j) _ _ (ChartV (E_F j)) (H_F j) _ (chartHF j) (groupHF j)
        (minSmoothness ℝ 3) ∞ ENat.LEInfty.minSmoothness_le_infty (lieHF j)
    let (j : Option J) : ConnectedSpace (H_F j) :=
      Option.rec (inferInstanceAs (ConnectedSpace Z)) (fun i ↦ inferInstanceAs (ConnectedSpace (RP (H i)))) j
    let : IsLieAbelian (TangentV Z C) := hZAbelian
    letI ringHF (i : Option J) := @instLieRingGroupLieAlgebra ℝ _ (E_F i) _ (E_F i) _ _
      (ChartV (E_F i)) (H_F i) _ (chartHF i) (groupHF i) (lieHFMin i) _
    letI algebraHF (i : Option J) := @instLieAlgebraGroupLieAlgebra ℝ _ (E_F i) _ (E_F i) _ _
      (ChartV (E_F i)) (H_F i) _ (chartHF i) (groupHF i) (lieHFMin i) _
    let a_F (i : Option J) : @LieSubalgebra ℝ (TangentV (E_F i) (H_F i)) _ (ringHF i) (algebraHF i) := by
      cases i with | none => exact ⊤ | some j => exact aH j
    let (i : Option J) :
        @LieSubalgebra.IsCartanSubalgebra ℝ (TangentV (E_F i) (H_F i)) _ (ringHF i) (algebraHF i) (a_F i) := by
      cases i with
      | none => exact inferInstanceAs ((⊤ : LieSubalgebra ℝ (TangentV Z C)).IsCartanSubalgebra)
      | some i => exact inferInstanceAs ((aH i).IsCartanSubalgebra)
    let g_F (i : Option J) : @MonoidHom (H_F i) L (groupHF i).toMulOneClass.toMulOne _ := by
      cases i with | none => exact zL | some j => exact u j
    have hg_F (i : Option J) : ContMDiff (ChartV (E_F i)) (ChartV LeviModel) ∞ (g_F i) := by
      cases i with | none => exact hzL | some j => exact hu j
    let dg_F (i : Option J) :=
      @homLieHom (E_F i) _ _ _ (E_F i) _ (ChartV (E_F i)) (H_F i) (groupHF i) _ (chartHF i) (lieHF i)
        LeviModel _ _ _ LeviModel _ (ChartV LeviModel) L _ _ _ _ (g_F i) (hg_F i)
    have hgi_F (i : Option J) : Function.Injective (dg_F i) := by
      cases i with | none => exact hzLd | some j => exact hui j
    have ha_F (i : Option J) : a_F i ≤ @LieSubalgebra.comap ℝ _ _ (ringHF i) (algebraHF i) _ _ _ (dg_F i) aL := by
      cases i with | none => exact fun X _ ↦ hZCartan aL X | some j => exact haF j
    have hRange (i : Option J) : @LinearMap.range ℝ ℝ _ _ _ _ _ _ (algebraHF i).toModule _ _ _
        (@LieHom.toLinearMap ℝ _ _ _ (ringHF i) (algebraHF i) _ _ (dg_F i)) =
        i.elim (center ℝ (TangentV LeviModel L)).toSubmodule
          (fun k ↦ (jL k).val.toSubmodule.map (derivedSeries ℝ (TangentV LeviModel L) 1).incl.toLinearMap) := by
      cases i with | none => exact hzLr | some j => exact huRange j
    let (j : Option J) : NormedAddCommGroup (J_F j) := by cases j <;> dsimp [J_F] <;> infer_instance
    let (j : Option J) : NormedSpace ℝ (J_F j) := by cases j <;> dsimp [J_F] <;> infer_instance
    let (j : Option J) : FiniteDimensional ℝ (J_F j) := by cases j <;> dsimp [J_F] <;> infer_instance
    let (j : Option J) : NormedAddCommGroup (W_F j) := by cases j <;> dsimp [W_F] <;> infer_instance
    let (j : Option J) : NormedSpace ℝ (W_F j) := by cases j <;> dsimp [W_F] <;> infer_instance
    let (j : Option J) : FiniteDimensional ℝ (W_F j) := by cases j <;> dsimp [W_F] <;> infer_instance
    let (j : Option J) : NormedAddCommGroup (A_F j) := by cases j <;> dsimp [A_F] <;> infer_instance
    let (j : Option J) : NormedSpace ℝ (A_F j) := by cases j <;> dsimp [A_F] <;> infer_instance
    let (j : Option J) : FiniteDimensional ℝ (A_F j) := by cases j <;> dsimp [A_F] <;> infer_instance
    let B_F (j : Option J) : Subgroup (H_F j) := Option.casesOn j B_Z B_H
    let K_F (j : Option J) : Subgroup (H_F j) := Option.casesOn j K_Z K_H
    letI groupB (j : Option J) : Group ↥(B_F j) := (B_F j).toGroup
    letI groupK (j : Option J) : Group ↥(K_F j) := (K_F j).toGroup
    letI groupM (j : Option J) : Group ↥(B_F j ⊓ K_F j) := (B_F j ⊓ K_F j).toGroup
    letI chartBF (j : Option J) : ChartedSpace (J_F j) ↥(B_F j) := by
      cases j with | none => exact cBZ | some i => exact chartB i
    letI chartKF (j : Option J) : ChartedSpace (W_F j) ↥(K_F j) := by
      cases j with | none => exact cKZ | some i => exact chartK i
    letI lieBF (j : Option J) : @LieGroup ℝ _ (J_F j) _ (J_F j) _ _
        (ChartV (J_F j)) ∞ ↥(B_F j) (groupB j) _ (chartBF j) := by
      cases j with | none => exact lBZ | some i => exact lieB i
    let (j : Option J) : CompleteSpace (J_F j) := FiniteDimensional.complete ℝ _
    letI lieBFMin (j : Option J) :=
      @LieGroup.of_le ℝ _ (J_F j) _ (J_F j) _ _ (ChartV (J_F j)) ↥(B_F j) _ (chartBF j) (groupB j)
        (minSmoothness ℝ 3) ∞ ENat.LEInfty.minSmoothness_le_infty (lieBF j)
    let (j : Option J) : @LieGroup ℝ _ (W_F j) _ (W_F j) _ _
        (ChartV (W_F j)) ∞ ↥(K_F j) (groupK j) _ (chartKF j) := by
      cases j with | none => exact lKZ | some i => exact lieK i
    let (j : Option J) : CompactSpace ↥(K_F j) := by
      cases j with | none => exact hcmpZ | some i => exact compactK i
    let (j : Option J) : Finite ↥(B_F j ⊓ K_F j) := by
      cases j with | none => exact hfinZ | some i => exact inferInstanceAs (Finite ↥(B_H i ⊓ K_H i))
    let m_F (j : Option J) : @MonoidHom ↥(B_F j) ↥(B_F j ⊓ K_F j)
        (groupB j).toMulOneClass.toMulOne (groupM j).toMulOneClass.toMulOne := by
      cases j with | none => exact 1 | some i => exact m_H i
    let b_F (j : Option J) : H_F j → ↥(B_F j) := by
      cases j with | none => exact fun x ↦ ⟨x, Subgroup.mem_top x⟩ | some i => exact bH i
    let k_F (j : Option J) : H_F j → ↥(K_F j) := by
      cases j with | none => exact fun _ ↦ 1 | some i => exact kH i
    let ℓ_F (j : Option J) : @MonoidHom ↥(B_F j) (Multiplicative (A_F j))
        (groupB j).toMulOneClass.toMulOne _ := by
      cases j with | none => exact B_Z.subtype | some i => exact ℓH i
    let r_F : ∀ (j : Option J), Finset (A_F j →ₗ[ℝ] ℝ) :=
      Option.rec (∅ : Finset (Z →ₗ[ℝ] ℝ)) rH
    let c_F : ∀ (j : Option J), A_F j →L[ℝ] V :=
      Option.rec Z.subtypeL d
    have hm_F : ∀ (j : Option J), Continuous (m_F j) :=
      Option.rec hmZ hm_H
    have hret_F : ∀ (j : Option J) (x : ↥(B_F j ⊓ K_F j)), m_F j (Subgroup.inclusion inf_le_left x) = x :=
      Option.rec hretZ hret_H
    have hb_F (j : Option J) : @ContMDiff ℝ _ (E_F j) _ _ (E_F j) _ (ChartV (E_F j))
        (H_F j) _ _ (J_F j) _ _ (J_F j) _ (ChartV (J_F j)) ↥(B_F j) _ (chartBF j) ∞ (b_F j) := by
      cases j with | none => exact hbZ | some i => exact hbH i
    have hk_F (j : Option J) : @ContMDiff ℝ _ (E_F j) _ _ (E_F j) _ (ChartV (E_F j))
        (H_F j) _ _ (W_F j) _ _ (W_F j) _ (ChartV (W_F j)) ↥(K_F j) _ (chartKF j) ∞ (k_F j) := by
      cases j with | none => exact hkZ | some i => exact hkH i
    have hBK_F : ∀ (j : Option J) (x : H_F j),
        (b_F j x : H_F j) * (k_F j x : H_F j) = x ∧ m_F j (b_F j x) = 1 :=
      Option.rec hBK_Z hBK_H
    have hℓ_F (j : Option J) : @ContMDiff ℝ _ (J_F j) _ _ (J_F j) _ (ChartV (J_F j)) ↥(B_F j) _ (chartBF j)
        (A_F j) _ _ (A_F j) _ (ChartV (A_F j)) (A_F j) _ _ ∞ (fun x ↦ (ℓ_F j x).toAdd) := by
      cases j with | none => exact hℓZ | some i => exact hℓH i
    have hℓM_F : ∀ (j : Option J) (z : ↥(B_F j ⊓ K_F j)), ℓ_F j (Subgroup.inclusion inf_le_left z) = 1 :=
      Option.rec (DFunLike.congr_fun hℓMZ) hℓM_H
    let M_F (j : Option J) :=
      @mfderiv ℝ _ (J_F j) _ _ (J_F j) _ (ChartV (J_F j)) ↥(B_F j) _ (chartBF j)
        (A_F j) _ _ (A_F j) _ (ChartV (A_F j)) (A_F j) _ _ (fun x ↦ (ℓ_F j x).toAdd) (groupB j).toOne.one
    have hsurj_F (j : Option J) : Function.Surjective (M_F j) := by
      cases j with | none => exact hsurjZ | some i => exact (norm i).logarithmDifferentialSurjective
    have htrace_F (j : Option J)
        (X : @GroupLieAlgebra ℝ _ (J_F j) _ (J_F j) _ _ (ChartV (J_F j)) ↥(B_F j) _ (chartBF j) (groupB j)) :
        (∑ α ∈ r_F j, α) (M_F j X) = LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) := by
      cases j with
      | none => simpa only [r_F, Finset.sum_empty, LinearMap.zero_apply] using! (htraceZ X).symm
      | some i => exact htrace_H i X
    let (i : Option J) : ConnectedSpace ↥(@MonoidHom.ker ↥(B_F i) (groupB i)
        ↥(B_F i ⊓ K_F i) (groupM i).toMulOneClass (m_F i)) := by
      cases i with
      | none =>
        let : SimplyConnectedSpace (m_F none).ker := hscZ
        infer_instance
      | some j => exact inferInstanceAs (ConnectedSpace (m_H j).ker)
    have hB_F : ∀ i, B_F i ≤ BL.comap (g_F i) :=
      Option.rec hBZ.ge hBf
    have hK_F : ∀ i, K_F i ≤ KL.comap (g_F i) :=
      Option.rec hKZ.ge hKf
    have hCenterFin : ∀ i ≠ none, Finite (Subgroup.center (H_F i)) :=
      Option.rec (fun h ↦ (h rfl).elim) (fun i _ ↦ (norm i).centerFinite)
    have hCenter : ∀ i ≠ none, Subgroup.center (H_F i) ≤ K_F i :=
      Option.rec (fun h ↦ (h rfl).elim) (fun i _ ↦ (norm i).center_le_compact)
    have hCartan (i : Option J) : B_F i ⊓ K_F i =
        Subgroup.centralizer (@exponentialSubgroup (E_F i) (E_F i) (H_F i) _ _ _ _ (ChartV (E_F i))
          (groupHF i) _ (chartHF i) (lieHF i) _ _
          (@LieSubalgebra.toSubmodule ℝ (TangentV (E_F i) (H_F i)) _ (ringHF i) (algebraHF i) (a_F i)) :
          Set (H_F i)) ⊓ K_F i := by
      cases i with
      | none => exact (inf_bot_eq B_Z).trans (inf_bot_eq _).symm
      | some i => exact (hSubgroups i).2.2.1
    let : IsMulTorsionFree (H_F none) := inferInstanceAs (IsMulTorsionFree C)
    let : DiscreteTopology ↥(BL ⊓ KL) := Finite.instDiscreteTopology
    obtain ⟨comm, q, hq, hOpen, hqs, hqcover, _, _, _, hqB, hqK⟩ :=
      exists_levi_product_of_base_simpleIdeals (E' := E_F) (G' := H_F)
        (ρ.comp L.subtype) (hρ.comp hL) (hρi.comp L.subtype_injective)
        jL g_F hg_F hzLi hCenterFin BL KL m_L hm_L hret_L B_F K_F
        m_F b_F k_F hBK_F hB_F hK_F hCenter aL a_F hLab hgi_F hRange ha_F hCartan hM₀
    let L₀ := Subgroup.connectedComponentOfOne L
    let : Fact (IsOpen (L₀ : Set L)) := ⟨hOpen⟩
    let p_B := factorProductSubgroupMap L₀ BL q B_F hqB
    have hcoord (i : Option J) (x : B_F i) :
        (p_B (Pi.mulSingle i x) : L) = g_F i (x : H_F i) :=
      (factorProductSubgroupMap_mulSingle_coe_of_coordinate L₀ BL q B_F hqB i x).trans
        ((DFunLike.congr_fun hq (Pi.mulSingle i (x : H_F i))).trans
          (MonoidHom.noncommPiCoprod_mulSingle g_F (hcomm := comm) i x))
    have hlog_F (i : Option J) (x : B_F i) :
        (ℓ₀ (p_B (Pi.mulSingle i x))).toAdd = c_F i (ℓ_F i x).toAdd := by
      cases i with
      | none =>
        let z : Multiplicative Z := x.val
        have hz : z ∈ B.comap (L.subtype.comp zL) := hBZ.symm ▸ Subgroup.mem_top z
        have he : qB (p_B (Pi.mulSingle none x)) = (L.subtype.comp zL).subgroupComap B ⟨z, hz⟩ :=
          Subtype.ext (congrArg (fun y : L ↦ (y : RP G)) (hcoord none x))
        exact (congrArg (fun y : B ↦ (ℓ y).toAdd) he).trans (hlogZ ⟨z, hz⟩)
      | some i =>
        have he : qB (p_B (Pi.mulSingle (some i) x)) = factorBorelMap i x :=
          Subtype.ext (congrArg (fun y : L ↦ (y : RP G)) (hcoord (some i) x))
        exact (congrArg (fun y : B ↦ (ℓ y).toAdd) he).trans (hlog i x).symm
    have hlogSmooth : ContMDiff (ChartV LeviBorelModel) (ChartV V) ∞ (fun x : BL ↦ (ℓ₀ x).toAdd) :=
      hℓ.comp hqBLevi
    have hlogTrivial : ℓ₀.comp (Subgroup.inclusion (show BL ⊓ KL ≤ BL from inf_le_left)) = 1 :=
      MonoidHom.ext hℓM_L
    have hfactorization (i : Option J) (x : H_F i) :
        (b_F i x : H_F i) * (k_F i x : H_F i) = x := (hBK_F i x).1
    have hCartanLog (i : Option J) :
        (ℓ_F i).comp (Subgroup.inclusion (show B_F i ⊓ K_F i ≤ B_F i from inf_le_left)) = 1 :=
      MonoidHom.ext (hℓM_F i)
    have hU : leviTest ↔ ∀ i : Option J, SphericalPrincipalSeriesUnitarizable (F := E_F i)
        (B_F i) (K_F i) (m_F i) (ℓ_F i) (r_F i) (νV.comp (c_F i).toLinearMap) := by
      let δ i := Representation.trivial ℂ ↥(B_F i ⊓ K_F i) ℂ
      let μ i := Representation.trivial ℂ (K_F i) ℂ
      let P i := normalizedPrincipalSeries (ChartV (E_F i)) (B_F i) (K_F i)
        (m_F i) (ℓ_F i) (δ i) (r_F i) (νV.comp (c_F i).toLinearMap)
      let : ∀ i, AddCommGroup (P i).toSubmodule :=
        fun i ↦ Submodule.addCommGroup («R» := ℂ) (P i).toSubmodule
      have hKi : ContMDiff (ChartV LeviCompactModel) (ChartV LeviModel) ∞ KL.subtype :=
        TauCeti.Lie.contMDiff_of_continuous_monoidHom KL.subtype continuous_subtype_val
      let hOpen := (inferInstance : Fact (IsOpen (L₀ : Set L))).out
      let hlocB := isLocalHomeomorph_factorProductSubgroupMap L₀ BL q B_F hqB hOpen hqcover
      let := localHomeomorphPullbackChartedSpace (V := LeviBorelModel) hlocB
      let := localHomeomorphPullback_lieGroup (V := LeviBorelModel) p_B hlocB
      obtain ⟨hdB, hprojB, hincB, _, _⟩ := covering_product_subgroup_smooth_factor_maps
        (E := LeviModel) (ED := LeviBorelModel) (E' := E_F) (ED' := J_F) L₀ BL q hqcover B_F hqB b_F hb_F
      have hroots := positiveRootSum_restrict_of_product_covering_logarithmic_traces
        p_B hdB hprojB hincB (fun b ↦ (ℓ₀ b).toAdd) (fun i b ↦ (ℓ_F i b).toAdd)
        hlogSmooth hℓ_F c_F hlog_F roots₀ r_F hsurj_F htrace₀ htrace_F
      have hsum (b : ∀ i, B_F i) : (ℓ₀ (p_B b)).toAdd = ∑ i, c_F i (ℓ_F i (b i)).toAdd :=
        (vectorCharacter_pi_toAdd (ℓ₀.comp p_B) b).trans
          (Finset.sum_congr rfl fun i _ ↦ hlog_F i (b i))
      have hχ := linearLevi_sphericalRestriction_and_complementarySeries_eq
        B K L hsq κ hκ hBS m_L hm_L hret_L ℓ₀ hlogSmooth b_L k_L hb_L hk_L (fun l ↦ (hBK_L l).1) roots₀
      refine ((Set.ext_iff.mp hχ.2) νV).trans ?_
      let M i := B_F i ⊓ K_F i
      have hM (i : (Option J)) : M i = B_F i ⊓ K_F i := rfl
      let dF₀ i := (c_F i).toLinearMap
      let δs := Representation.trivial ℂ ↥(BL ⊓ KL) ℂ
      let κs := Representation.trivial ℂ KL ℂ
      let σ₀ := normalizedInducingRepresentation m_L ℓ₀ δs roots₀ νV
      let σ i := normalizedInducingRepresentation (m_F i) (ℓ_F i) (δ i) (r_F i) (νV.comp (dF₀ i))
      let dF i := normalizedPrincipalSeriesLieAction (ChartV (E_F i)) (B_F i) (K_F i)
        (m_F i) (ℓ_F i) (δ i) (r_F i) (νV.comp (dF₀ i))
      let : IsIrreducible δs := trivialComplexRepresentation_irreducible
      let : IsIrreducible κs := trivialComplexRepresentation_irreducible
      let (i : (Option J)) : IsIrreducible (δ i) := trivialComplexRepresentation_irreducible
      have hκs : IsSmoothFiniteRepresentation (I := ChartV LeviCompactModel) inferInstance κs :=
        trivialComplexRepresentation_smooth
      obtain ⟨_, _, hmult, hDs⟩ := normalizedPrincipalSeries_properties_of_cartan_retraction
        BL KL (BL ⊓ KL) rfl m_L ℓ₀ hm_L hlogSmooth hret_L hlogTrivial b_L k_L (fun l ↦ (hBK_L l).1) hb_L hk_L
        δs κs (fun v ↦ contMDiff_const (c := v)) rfl roots₀ νV
      obtain ⟨O, _, hO⟩ := exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
        BL KL (BL ⊓ KL) rfl m_L ℓ₀ hm_L hlogSmooth hret_L hlogTrivial b_L k_L (fun l ↦ (hBK_L l).1) hb_L hk_L
        δs κs hκs rfl roots₀ νV
      have hF (i : (Option J)) : HasDistinguishedJointTypeSubquotient (μ i) (P i).toRepresentation (dF i) := by
        have hμi : ∀ v : ℂ, ContMDiff (ChartV (W_F i)) (ChartV ℂ) ∞ (fun g ↦ μ i g v) :=
          fun v ↦ contMDiff_const (c := v)
        exact (normalizedPrincipalSeries_properties_of_cartan_retraction
          (B_F i) (K_F i) (M i) (hM i) (m_F i) (ℓ_F i) (hm_F i) (hℓ_F i) (hret_F i) (hCartanLog i)
          (b_F i) (k_F i) (hfactorization i) (hb_F i) (hk_F i) (δ i) (μ i) hμi rfl
          (r_F i) (νV.comp (dF₀ i))).2.2.2
      let hlocK := isLocalHomeomorph_factorProductSubgroupMap L₀ KL q K_F hqK hOpen hqcover
      let := localHomeomorphPullbackChartedSpace (V := LeviCompactModel) hlocK
      let τ : Representation ℂ (∀ i, B_F i) ℂ := σ₀.comp p_B
      let μₚ := Representation.trivial ℂ (∀ i, K_F i) ℂ
      let scalarTensor := (PiTensorProduct.constantBaseRingEquiv (Option J) ℂ).toLinearEquiv
      let scalarEquiv {G : Option J → Type*} [∀ i, Group (G i)] :
          Representation.Equiv
            (externalPiTensorProduct (fun i ↦ Representation.trivial ℂ (G i) ℂ))
            (Representation.trivial ℂ (∀ i, G i) ℂ) :=
        Representation.Equiv.mk scalarTensor (fun g ↦ by
          apply PiTensorProduct.ext
          apply MultilinearMap.ext
          intro x
          change scalarTensor (PiTensorProduct.map (fun i ↦ Representation.trivial ℂ (G i) ℂ (g i))
            (PiTensorProduct.tprod ℂ x)) = scalarTensor (PiTensorProduct.tprod ℂ x)
          rw [PiTensorProduct.map_tprod]
          rfl)
      let eμ : Representation.Equiv (externalPiTensorProduct μ) μₚ := scalarEquiv
      let q₁ : (∀ i, M i) →* ↥(BL ⊓ KL) := 1
      let eδ : Representation.Equiv (externalPiTensorProduct δ) (δs.comp q₁) := scalarEquiv
      obtain ⟨u, _, hu, _, _⟩ := exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
        (1 : BL →* ↥(BL ⊓ KL)) (fun i ↦ (1 : B_F i →* M i)) ℓ₀ ℓ_F δs δ roots₀ r_F νV p_B
        q₁ dF₀ (fun _ ↦ rfl) hsum hroots eδ.toIntertwiningMap eδ.symm.toIntertwiningMap eδ.symm_apply_apply
      let a : Representation.Equiv (externalPiTensorProduct σ) τ :=
        Representation.Equiv.mk scalarTensor (fun g ↦ by
          change eδ.toIntertwiningMap.toLinearMap.comp (externalPiTensorProduct σ g) =
            (τ g).comp eδ.toIntertwiningMap.toLinearMap
          rw [← hu]
          exact u.isIntertwining' g)
      have hpBs : ContMDiff (ChartV LeviBorelModel) (ChartV LeviBorelModel) ∞ p_B :=
        (localHomeomorphPullback_isLocalDiffeomorph hlocB).contMDiff
      have hτs : IsSmoothFiniteRepresentation (I := ChartV LeviBorelModel) inferInstance τ := by
        apply (isSmoothFiniteRepresentation_iff_contMDiff _ τ
          (LinearEquiv.refl ℂ ℂ)).mpr
        intro v
        exact (contMDiff_normalizedInducingRepresentation (ChartV LeviBorelModel)
          m_L ℓ₀ δs roots₀ νV hm_L hlogSmooth v).comp hpBs
      have hμₚ : IsSmoothFiniteRepresentation (I := ChartV LeviCompactModel) inferInstance μₚ :=
        trivialComplexRepresentation_smooth
      let mB := MonoidHom.piMap (fun i ↦ Subgroup.inclusion ((hM i).le.trans inf_le_left))
      let mK := MonoidHom.piMap (fun i ↦ Subgroup.inclusion ((hM i).le.trans inf_le_right))
      obtain ⟨hI, hCartanB, _⟩ := exists_factorProductCartanMap L₀ BL KL q B_F K_F M hM hqB hqK
      let qCartan := factorProductSubgroupMap L₀ (BL ⊓ KL) q M hI
      have hCartanMap : p_B.comp mB = (Subgroup.inclusion inf_le_left).comp qCartan := hCartanB.symm
      have hlogM : ℓ₀.comp (p_B.comp mB) = 1 := by
        rw [hCartanMap, ← MonoidHom.comp_assoc, hlogTrivial]
        rfl
      have hC : τ.comp mB = μₚ.comp mK :=
        (normalizedInducingRepresentation_comp m_L ℓ₀ δs roots₀ νV (p_B.comp mB) hlogM).trans rfl
      let : IsIrreducible (μₚ.comp mK) := trivialComplexRepresentation_irreducible
      exact isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
        BL KL L₀ hKi hBS q hqs hqcover B_F K_F M hM hqB hqK b_F k_F hfactorization hb_F hk_F
        σ₀ κs hκs σ μ τ a μₚ eμ (IntertwiningMap.id τ) (IntertwiningMap.id τ)
        (IntertwiningMap.id μₚ) O hτs hμₚ hC (fun _ ↦ rfl) (fun _ _ h ↦ h) rfl hO hDs hmult hF
    have hUZ := (splitCentralVectorGroup_normalizedPrincipalSeries_distinguished_and_unitarity_iff
      Z B_Z K_Z rfl rfl (m_F none) νV).2
    refine hU.trans ⟨fun h ↦ ⟨hUZ.mp (h none), fun i ↦ h (some i)⟩, ?_⟩
    rintro ⟨hz, h⟩ i
    cases i with | none => exact hUZ.mpr hz | some i => exact h i
  refine ⟨nL, cL, lL, m_L, d, hm_L, hret_L, ?_, hunitSpherical⟩
  intro i α
  exact (hcoroot i α).trans (congrArg (fun β : a.root ↦ c (coroot β.val)) (he i α))

end Langlands.RealCoveringGroups
