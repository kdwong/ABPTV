import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviComparisonApplications
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitBorelCoverRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviProductCriteria
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction

/-! # Equation (8.2)(b) on the original algebraic Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData Langlands.Tori
open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule RealCoveringGroup Representation
open scoped CategoryTheory.MonObj Classical ContDiff DirectSum Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ (Grp.X G))
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)
local notation "VectorChart" E:arg => 𝓘(ℝ, E)
local notation "TangentOf" E:arg G:arg => GroupLieAlgebra (VectorChart E) G
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

open scoped RealGroupPoints
attribute [local instance] originalComponentIsogenyConnected originalComponentIsogenyRegularity RealGroupPoints.topologicalGroup tangentFiniteDimensional
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup

attribute [local instance] originalCompactComponentsAlgClosure

set_option allowUnsafeReducibility true in
attribute [local irreducible] OriginalLeviEquation82b

set_option backward.isDefEq.respectTransparency false in
set_option backward.inferInstanceAs.wrap false in
set_option maxHeartbeats 24000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Equation (8.2)(b) on the original Levi of a dominant imaginary
parameter, with the original normalized families on the ambient group
and on the prescribed algebraically simply connected simple groups.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalAlgebraicLevi_covering_unitarity
    {E_B E_K E_T V U X EndA : Type}
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [CompleteSpace E_B] [FiniteDimensional ℝ E_B]
    [NormedAddCommGroup E_K] [NormedSpace ℝ E_K] [FiniteDimensional ℝ E_K]
    [NormedAddCommGroup E_T] [NormedSpace ℝ E_T] [CompleteSpace E_T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedRing EndA] [NormedAlgebra ℝ EndA] [CompleteSpace EndA]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [ConnectedSpace X]
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)] [IsSimple ℝ (Tangent G)]
    (C : AlgebraicDoubleCover (RP G) X) (hC : IsTopologicalDoubleCover C)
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
    (hpos : ∀ v : V, pos (Multiplicative.ofAdd v) = lieGroupExp (I := Chart G) (c.symm v : Tangent G)) :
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
      [ChartedSpace E_T A] [LieGroup 𝓘(ℝ, E_T) ∞ A]
      {E_KC : Type} [NormedAddCommGroup E_KC] [NormedSpace ℝ E_KC] [FiniteDimensional ℝ E_KC]
      [ChartedSpace E_KC (C.preimage K)] [LieGroup 𝓘(ℝ, E_KC) ∞ (C.preimage K)]
      [CompactSpace (C.preimage K)]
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
    ∀ (ξ : a.root → ℝ → C.preimage K)
      (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, E_KC)) (IA := 𝓘(ℝ, E_T))
        C B K (compactCartanIntersection θ B) θ hθ hθi a φ ξ)
      (κ : Representation ℂ (C.preimage K) U)
      (hκ : letI := complexModuleReal U; letI := complexModuleScalarTower U
        IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E_KC)) inferInstance κ),
    (preimageCover C K).IsGenuine κ →
    IsIrreducible (κ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype) →
    (letI := complexModuleReal U; letI := complexModuleScalarTower U
      HasRepresentationLevelAtMost inferInstance κ hκ (compactRootVectors hR) (1 / 2)) →
    (∀ α, ¬ Module.End.HasEigenvalue (κ (ξ α Real.pi)) (-1)) →
    ∀ (eT : Tangent (T : Grp (Over S)) ≃ₗ[ℝ] a),
    (∀ v, (eT v : Tangent G) = homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
      (realGroupHom T.arrow) v) →
    ∀ (χ : a.root → CharacterGroup R (T : Grp (Over S))),
    (letI : T.arrow.hom.hom.left.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
     ∀ α, IsAlgebraicAdjointWeight G.X.left (T : Grp (Over S)).X.left T.arrow.hom.hom.left (χ α) (φ α sl2E)) →
    (∀ α v, characterTangentFunctional (T : Grp (Over S)) (χ α) v = α.val (eT v)) →
    ∀ (cT : a.root → CocharacterGroup R (T : Grp (Over S))),
    (∀ α, eT (mfderiv 𝓘(ℝ, ℝ) (Chart (T : Grp (Over S))) (cocharacterRealMap (cT α))
      (1 : ℝˣ) (1 : ℝ)) = coroot α.val) →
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
    ∀ {X_H : J → Type}
      [∀ i, Group (X_H i)] [∀ i, TopologicalSpace (X_H i)] [∀ i, IsTopologicalGroup (X_H i)]
      [∀ i, T2Space (X_H i)] [∀ i, ConnectedSpace (X_H i)]
      (C_H : ∀ i, AlgebraicDoubleCover (RP (H i)) (X_H i))
      (hC_H : ∀ i, IsTopologicalDoubleCover (C_H i))
      (factorCover : ∀ i, OriginalSplitBorelCoverRealization
        (H i) (T_H i) (B_alg_H i) (θ_H i) (aH i) (C_H i))
      (ϑ_H : ∀ i, H i ⟶ H i),
    (∀ i, ϑ_H i ≫ ϑ_H i = 𝟙 (H i)) →
    (∀ i (x : RP (H i)), θ_H i x = x ≫ (ϑ_H i).hom.hom) →
    (∀ i, @IsCompact (points ℝ (H i).X.left ℂ) (complexPointsTopology (H i).X.left)
      {z | z ≫ (ϑ_H i).hom.hom = points.map ℝ (H i).X.left Complex.conjAe.toAlgHom z}) →
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    let νV := ν.comp c.symm.toLinearMap
    let r₀ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val Y ∧ (ν (coroot α.val)).im = 0)).image
      (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ∃ (n : ℕ) (cL : ChartedSpace (Fin n → ℝ) L), letI := cL
    ∃ lL : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ L, letI := lL
    ∃ (m_L : BL →* ↥(BL ⊓ KL)) (u : ∀ i, RP (H i) →* L)
      (hu : ∀ i, Continuous (L.subtype.comp (u i))),
      let f i := L.subtype.comp (u i)
      ∃ (eB : B_H = fun i ↦ B.comap (f i)) (eK : K_H = fun i ↦ K.comap (f i)),
      let m' : ∀ i, B.comap (f i) →* ↥(B.comap (f i) ⊓ K.comap (f i)) :=
        cast (congrArg₂ (fun P Q : ∀ i, Subgroup (RP (H i)) ↦
          ∀ i, P i →* ↥(P i ⊓ Q i)) eB eK) m_H
      let ℓ' : ∀ i, B.comap (f i) →* Multiplicative (A_H i) :=
        cast (congrArg (fun P : ∀ i, Subgroup (RP (H i)) ↦
          ∀ i, P i →* Multiplicative (A_H i)) eB) ℓH
      ∃ d : ∀ i, A_H i →L[ℝ] V,
        (∀ i (x : (ΔH i).support), d i (cH i ((rootSystem (aH i)).coroot x)) =
          c (coroot ((eH i).symm x).val.val.val)) ∧
        (∀ i, OriginalLeviFactorCoverCases C (C_H i) (f i)
          (∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨
            ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
              ((rootSystem a).posRootForm ℤ).rootLength ((eH i).symm α).val.val)) ∧
        OriginalLeviEquation82b C B L θ u (E_L := Fin n → ℝ) (F := fun i ↦ Model (H i))
          hC hu m_L m' ℓ ℓ' r₀ rH νV Z d κ (EK := fun i ↦ Fin (factorBorel i).compactDimension → ℝ)
          (fun i α t ↦ (C_H i).proj ((factorCover i).rotation α t)) := by
  classical
  intro B A K I s L_alg L BL KL R₀ rₛ J E iT aT sT hCartan ha
  intro _ _ _ _ _ _ _ E_KC _ _ _ _ _ _ hB hK hBi hBr m _ hm hret ℓ hℓ hℓM hBLog b k hb hk hBK
  let := iT
  let := aT
  let := sT
  have hInduction := exists_originalLevi_inducing_data_at_exponential
    G B_alg T hB_alg hT.1 hSplit j hj ϑ hϑ θ hreal hθ a ν Δ hdom Y hYsimple ha
    hCartan (hneg I) (EB := E_B) (EK := E_K) (A := V) hB hK hBr m hm hret ℓ hℓM b k hb hk hBK
  have hSmoothL := hInduction.1
  have hData := hInduction.2
  obtain ⟨nL, cL, nB, cBL, nK, cKL, lL, lBL, lKL, hcompactL, hfiniteL,
    m_L, b_L, k_L, hm_L, hret_L, hqBLevi, _, hb_L, hk_L, hBK_L, hL, ⟨cI, lI, hIinc⟩, hsc_L, hlpc_L⟩ :=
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
  intro ξ hR κ hκ hgenκ hirrκ hκlevel hκend eT heT χ hχ hχd cT hcTd
  have hambient := (rankOneRotation_monodromy_of_algebraic_cartan G T hT.1 hSplit ϑ hϑ hreal hc hCartan
    eT heT hC hR hθC hneg χ hχ hχd cT hcTd p hp hdp C hC).2
  intro H _ _ _ _ _ _ T_H hT_H hSplit_H θ_H B_alg_H B_H hCartan_H
    aH _ _ ΔH eH YH hYH hH hpair hTor K_H affineTor smoothTor factorBorel A_H F_B F_K chartB chartK lieB lieK norm cH m_H ℓH rH
  let := affineTor
  let := smoothTor
  let (i : J) : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
  letI compactK (i : J) : CompactSpace (K_H i) := (factorBorel i).compact
  letI scKer (i : J) : SimplyConnectedSpace (m_H i).ker := (norm i).kernelSimplyConnected
  letI lpKer (i : J) : LocallyPathConnectedSpace (m_H i).ker := (norm i).kernelLocallyPathConnected
  let hcen i := (norm i).centerFinite
  have hcentK (i : J) : Subgroup.center (RP (H i)) ≤ K_H i := (norm i).center_le_compact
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
  have hsurj_H (i : J) : Function.Surjective (dlog i) := (norm i).logarithmDifferentialSurjective
  have htrace_H (i : J) (x : GroupLieAlgebra 𝓘(ℝ, F_B i) (B_H i)) :
      (∑ α ∈ rH i, α) (dlog i x) = LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x) :=
    (norm i).logarithmTrace x
  intro X_H _ _ _ _ _ C_H hC_H factorCover ϑ_H hϑ_H hreal_H hc_H Z νV r₀
  let F_T i := Fin (factorCover i).torusDimension → ℝ
  let F_KC i := Fin (factorCover i).compactDimension → ℝ
  letI coverTorusChart (i : J) : ChartedSpace (F_T i) (borelThetaIntersection (θ_H i) (B_H i)) :=
    (factorCover i).torusChart
  letI coverTorusLie (i : J) : LieGroup 𝓘(ℝ, F_T i) ∞ (borelThetaIntersection (θ_H i) (B_H i)) :=
    (factorCover i).torusGroup
  letI coverCompactChart (i : J) : ChartedSpace (F_KC i) ((C_H i).preimage (K_H i)) := (factorCover i).compactChart
  letI coverCompactLie (i : J) : LieGroup 𝓘(ℝ, F_KC i) ∞ ((C_H i).preimage (K_H i)) := (factorCover i).compactGroup
  letI coverCompact (i : J) : CompactSpace ((C_H i).preimage (K_H i)) := (factorCover i).compact
  letI coverConnected (i : J) : ConnectedSpace ((C_H i).preimage (K_H i)) := (factorCover i).connected
  let hθ_H i := (factorCover i).involutionSmooth
  let hθi_H i := (factorCover i).inverseInvolutionSmooth
  let hθC_H i := (factorCover i).cartanInvolution
  let hKProj_H i := (factorCover i).projectionSmooth
  let hneg_H i := (factorCover i).negatesCartan
  let φ_H i := (factorCover i).rootLieHom
  let ξ_H i := (factorCover i).rotation
  let hR_H i := (factorCover i).rootFamily
  let q i := (factorCover i).rootHom
  let hq i := (factorCover i).rootHomSmooth
  let hdq i := (factorCover i).rootHomDifferential
  let hRoot_H i := (factorCover i).algebraicRoots
  have hGenM_H (i : J) : Subgroup.closure (Set.range (prescribedRootElements (hR_H i))) = ⊤ := by
    obtain ⟨e, χ, c, he, hχ, hχd, hcd⟩ := hRoot_H i
    exact prescribedRootElements_generate_of_algebraic_cartan (H i) (T_H i) (hT_H i)
      (hSplit_H i) (hCartan_H i) e he (hR_H i) (hC_H i) (hKProj_H i) (hθC_H i) (hneg_H i)
      χ hχ hχd c hcd (q i) (hq i) (hdq i)
  have hsource (i : J) {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      [T2Space W] [ConnectedSpace W] (D : AlgebraicDoubleCover (RP (H i)) W) (hD : IsCoveringMap (D.proj : W → RP (H i))) :
      let Q := rootSystem (aH i)
      let form := Q.posRootForm ℤ
      (∃ α, Q.IsG2 ∨ ∀ β, form.rootLength β ≤ form.rootLength α) ∧ ∀ α,
        let loop := rankOneRotationLoop (q i α) (hq i α).continuous
        hD.liftPath loop 1 (loop.source.trans D.proj.map_one.symm) 1 = 1 ↔
          ¬ (Q.IsG2 ∨ ∀ β, form.rootLength β ≤ form.rootLength α) := by
    obtain ⟨e, χ, c, he, hχ, hχd, hcd⟩ := hRoot_H i
    exact rankOneRotation_monodromy_of_algebraic_cartan (H i) (T_H i) (hT_H i) (hSplit_H i) (ϑ_H i) (hϑ_H i)
      (hreal_H i) (hc_H i) (hCartan_H i) e he (hC_H i) (hR_H i) (hθC_H i) (hneg_H i)
      χ hχ hχd c hcd (q i) (hq i) (hdq i) D hD
  haveI (i : J) : Finite ↥(B_H i ⊓ K_H i) := by
    rw [← compactCartanIntersection_eq (θ_H i) (B_H i)]
    exact (compactCartanIntersection_finite_and_sq_eq_one (H i) (T_H i) (hT_H i)
      (hSplit_H i) (θ_H i) (B_H i) (hCartan_H i)).1
  haveI (i : J) : DiscreteTopology ↥(B_H i ⊓ K_H i) := Finite.instDiscreteTopology
  have hφN (α : a.root) := (hR.2.2.2.2.2 α).1
  have hψN (i : J) (α : (ΔH i).support) := ((hR_H i).2.2.2.2.2 α).1
  let ψ (i : J) (α : (ΔH i).support) := φ_H i α
  have hψE (i : J) (α : (ΔH i).support) : ψ i α sl2E ∈ rootSpace (aH i) (α.val.val : aH i → ℝ) :=
    weightSpace_le_genWeightSpace _ _ (hψN i α).2.2.2.1
  have hψF (i : J) (α : (ΔH i).support) :
      ψ i α sl2F ∈ rootSpace (aH i) (-α.val.val : Weight ℝ (aH i) (Tangent (H i))) :=
    cartan_root_hom_F_mem_rootSpace (aH i) (mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i))
      (hneg_H i) α.val (ψ i α) (hψN i α).2.2.2.1 (hψN i α).2.2.2.2.2
  have hComponents :=
    exists_originalLevi_componentMaps_with_cartan_data G T hT.1 hSplit B hB θ hθ hθi hθC hCartan
      a hneg ν L_alg rfl φ (fun α ↦ (hφN α).2.1) (fun α ↦ (hφN α).2.2.2.1)
      (fun α ↦ (hφN α).2.2.2.2.2) p hp hdp Δ hdom Y hYsimple hBr ha hL
      H T_H hT_H hSplit_H θ_H hθ_H hθi_H B_H hCartan_H aH ΔH eH YH hYH ψ (fun i α ↦ q i α)
      hH hcen hpair (fun i α ↦ (hψN i α).2.1) hψE hψF (fun i α ↦ (hψN i α).2.2.2.2.2)
      (fun i α ↦ hq i α) (fun i α ↦ hdq i α) hTor hBH hBHr m m_H hm hm_H hret
      (fun i y ↦ ⟨⟨bH i y, (hBK_H i y).2⟩, kH i y, (hBK_H i y).1⟩) hcentK
  obtain ⟨hfin, hrad, hdi, hLrange, jL, u, _, hu, _, huFin, hui, huRange,
    e, he, hmaps, hFactors⟩ := hComponents
  let := hfin
  let : Fintype J := Fintype.ofFinite J
  let := hrad
  let (i : J) : Finite (u i).ker := huFin i
  let f i := L.subtype.comp (u i)
  let hSubgroups i := (hFactors i).1
  have eB : B_H = fun i ↦ B.comap (f i) := funext fun i ↦ (hSubgroups i).1.symm
  have eK : K_H = fun i ↦ K.comap (f i) := funext fun i ↦ (hSubgroups i).2.1.symm
  have hCartanL := originalLevi_ambient_compactCartan_and_components G T hT hSplit
    ϑ hϑ θ hreal hc hθ hθi B hCartan a ν hneg ha hL hdi hLrange
  obtain ⟨hML, hAcomm, hM_L, hBS⟩ := hCartanL
  let rootMap (i : J) (α : (ΔH i).support) := ((eH i).symm α).val.val
  have hrootIndex (i : J) (α : (ΔH i).support) : (e ⟨i, α⟩).val.val = rootMap i α :=
    he i α
  have hSL₂ (i : J) (α : (ΔH i).support) : (f i).comp (q i α) = p (rootMap i α) :=
    (hmaps i α).trans (congrArg p (hrootIndex i α))
  have hlift (i : J) (x : C.preimage (B ⊓ K)) : ∃ v : RP (H i) ≃ₜ* RP (H i), ∀ y,
      f i (v y) = C.proj (x : X) * f i y * (C.proj (x : X))⁻¹ :=
    (hFactors i).2.2 ⟨C.proj (x : X), x.property⟩
  obtain ⟨hA, _, hAr⟩ := hR.2.2.2.1
  let : ChartedSpace (Fin nB → ℝ) ↥(B.subgroupOf L) := cBL
  let : ChartedSpace (Fin nK → ℝ) ↥(K.subgroupOf L) := cKL
  let : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ ↥(B.subgroupOf L) := lBL
  let : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ ↥(K.subgroupOf L) := lKL
  let : CompactSpace ↥(K.subgroupOf L) := hcompactL
  let : Finite ↥(B.subgroupOf L ⊓ K.subgroupOf L) := hfiniteL
  let Greal := RP G
  let Hreal (i : J) := RP (H i)
  let AmbientModel := Model G
  let FactorModel (i : J) := Model (H i)
  let LeviModel := Fin nL → ℝ
  let LeviBorelModel := Fin nB → ℝ
  let LeviCompactModel := Fin nK → ℝ
  let : HasCentralRadical ℝ (TangentOf AmbientModel Greal) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hξN (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hξ₀ (α : a.root) : ξ α 0 = 1 := (hξN α).2.1
  have hξneg (α : a.root) (t : ℝ) : ξ α (-t) = (ξ α t)⁻¹ := (hξN α).map_neg t
  have hξproj (α : a.root) (t : ℝ) : C.proj (ξ α t) = p α (sl2Rotation t) :=
    congrFun ((hξN α).project_eq_map_sl2Rotation (hφN α).1 (p α) (hp α) (hdp α)) t
  have hquarter (α β : a.root) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      ξ β (Real.pi / 2) * ξ α t * (ξ β (Real.pi / 2))⁻¹ = ξ ((rootSystem a).reflectionPerm β α) (ε * t) := by
    obtain ⟨ε, he⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR p hp hdp hC hneg ρ hρ hρi α β
    cases ε
    · exact ⟨-1, Or.inr rfl, fun t ↦ by simpa only [Bool.false_eq_true, if_false, neg_one_mul] using he t⟩
    · exact ⟨1, Or.inl rfl, fun t ↦ by simpa only [if_true, one_mul] using he t⟩
  have hξconj (x : C.preimage (B ⊓ K)) (α : a.root) :
      (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ α t) * C.proj (x : X) = C.proj (ξ α t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ α t) * C.proj (x : X) = C.proj (ξ α (-t))) := by
    let m : C.preimage K := ⟨(x : X), x.property.2⟩
    let y := C.proj (x : X)
    have hAy : y ∈ borelThetaIntersection θ B := by
      have hx : y ∈ compactCartanIntersection θ B := (compactCartanIntersection_eq θ B).symm ▸ x.property
      exact hx.1
    have h := original_compact_rootRotation_signed_projected_conjugation (VectorChart AmbientModel) (VectorChart E_T)
      (VectorChart E_KC) a (C.proj.comp (C.preimage K).subtype) (borelThetaIntersection θ B).subtype
      hA hAr θ hθ hθi hneg α (φ α) (hφN α) (ξ α) (hξN α) m m.property
      (fun z ↦ hAcomm ⟨y, hAy⟩ z)
    simpa only [mul_assoc, inv_mul_eq_iff_eq_mul, MonoidHom.comp_apply,
      Subgroup.subtype_apply, m, Subgroup.coe_mk] using h
  let m := m_H
  let dL := homLieHom L.subtype hL
  have hf (i : J) : ContMDiff (VectorChart (FactorModel i)) (VectorChart AmbientModel) ∞ (f i) := hL.comp (hu i)
  let covered (i : J) :=
    ∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨ ∀ β,
      ((rootSystem a).posRootForm ℤ).rootLength β ≤
        ((rootSystem a).posRootForm ℤ).rootLength (rootMap i α)
  have hcases (i : J) : OriginalLeviFactorCoverCases C (C_H i) (f i) (covered i) := by
    let : LocallyPathConnectedSpace (Hreal i) := ChartedSpace.locallyPathConnectedSpace (FactorModel i) (Hreal i)
    let : PathConnectedSpace (Hreal i) := PathConnectedSpace.of_locallyPathConnectedSpace
    have hrot : covered i ↔ ∃ α : (ΔH i).support,
        let loop := rankOneRotationLoop (p (rootMap i α)) (hp (rootMap i α)).continuous
        hC.liftPath loop 1 (loop.source.trans C.proj.map_one.symm) 1 ≠ 1 :=
      exists_congr fun α ↦ (hambient (rootMap i α)).not_left.symm
    let B₁ := doubleCoverPullback C (f i)
    let hB₁ := isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hf i).continuous
    let rotation (α : (ΔH i).support) := rankOneRotationLoop (q i α) (hq i α).continuous
    have hreturn (α : (ΔH i).support) :=
      doubleCoverPullback_rankOneRotation_returns_iff C (f i) hC (hf i).continuous
        (q i α) (hq i α).continuous (p (rootMap i α)) (hp (rootMap i α)).continuous (hSL₂ i α)
    have hnclosed {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
        [T2Space W] [ConnectedSpace W] (D : AlgebraicDoubleCover (Hreal i) W)
        (hD : IsCoveringMap (D.proj : W → Hreal i)) :
        ∃ α : (ΔH i).support, hD.liftPath (rotation α) 1 ((rotation α).source.trans D.proj.map_one.symm) 1 ≠ 1 := by
      obtain ⟨⟨β, hβ⟩, hm⟩ := hsource i D hD
      obtain ⟨α, hα, hlen⟩ := ((rootSystem (aH i)).posRootForm ℤ).exists_mem_support_rootLength_eq (ΔH i) β
      exact ⟨⟨α, hα⟩, fun h ↦ (hm α).mp h (by rw [← hlen]; exact hβ)⟩
    refine ⟨fun hn ↦ ?_, fun hc ↦ ?_⟩
    · apply exists_doubleCoverPullback_section_of_not_pathConnected C (f i) hC (hf i).continuous
      intro hc
      letI := hc
      obtain ⟨α, hα⟩ := hnclosed B₁ hB₁
      exact hn (hrot.mpr ⟨α, fun h ↦ hα ((hreturn α).mpr h)⟩)
    · obtain ⟨α, hα⟩ := hrot.mp hc
      let Γ := hB₁.liftPath (rotation α) 1 ((rotation α).source.trans B₁.proj.map_one.symm)
      have hproj : B₁.proj (Γ 1) = 1 :=
        (congrFun (hB₁.liftPath_lifts (rotation α) 1 _) 1).trans (rotation α).target
      have hz : Γ 1 = B₁.z := ((B₁.kernel_iff _).mp hproj).resolve_left
        (fun h ↦ hα ((hreturn α).mp h))
      letI := DoubleCoverDifference.pathConnectedSpace_of_joined_kernel B₁ hB₁
        ⟨⟨Γ, hB₁.liftPath_zero (rotation α) 1 _, hz⟩⟩
      obtain ⟨e, he⟩ := DoubleCoverDifference.exists_equiv_of_agrees_on_detecting_loops
        B₁ (C_H i) hB₁ (hC_H i) rotation
        (fun β ↦ ((hsource i B₁ hB₁).2 β).trans ((hsource i (C_H i) (hC_H i)).2 β).symm)
        (fun hconn ↦ by
          letI := hconn
          exact hnclosed (DoubleCoverDifference.cover B₁ (C_H i))
            (DoubleCoverDifference.isCoveringMap_cover B₁ (C_H i) hB₁ (hC_H i)))
      refine ⟨e, he, ?_⟩
      exact (((C_H i).kernel_iff _).mp ((he B₁.z).trans B₁.proj_z)).resolve_left
        (fun h ↦ B₁.z_ne_one (e.injective (h.trans e.map_one.symm)))
  have hRot (i : J) :
      let K₁ := cartanFixedSubgroup (θ_H i)
      let connectedCover := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C (f i))
      let π := (doubleCoverPullback C (f i)).proj.comp connectedCover.subtype
      ∃ (rotation : (aH i).root → ℝ → K₁.comap π) (m : (aH i).root → ↥((B_H i).comap π ⊓ K₁.comap π)),
        (∀ α, Continuous (rotation α)) ∧ (∀ α, rotation α 0 = 1) ∧
        (∀ α s t, rotation α (s + t) = rotation α s * rotation α t) ∧ (∀ α, rotation α (4 * Real.pi) = 1) ∧
        Subgroup.closure (Set.range fun z : (aH i).root × ℝ ↦ rotation z.1 z.2) = ⊤ ∧
        (∀ α t, π (rotation α t) = q i α (sl2Rotation t)) ∧
        (∀ α, Subgroup.inclusion inf_le_right (m α) = rotation α Real.pi) ∧
        (∀ α β, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          rotation β (Real.pi / 2) * rotation α t * (rotation β (Real.pi / 2))⁻¹ =
            rotation ((rootSystem (aH i)).reflectionPerm β α) (ε * t)) ∧
        Subgroup.closure (Set.range fun α ↦ q i α (-1)) = B_H i ⊓ K₁ := by
    as_aux_lemma =>
      intro K₁ connectedCover π
      let D := C_H i
      let rot := ξ_H i
      let hR := hR_H i
      let : CompleteSpace (F_KC i) := FiniteDimensional.complete ℝ _
      let : HasCentralRadical ℝ (Tangent (H i)) :=
        hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
      have hξ (α : (aH i).root) := (hR.2.2.2.2.2 α).2.1
      have hgenK : Subgroup.closure (Set.range fun z : (aH i).root × ℝ ↦ rot z.1 z.2) = ⊤ := by
        rw [closure_compactRootRotations_eq_connectedComponentOfOne hR (hC_H i) (hKProj_H i) (hneg_H i)]
        apply SetLike.coe_injective
        exact PreconnectedSpace.connectedComponent_eq_univ _
      have hlift : ∃ v : X_H i →* connectedCover, Continuous v ∧ Function.Surjective v ∧ (∀ x, π (v x) = D.proj x) := by
        by_cases h : covered i
        · obtain ⟨e, he, hz⟩ := (hcases i).2 h
          obtain ⟨eR, hproj, _⟩ := exists_connectedLeviFactor_equiv_over_projection C (f i) D e he hz
          exact ⟨eR.symm.toMonoidHom, eR.symm.continuous, eR.symm.surjective, fun x ↦
            (hproj (eR.symm x)).symm.trans (congrArg D.proj (eR.apply_symm_apply x))⟩
        · obtain ⟨s, hs, hsec⟩ := (hcases i).1 h
          have hP := isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hf i).continuous
          obtain ⟨u, _, hu⟩ := exists_topologicalMulEquiv_connectedComponent_of_cover_section
            (doubleCoverPullback C (f i)).proj hP.isLocalHomeomorph s hs hsec
          exact ⟨u.toMonoidHom.comp D.proj, u.continuous.comp (hC_H i).continuous,
            u.surjective.comp D.surjective, fun x ↦ DFunLike.congr_fun hu (D.proj x)⟩
      obtain ⟨v, hv, hvs, hpv⟩ := hlift
      let vS (subgroup : Subgroup (Hreal i)) : D.preimage subgroup →* subgroup.comap π :=
        (v.comp (D.preimage subgroup).subtype).codRestrict _ fun x ↦ by
          change π (v x) ∈ subgroup
          exact (hpv x).symm ▸ x.property
      have hvS (subgroup : Subgroup (Hreal i)) : Continuous (vS subgroup) :=
        (hv.comp continuous_subtype_val).subtype_mk _
      have hvK : Function.Surjective (vS K₁) := by
        intro x
        obtain ⟨y, hy⟩ := hvs (x : connectedCover)
        exact ⟨⟨y, show D.proj y ∈ K₁ by rw [← hpv, hy]; exact x.property⟩, Subtype.ext hy⟩
      let rotation (α : (aH i).root) (t : ℝ) := vS K₁ (rot α t)
      let eM := MulEquiv.subgroupCongr (congrArg D.preimage (compactCartanIntersection_eq (θ_H i) (B_H i)))
      let m (α : (aH i).root) := vS (B_H i ⊓ K₁) (eM (prescribedRootElements hR α))
      have hproj (α : (aH i).root) (t : ℝ) : D.proj (rot α t) = q i α (sl2Rotation t) :=
        congrFun ((hξ α).project_eq_map_sl2Rotation (hKProj_H i) (q i α) (hq i α) (hdq i α)) t
      refine ⟨rotation, m, fun α ↦ (hvS K₁).comp (hξ α).1.continuous, ?_, ?_, ?_, ?_,
        fun α t ↦ (hpv (rot α t)).trans (hproj α t), fun _ ↦ Subtype.ext rfl, ?_, ?_⟩
      · intro α
        exact (congrArg (vS K₁) (hξ α).2.1).trans (map_one _)
      · intro α s t
        exact (congrArg (vS K₁) ((hξ α).2.2.1 s t)).trans (map_mul _ _ _)
      · intro α
        exact (congrArg (vS K₁) ((hξ α).four_pi_of_integrates D (hC_H i) K₁
          (hKProj_H i) (q i α) (hq i α) (hdq i α))).trans (map_one _)
      · have h := congrArg (Subgroup.map (vS K₁)) hgenK
        rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ hvK] at h
        exact h
      · intro α β
        let EndH := Matrix (Fin (factorBorel i).matrixDimension) (Fin (factorBorel i).matrixDimension) ℝ
        let : CompleteSpace EndH := cartanMatrixCompleteSpace
        let : ChartedSpace EndH EndHˣ := cartanMatrixUnitsChartedSpace
        obtain ⟨ε, he⟩ := normalizedQuarterRotation_conj_eq_or_reverse (A := EndH) hR (q i) (hq i) (hdq i)
          (hC_H i) (hneg_H i) (factorBorel i).faithfulRepresentation
          (factorBorel i).faithfulRepresentationSmooth (factorBorel i).faithfulRepresentationInjective α β
        cases ε
        · exact ⟨-1, Or.inr rfl, fun t ↦ by
            simpa only [rotation, map_mul, map_inv, Bool.false_eq_true, if_false, neg_one_mul]
              using congrArg (vS K₁) (he t)⟩
        · exact ⟨1, Or.inl rfl, fun t ↦ by
            simpa only [rotation, map_mul, map_inv, if_true, one_mul] using congrArg (vS K₁) (he t)⟩
      · let M := compactCartanIntersection (θ_H i) (B_H i)
        let pM := D.proj.subgroupComap M
        let aM := M.subtype.comp pM
        have he (α : (aH i).root) : aM (prescribedRootElements hR α) = q i α (-1) :=
          (hproj α Real.pi).trans (congrArg (q i α) sl2Rotation_pi)
        have himage : (⊤ : Subgroup (D.preimage M)).map aM = B_H i ⊓ K₁ := by
          rw [show aM = M.subtype.comp pM from rfl, ← Subgroup.map_map,
            Subgroup.map_top_of_surjective pM (D.proj.subgroupComap_surjective_of_surjective M D.surjective),
            ← MonoidHom.range_eq_map, Subgroup.range_subtype]
          exact compactCartanIntersection_eq (θ_H i) (B_H i)
        have h := congrArg (Subgroup.map aM) (hGenM_H i)
        rw [MonoidHom.map_closure, ← Set.range_comp, himage] at h
        simpa only [Function.comp_def, he] using h
  have hrot (i : J) (α : (aH i).root) :
      (fun t ↦ (C_H i).proj (ξ_H i α t)) = fun t ↦ q i α (sl2Rotation t) :=
    ((hR_H i).2.2.2.2.2 α).2.1.project_eq_map_sl2Rotation
      (hKProj_H i) (q i α) (hq i α) (hdq i α)
  have hrot' : (fun (i : J) (α : (aH i).root) t ↦ (C_H i).proj (ξ_H i α t)) =
      (fun (i : J) (α : (aH i).root) t ↦ q i α (sl2Rotation t)) :=
    funext fun i ↦ funext (hrot i)
  have hsq (i : J) := (hSubgroups i).2.2.2.2
  have hdf (i : J) : homLieHom (f i) (hf i) = dL.comp (homLieHom (u i) (hu i)) :=
    homLieHom_comp (u i) L.subtype (hu i) hL
  have hfi (i : J) : Function.Injective (homLieHom (f i) (hf i)) := by
    rw [hdf]
    exact hdi.comp (hui i)
  have haF (i : J) : aH i ≤ (a.comap dL).comap (homLieHom (u i) (hu i)) := by
    intro x hx
    change dL (homLieHom (u i) (hu i) x) ∈ a
    exact (DFunLike.congr_fun (hdf i) x) ▸ (hFactors i).2.1.1 hx
  have hdData (i : J) := by
    let : SimplyConnectedSpace (m i).ker := scKer i
    let : Finite (B_H i ⧸ Subgroup.connectedComponentOfOne (B_H i)) :=
      finite_components_of_finite_character_connected_kernel (m i)
    exact originalLeviFactor_logarithm_coordinates_of_cartan_map (E := Model G) (F := FactorModel i) (EB := E_B) (EH := F_B i) (f i) (hf i) (hfi i)
      B hB a (aH i) (ΔH i) (rootMap i) (hFactors i).2.1.1
      (fun α ↦ ((hFactors i).2.1.2 α).trans
        (congrArg (fun β : a.root ↦ (coroot β.val : Tangent G)) (hrootIndex i α)))
      (YH i) c (cH i) ℓ hℓ (B_H i) (congrFun eB i).le (hBH i) (hBHi i) (ℓH i) (hℓH i)
      (hBHr i) hBLog (hBHLog i)
  let d (i : J) := (hdData i).choose
  have hD (i : J) := (hdData i).choose_spec
  have hlog (i : J) := (hD i).2.2.2
  let aL := a.comap dL
  have hCartanEquiv := exists_cartanEquiv_imaginaryParameterLevi a ν dL hdi hLrange
  obtain ⟨haL, eL, _⟩ := hCartanEquiv
  let : aL.IsCartanSubalgebra := haL
  let : IsLieAbelian aL := (show Function.Injective eL.toLieHom from eL.injective).isLieAbelian inferInstance
  have haLab (x : TangentOf LeviModel L) (hx : x ∈ aL) (y : TangentOf LeviModel L) (hy : y ∈ aL) :
      ⁅x, y⁆ = 0 := congrArg Subtype.val (trivial_lie_zero aL aL ⟨x, hx⟩ ⟨y, hy⟩)
  have hCentre :=
    exists_originalLevi_splitCentralCoordinate (E := Model G) (E_L := LeviModel) (E_B := E_B) L B hL hB a c ν θ hθ hneg pos hposi hpos ℓ hℓ
      hdi hLrange hBi (hBr.symm ▸ le_sup_left) hBLog
  obtain ⟨uZ, huZ, huZi, huZd, huZRange, hZAbelian, hZCartan, hBZ, hKZ, hlogZ, _⟩ := hCentre
  let : ChartedSpace LeviBorelModel (B.comap L.subtype) := ‹ChartedSpace LeviBorelModel BL›
  let : LieGroup (VectorChart LeviBorelModel) ∞ (B.comap L.subtype) := ‹LieGroup (VectorChart LeviBorelModel) ∞ BL›
  have hLogLevi := originalLinearLeviBorel_logarithmic_surjective_and_trace
    B L (ED := LeviBorelModel) hB hL hIinc a Y hY ν c ℓ hℓ hBr hLrange hBLog
  have hretn (i : J) (α : (ΔH i).support) :
      (νV (c ((rootSystem a).coroot (rootMap i α)))).im = 0 := by
    simpa only [νV, LinearMap.comp_apply, LinearEquiv.coe_coe, c.symm_apply_apply,
      rootSystem_coroot_apply, ← hrootIndex i α] using
      (e ⟨i, α⟩).property
  have hreal (i : J) (x : A_H i) : (νV (d i x)).im = 0 := by
    let b := (ΔH i).toCoweightBasis.map (cH i)
    have hz : Complex.imLm.comp (νV.comp (d i).toLinearMap) = 0 := by
      apply b.ext
      intro a
      change (νV (d i (b a))).im = 0
      rw [show b a = cH i ((rootSystem (aH i)).coroot a) from by
        simp only [b, Module.Basis.map_apply, RootPairing.Base.toCoweightBasis_apply], (hD i).2.2.1]
      exact hretn i a
    exact DFunLike.congr_fun hz x
  have hclass (i : J) : ConnectedSpace (doubleCoverPullbackSubgroup C (f i)) ∨
      ∃ s : RP (H i) →* doubleCoverPullbackSubgroup C (f i), Continuous s ∧
        (doubleCoverPullback C (f i)).proj.comp s = MonoidHom.id _ := by
    by_cases hi : covered i
    · obtain ⟨eFull, _, _⟩ := (hcases i).2 hi
      exact Or.inl (eFull.symm.surjective.connectedSpace eFull.symm.continuous)
    · exact Or.inr ((hcases i).1 hi)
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
    ℓ, r₀, νV, hℓSub, hLogLevi.1, hLogLevi.2, Z, uZ, huZ, huZi,
    huZd, huZRange, hZAbelian, (hZCartan aL), hBZ, hKZ, hlogZ]
  have hNormalization := hCentreCriteria
    (FactorModel := fun i ↦ Model (H i)) (F_B := F_B) (F_K := F_K) (A_H := A_H)
    B_H K_H eB eK
  have hFactorsLie := hNormalization hu hui huRange aH haF
  have hFactorData := hFactorsLie
    hcen hcentK (fun i ↦ (hSubgroups i).2.2.1)
    m_H hm_H hret_H bH kH hbH hkH hBK_H
  have hPair := hFactorData ℓH rH d hlog hℓH hsurj_H htrace_H
  refine ⟨nL, cL, lL, m_L, u, fun i ↦ (hL.comp (hu i)).continuous, eB, eK, d,
    fun i ↦ (hD i).2.2.1, hcases, ?_⟩
  rw [hrot']
  exact hPair.2 (E_KC := E_KC) (I := fun i ↦ (aH i).root) C hC
    (rootSystem a) (fun i ↦ rootSystem (aH i)) ΔH q p rootMap hSL₂
    (fun i ↦ (hD i).1) hreal κ hκ hgenκ hirrκ hRot ξ (fun a ↦ (hξN a).1)
    hξ₀ hξneg hξproj hquarter hκlevel hκend hsq hlift hξconj hclass

end Langlands.RealCoveringGroups
