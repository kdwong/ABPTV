import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicFiltrationGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation82b
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentIsogeny
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity

/-! # Equation (8.2)(b) on the original algebraic Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData Langlands.Tori
open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule RealCoveringGroup Representation
open scoped CategoryTheory.MonObj Classical ContDiff DirectSum Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ (Grp.X G))
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance] originalComponentIsogenyOver originalComponentIsogenyGrp
  originalComponentIsogenyTopology originalComponentIsogenySmooth originalComponentIsogenyConnected
  originalComponentIsogenyAlgebraicGroup originalComponentIsogenyCharts originalComponentIsogenyLieGroup
  originalComponentIsogenyT2 originalComponentIsogenyRegularity originalComponentIsogenyTopologicalGroup
  tangentFiniteDimensional
attribute [local instance 100] LieRing.ofAssociativeRing

local instance algebraicLeviEquation82b_isAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option allowUnsafeReducibility true in
attribute [local irreducible] OriginalLeviEquation82b

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 14000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Equation (8.2)(b) on the original Levi of a dominant imaginary
parameter, with the original normalized families on the ambient group
and on the prescribed algebraically simply connected simple groups.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalAlgebraicLevi_equation82b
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
      (θ_H : ∀ i, MulAut (RP (H i)))
      (hθ_H : ∀ i, ContMDiff (Chart (H i)) (Chart (H i)) ∞ (θ_H i))
      (hθi_H : ∀ i, ContMDiff (Chart (H i)) (Chart (H i)) ∞ (θ_H i).symm)
      (B_H : ∀ i, Subgroup (RP (H i))),
    (∀ i, borelThetaIntersection (θ_H i) (B_H i) = subgroupSchemePoints (H i) (T_H i) pt) →
    ∀ (aH : ∀ i, LieSubalgebra ℝ (Tangent (H i))) [∀ i, (aH i).IsCartanSubalgebra]
      [∀ i, IsTriangularizable ℝ (aH i) (Tangent (H i))]
      (ΔH : ∀ i, (rootSystem (aH i)).Base) (eH : ∀ i, E i ≃ (ΔH i).support)
      (YH : ∀ i, aH i),
    (∀ i (α : (ΔH i).support), 0 < α.val.val (YH i)) →
    (∀ i, IsAlgebraicallySimplyConnected ℝ (H i).X.left) →
    (∀ i, Finite (Subgroup.center (RP (H i)))) →
    (∀ i (α β : E i), (rootSystem (aH i)).pairing (eH i α) (eH i β) =
      (rootSystem a).pairing α.val.val β.val.val) →
    (∀ i,
      let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
      let : IsAffine (T_H i : Grp (Over S)).X.left := isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
      let : Smooth (T_H i : Grp (Over S)).X.hom := (hSplit_H i).smooth
      (homLieDifferential (I := Chart (T_H i : Grp (Over S))) (J := Chart (H i))
        (realGroupHom (T_H i).arrow)).toLinearMap.range = (aH i).toSubmodule) →
    let K_H i := cartanFixedSubgroup (θ_H i)
    ∀ {F_B F_K A_H : J → Type}
      [∀ i, NormedAddCommGroup (F_B i)] [∀ i, NormedSpace ℝ (F_B i)]
      [∀ i, FiniteDimensional ℝ (F_B i)] [∀ i, CompleteSpace (F_B i)]
      [∀ i, NormedAddCommGroup (F_K i)] [∀ i, NormedSpace ℝ (F_K i)] [∀ i, FiniteDimensional ℝ (F_K i)]
      [∀ i, NormedAddCommGroup (A_H i)] [∀ i, NormedSpace ℝ (A_H i)] [∀ i, FiniteDimensional ℝ (A_H i)]
      [∀ i, ChartedSpace (F_B i) (B_H i)] [∀ i, LieGroup 𝓘(ℝ, F_B i) ∞ (B_H i)]
      [∀ i, ChartedSpace (F_K i) (K_H i)] [∀ i, LieGroup 𝓘(ℝ, F_K i) ∞ (K_H i)]
      [∀ i, CompactSpace (K_H i)]
      (cH : ∀ i, aH i ≃ₗ[ℝ] A_H i)
      (hBH : ∀ i, ContMDiff 𝓘(ℝ, F_B i) (Chart (H i)) ∞ (B_H i).subtype),
    (∀ i, Function.Injective (homLieHom (B_H i).subtype (hBH i))) →
    (∀ i, (homLieHom (B_H i).subtype (hBH i)).toLinearMap.range = (aH i).toSubmodule ⊔
      ⨆ α : {α : (aH i).root // 0 < α.val (YH i)}, (rootSpace (aH i) α.val.val).toSubmodule) →
    (∀ i, Subgroup.center (RP (H i)) ≤ K_H i) →
    ∀ (m_H : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
      [∀ i, SimplyConnectedSpace (m_H i).ker] [∀ i, LocallyPathConnectedSpace (m_H i).ker],
    (∀ i, Continuous (m_H i)) → (∀ i z, m_H i (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (bH : ∀ i, RP (H i) → B_H i) (kH : ∀ i, RP (H i) → K_H i),
    (∀ i, ContMDiff (Chart (H i)) 𝓘(ℝ, F_B i) ∞ (bH i)) →
    (∀ i, ContMDiff (Chart (H i)) 𝓘(ℝ, F_K i) ∞ (kH i)) →
    (∀ i (x : RP (H i)), (bH i x : RP (H i)) * (kH i x : RP (H i)) = x ∧ m_H i (bH i x) = 1) →
    ∀ (ℓH : ∀ i, B_H i →* Multiplicative (A_H i)),
    let rH (i : J) := (Finset.univ.filter (fun α : (aH i).root ↦ 0 < α.val (YH i))).image
      (fun α ↦ (α.val : aH i →ₗ[ℝ] ℝ).comp (cH i).symm.toLinearMap)
    (∀ i, ContMDiff 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) ∞ (fun b ↦ (ℓH i b).toAdd)) →
    (∀ i (x : GroupLieAlgebra 𝓘(ℝ, F_B i) (B_H i)) (hx : homLieHom (B_H i).subtype (hBH i) x ∈ aH i),
      mfderiv 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) (fun b ↦ (ℓH i b).toAdd) 1 x =
        cH i ⟨homLieHom (B_H i).subtype (hBH i) x, hx⟩) →
    (∀ i, Function.Surjective (mfderiv 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) (fun b ↦ (ℓH i b).toAdd) 1)) →
    (∀ i (x : GroupLieAlgebra 𝓘(ℝ, F_B i) (B_H i)), (∑ α ∈ rH i, α)
      (mfderiv 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) (fun b ↦ (ℓH i b).toAdd) 1 x) =
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x)) →
    ∀ {X_H F_T F_KC EndH : J → Type}
      [∀ i, Group (X_H i)] [∀ i, TopologicalSpace (X_H i)] [∀ i, IsTopologicalGroup (X_H i)]
      [∀ i, T2Space (X_H i)] [∀ i, ConnectedSpace (X_H i)]
      [∀ i, NormedAddCommGroup (F_T i)] [∀ i, NormedSpace ℝ (F_T i)] [∀ i, CompleteSpace (F_T i)]
      [∀ i, NormedAddCommGroup (F_KC i)] [∀ i, NormedSpace ℝ (F_KC i)] [∀ i, FiniteDimensional ℝ (F_KC i)]
      [∀ i, NormedRing (EndH i)] [∀ i, NormedAlgebra ℝ (EndH i)] [∀ i, CompleteSpace (EndH i)]
      (C_H : ∀ i, AlgebraicDoubleCover (RP (H i)) (X_H i))
      (hC_H : ∀ i, IsTopologicalDoubleCover (C_H i))
      [∀ i, ChartedSpace (F_T i) (borelThetaIntersection (θ_H i) (B_H i))]
      [∀ i, LieGroup 𝓘(ℝ, F_T i) ∞ (borelThetaIntersection (θ_H i) (B_H i))]
      [∀ i, ChartedSpace (F_KC i) ((C_H i).preimage (K_H i))]
      [∀ i, LieGroup 𝓘(ℝ, F_KC i) ∞ ((C_H i).preimage (K_H i))]
      [∀ i, CompactSpace ((C_H i).preimage (K_H i))] [∀ i, ConnectedSpace ((C_H i).preimage (K_H i))],
    (∀ i, ContMDiff 𝓘(ℝ, F_KC i) (Chart (H i)) ∞ ((C_H i).proj.comp ((C_H i).preimage (K_H i)).subtype)) →
    (∀ i (x : aH i), mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i) (x : Tangent (H i)) =
      -(x : Tangent (H i))) →
    ∀ (φ_H : ∀ i, (aH i).root → sl →ₗ⁅ℝ⁆ Tangent (H i))
      (ξ_H : ∀ i, (aH i).root → ℝ → (C_H i).preimage (K_H i))
      (hR_H : ∀ i, IsNormalizedRootFamily (IG := Chart (H i)) (IK := 𝓘(ℝ, F_KC i))
        (IA := 𝓘(ℝ, F_T i)) (C_H i) (B_H i) (K_H i) (compactCartanIntersection (θ_H i) (B_H i))
        (θ_H i) (hθ_H i) (hθi_H i) (aH i) (φ_H i) (ξ_H i)),
    ∀ (q : ∀ i, (aH i).root → SL →* RP (H i)) (hq : ∀ i α, ContMDiff IS (Chart (H i)) ∞ (q i α)),
    (∀ i α (x : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart (H i)) (q i α) x = φ_H i α (sl2TangentLieEquiv x)) →
    ∀ (ϑ_H : ∀ i, H i ⟶ H i),
    (∀ i, ϑ_H i ≫ ϑ_H i = 𝟙 (H i)) →
    (∀ i (x : RP (H i)), θ_H i x = x ≫ (ϑ_H i).hom.hom) →
    (∀ i, @IsCompact (points ℝ (H i).X.left ℂ) (complexPointsTopology (H i).X.left)
      {z | z ≫ (ϑ_H i).hom.hom = points.map ℝ (H i).X.left Complex.conjAe.toAlgHom z}) →
    (∀ i, IsCartanInvolution (mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i))) →
    (∀ i,
      let A := (T_H i : Grp (Over S))
      let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
      let : IsAffine A.X.left := isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
      let : Smooth A.X.hom := (hSplit_H i).smooth
      ∃ (e : Tangent A ≃ₗ[ℝ] aH i) (χ : (aH i).root → CharacterGroup R A)
        (c : (aH i).root → CocharacterGroup R A),
      (∀ v, (e v : Tangent (H i)) = homLieDifferential (I := Chart A) (J := Chart (H i))
        (realGroupHom (T_H i).arrow) v) ∧
      (letI : (T_H i).arrow.hom.hom.left.IsOver S := ⟨Over.w (T_H i).arrow.hom.hom⟩
       ∀ α, IsAlgebraicAdjointWeight (H i).X.left A.X.left (T_H i).arrow.hom.hom.left (χ α) (φ_H i α sl2E)) ∧
      (∀ α v, characterTangentFunctional A (χ α) v = α.val (e v)) ∧
      (∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart A) (cocharacterRealMap (c α)) (1 : ℝˣ) (1 : ℝ)) = coroot α.val)) →
    ∀ (ρ_H : ∀ i, RP (H i) →* (EndH i)ˣ),
    (∀ i, ContMDiff (Chart (H i)) 𝓘(ℝ, EndH i) ∞ (ρ_H i)) → (∀ i, Function.Injective (ρ_H i)) →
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
        (∃ e : (Z × (⨁ i, A_H i)) ≃ₗ[ℝ] V,
          ∀ (z : Z) (x : ⨁ i, A_H i), e (z, x) = (z : V) +
            DirectSum.toModule ℝ J V (fun i ↦ (d i).toLinearMap) x) ∧
        (∀ i, OriginalLeviFactorCoverCases C (C_H i) (f i)
          (∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨
            ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
              ((rootSystem a).posRootForm ℤ).rootLength ((eH i).symm α).val.val)) ∧
        OriginalLeviEquation82b C B L θ u (E_L := Fin n → ℝ) (F := fun i ↦ Model (H i))
          hC hu m_L m' ℓ ℓ' r₀ rH νV Z d κ (EK := F_K)
          (fun i α t ↦ (C_H i).proj (ξ_H i α t)) := by
  classical
  intro B A K I s L_alg L BL KL R₀ rₛ J E iT aT sT hCartan ha
  intro _ _ _ _ _ _ _ E_KC _ _ _ _ _ _ hB hK hBi hBr m _ hm hret ℓ hℓ hℓM hBLog b k hb hk hBK
  let := iT
  let := aT
  let := sT
  let Aₛ := (T : Grp (Over S))
  let dA := homLieDifferential (I := Chart Aₛ) (J := Chart G) (realGroupHom T.arrow)
  have hI : (I : Tangent G) ∈ dA.toLinearMap.range := ha.symm ▸ I.property
  obtain ⟨x, hx⟩ := hI
  have hs : realGroupHom (j ≫ B_alg.arrow) (lieGroupExp (I := Chart Aₛ) x) = s := by
    rw [hj]
    exact (lieGroupExp_naturality (realGroupHom T.arrow) (realGroupHom_smooth T.arrow) x).trans
      (congrArg (lieGroupExp (I := Chart G)) hx)
  have hs_inv : s ≫ ϑ.hom.hom = s⁻¹ := by
    rw [← hreal, show s = lieGroupExp (I := Chart G) (I : Tangent G) from rfl]
    change θ.toMonoidHom (lieGroupExp (I := Chart G) (I : Tangent G)) = _
    rw [lieGroupExp_naturality θ.toMonoidHom hθ]
    change lieGroupExp (I := Chart G) (mulAutDifferential θ hθ hθi (I : Tangent G)) = _
    rw [hneg I, lieGroupExp_neg]
  have hBr_alg := (originalRealSubgroup_realDifferential_range (E := E_B) G B_alg hB_alg hB).trans hBr
  have hParabolic := exists_originalStandardParabolic_levi_retraction G B_alg T hT.1 hSplit ϑ hϑ θ hreal
    hCartan a ν Δ hdom Y hYsimple ha hBr_alg
  dsimp only at hParabolic
  obtain ⟨P_alg, hBP, hOpp, hLP, r_P, hconn, hr_P, hrret, hrB⟩ := hParabolic
  let := hconn
  let s₀ : RP G := realGroupHom (j ≫ B_alg.arrow) (lieGroupExp (I := Chart Aₛ) x)
  have hs₀ : s₀ = s := hs
  have hs₀inv : s₀ ≫ ϑ.hom.hom = s₀⁻¹ :=
    (congrArg (fun y : RP G ↦ y ≫ ϑ.hom.hom) hs₀).trans
      (hs_inv.trans (congrArg (fun y : RP G ↦ y⁻¹) hs₀.symm))
  have hOpp₀ : borelThetaIntersection θ (subgroupSchemePoints G P_alg pt) =
      subgroupSchemePoints G (algebraicRealPointCentralizer G s₀) pt :=
    hOpp.trans (congrArg (fun y : RP G ↦ subgroupSchemePoints G (algebraicRealPointCentralizer G y) pt) hs₀.symm)
  have hData₀ : OriginalLeviInducingData G B_alg P_alg θ s₀ m ℓ :=
    exists_originalLevi_inducing_data_of_ambient_factorization G B_alg P_alg hB_alg hBP
      (T := Aₛ) hSplit j x ϑ hϑ θ hreal hs₀inv hOpp₀ (EB := E_B) (EK := E_K) (A := V)
      hB hK m hm hret ℓ hℓ hℓM b k hb hk hBK
  have hData : OriginalLeviInducingData G B_alg P_alg θ s m ℓ :=
    Eq.mp (congrArg (fun y : RP G ↦ OriginalLeviInducingData G B_alg P_alg θ y m ℓ) hs₀) hData₀
  obtain ⟨nL, cL, nB, cBL, nK, cKL, lL, lBL, lKL, hcompactL, hfiniteL,
    m_L, b_L, k_L, hm_L, _, hret_L, _, _, hb_L, hk_L, hBK_L, hL, ⟨cI, lI, hIinc⟩, hTopology⟩ :=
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
  obtain ⟨hsc_L, hlpc_L⟩ := hTopology hLP r_P hr_P hrret hrB
  let := hsc_L
  let := hlpc_L
  let : IsClosedImmersion L_alg.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  let : IsAffine (L_alg : Grp (Over S)).X.left := isAffine_of_isAffineHom L_alg.arrow.hom.hom.left
  let : Smooth (L_alg : Grp (Over S)).X.hom :=
    algebraicRealPointCentralizer_exp_smooth_of_splitTorus T.arrow hSplit (I : Tangent G) ⟨x, hx⟩
  let : DiscreteTopology ↥(B ⊓ K) := Finite.instDiscreteTopology
  intro ξ hR κ hκ hgenκ hirrκ hκlevel hκend eT heT χ hχ hχd cT hcTd
  have hambient := (rankOneRotation_monodromy_of_algebraic_cartan G T hT.1 hSplit ϑ hϑ hreal hc hCartan
    eT heT hC hR hθC hneg χ hχ hχd cT hcTd p hp hdp C hC).2
  intro H _ _ _ _ _ _ T_H hT_H hSplit_H θ_H hθ_H hθi_H B_H hCartan_H
    aH _ _ ΔH eH YH hYH hH hcen hpair hTor K_H
  intro F_B F_K A_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cH hBH hBHi hBHr hcentK
    m_H _ _ hm_H hret_H bH kH hbH hkH hBK_H ℓH rH hℓH hBHLog hsurj_H htrace_H
  intro X_H F_T F_KC EndH _ _ _ _ _ _ _ _ _ _ _ _ _ _ C_H hC_H _ _ _ _ _ _
    hKProj_H hneg_H φ_H ξ_H hR_H q hq hdq ϑ_H hϑ_H hreal_H hc_H hθC_H hRoot_H ρ_H hρ_H hρi_H Z νV r₀
  have hGenM_H (i : J) : Subgroup.closure (Set.range (prescribedRootElements (hR_H i))) = ⊤ := by
    let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
    let : IsAffine (T_H i : Grp (Over S)).X.left := isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
    let : Smooth (T_H i : Grp (Over S)).X.hom := (hSplit_H i).smooth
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
    let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
    let : IsAffine (T_H i : Grp (Over S)).X.left := isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
    let : Smooth (T_H i : Grp (Over S)).X.hom := (hSplit_H i).smooth
    obtain ⟨e, χ, c, he, hχ, hχd, hcd⟩ := hRoot_H i
    exact rankOneRotation_monodromy_of_algebraic_cartan (H i) (T_H i) (hT_H i) (hSplit_H i) (ϑ_H i) (hϑ_H i)
      (hreal_H i) (hc_H i) (hCartan_H i) e he (hC_H i) (hR_H i) (hθC_H i) (hneg_H i)
      χ hχ hχd c hcd (q i) (hq i) (hdq i) D hD
  let (i : J) : Finite ↥(B_H i ⊓ K_H i) := by
    have h := (compactCartanIntersection_finite_and_sq_eq_one (H i) (T_H i) (hT_H i)
      (hSplit_H i) (θ_H i) (B_H i) (hCartan_H i)).1
    rw [compactCartanIntersection_eq] at h
    exact h
  let (i : J) : DiscreteTopology ↥(B_H i ⊓ K_H i) := Finite.instDiscreteTopology
  have hφN (α : a.root) := (hR.2.2.2.2.2 α).1
  have hψN (i : J) (α : (ΔH i).support) := ((hR_H i).2.2.2.2.2 α).1
  let ψ (i : J) (α : (ΔH i).support) := φ_H i α
  have hψE (i : J) (α : (ΔH i).support) : ψ i α sl2E ∈ rootSpace (aH i) (α.val.val : aH i → ℝ) :=
    weightSpace_le_genWeightSpace _ _ (hψN i α).2.2.2.1
  have hψF (i : J) (α : (ΔH i).support) :
      ψ i α sl2F ∈ rootSpace (aH i) (-α.val.val : Weight ℝ (aH i) (Tangent (H i))) :=
    cartan_root_hom_F_mem_rootSpace (aH i) (mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i))
      (hneg_H i) α.val (ψ i α) (hψN i α).2.2.2.1 (hψN i α).2.2.2.2.2
  have hqH (i : J) (α : (ΔH i).support) :
      homLieDifferential (I := IS) (J := Chart (H i)) (q i α) (sl2TangentLieEquiv.symm sl2H) =
        ((rootSystem (aH i)).coroot α : Tangent (H i)) := by
    rw [hdq, sl2TangentLieEquiv.apply_symm_apply]
    exact (sl2Hom_imageTriple (ψ i α) (hψN i α).2.1).h_eq_coroot
      ((aH i).isNonZero_coe_root α.val) (hψE i α) (hψF i α)
  obtain ⟨hfin, hrad, hdi, hLrange, jL, u, _, hu, _, huFin, hui, huRange,
    e, he, hmaps, hSubgroups, hconj⟩ :=
    exists_originalLevi_componentMaps_with_inducing_subgroups G T hT.1 hSplit B hB θ hθ hθi hθC hCartan
      a hneg ν L_alg rfl φ (fun α ↦ (hφN α).2.1) (fun α ↦ (hφN α).2.2.2.1)
      (fun α ↦ (hφN α).2.2.2.2.2) p hp hdp Δ hdom Y hYsimple hBr ha hL
      H T_H hT_H hSplit_H θ_H hθ_H hθi_H B_H hCartan_H aH ΔH eH YH hYH ψ (fun i α ↦ q i α)
      hH hcen hpair (fun i α ↦ (hψN i α).2.1) hψE hψF (fun i α ↦ (hψN i α).2.2.2.2.2)
      (fun i α ↦ hq i α) (fun i α ↦ hdq i α) hTor hBH hBHr m m_H hm hm_H hret hret_H
      (fun i y ↦ ⟨⟨bH i y, (hBK_H i y).2⟩, kH i y, (hBK_H i y).1⟩) hcentK
  let := hfin
  let : Fintype J := Fintype.ofFinite J
  let := hrad
  let (i : J) : Finite (u i).ker := huFin i
  let f i := L.subtype.comp (u i)
  let eB : B_H = fun i ↦ B.comap (f i) := funext fun i ↦ (hSubgroups i).1.symm
  let eK : K_H = fun i ↦ K.comap (f i) := funext fun i ↦ (hSubgroups i).2.1.symm
  obtain ⟨hML, hAcomm, hM_L, hBS⟩ := originalLevi_ambient_compactCartan_and_components G T hT hSplit
    ϑ hϑ θ hreal hc hθ hθi B hCartan a ν hneg ha hL hdi hLrange
  let rootMap (i : J) (α : (ΔH i).support) := (e ⟨i, α⟩).val.val
  have hpairs (i : J) (α β : (ΔH i).support) :
      (rootSystem (aH i)).pairingIn ℤ α β = (rootSystem a).pairingIn ℤ (rootMap i α) (rootMap i β) := by
    apply Int.cast_injective (α := ℝ)
    change algebraMap ℤ ℝ ((rootSystem (aH i)).pairingIn ℤ α β) =
      algebraMap ℤ ℝ ((rootSystem a).pairingIn ℤ (rootMap i α) (rootMap i β))
    rw [RootPairing.algebraMap_pairingIn, RootPairing.algebraMap_pairingIn]
    simpa only [Equiv.apply_symm_apply, rootMap, he] using hpair i ((eH i).symm α) ((eH i).symm β)
  have hlift (i : J) (x : C.preimage (B ⊓ K)) : ∃ v : RP (H i) ≃ₜ* RP (H i), ∀ y,
      f i (v y) = C.proj (x : X) * f i y * (C.proj (x : X))⁻¹ :=
    hconj i ⟨C.proj (x : X), x.property⟩
  have hAr := hR.2.2.2.1
  let : ChartedSpace (Fin nB → ℝ) ↥(B.subgroupOf L) := cBL
  let : ChartedSpace (Fin nK → ℝ) ↥(K.subgroupOf L) := cKL
  let : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ ↥(B.subgroupOf L) := lBL
  let : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ ↥(K.subgroupOf L) := lKL
  let : CompactSpace ↥(K.subgroupOf L) := hcompactL
  let : Finite ↥(B.subgroupOf L ⊓ K.subgroupOf L) := hfiniteL
  have hLevi :=
    originalLevi_equation82b_of_simpleFactors C B L θ u
      (E := Model G) (E_B := E_B) (E_I := Fin nB → ℝ) (E_L := Fin nL → ℝ)
      (J_L := Fin nB → ℝ) (W_L := Fin nK → ℝ) (E_K := E_KC) (E_T := E_T)
      (V := V) (U := U) (EndA := EndA)
      (F := fun i ↦ Model (H i)) (J := F_B) (W := F_K) (A := A_H) hC hML a c ν Y hY
      hθ hθi hneg hAr.1 hAr.2.2 hAcomm hB hL hIinc hdi hLrange hBi hBr pos hposi hpos ρ hρ hρi hρd
      ℓ hℓ hBLog hM_L hBS m_L (hscKernel := hsc_L) (hlpcKernel := hlpc_L)
      hm_L hret_L b_L k_L hb_L hk_L hBK_L
  have hFactors :=
    hLevi B_H K_H jL hu hui huRange aH cH YH hBH hBHi hBHr hcen hcentK (fun i ↦ (hSubgroups i).2.2.1)
      (fun i ↦ (hSubgroups i).2.2.2.2) m_H hm_H hret_H bH kH hbH hkH hBK_H ℓH rH hℓH hBHLog
      hsurj_H htrace_H
  have hEquation :=
    hFactors ΔH p q Δ hdom rootMap e (fun _ _ ↦ rfl) hpairs hmaps hq hqH φ hp hdp
      C_H hC_H hambient hsource θ_H (fun _ ↦ rfl) hθ_H hθi_H hKProj_H hneg_H φ_H ξ_H hR_H hGenM_H hdq
      ρ_H hρ_H hρi_H ξ hR κ hκ hgenκ hirrκ hκlevel hκend eB eK hlift
  obtain ⟨d, _, hcoroot, _, hdecomp, hcases, hunit⟩ := hEquation
  have hrot (i : J) (α : (aH i).root) :
      (fun t ↦ (C_H i).proj (ξ_H i α t)) = fun t ↦ q i α (sl2Rotation t) :=
    ((hR_H i).2.2.2.2.2 α).2.1.project_eq_map_sl2Rotation
      (hKProj_H i) (q i α) (hq i α) (hdq i α)
  have hrot' : (fun (i : J) (α : (aH i).root) t ↦ (C_H i).proj (ξ_H i α t)) =
      (fun (i : J) (α : (aH i).root) t ↦ q i α (sl2Rotation t)) :=
    funext fun i ↦ funext (hrot i)
  refine ⟨nL, cL, lL, m_L, u, fun i ↦ (hL.comp (hu i)).continuous, eB, eK, ?_⟩
  intro m' ℓ'
  refine ⟨d, ?_, hdecomp, ?_, ?_⟩
  · intro i α
    simpa only [rootMap, he] using hcoroot i α
  · intro i
    have hroots : rootMap i = fun α ↦ ((eH i).symm α).val.val :=
      funext (he i)
    exact Eq.mp (congrArg (fun roots : (ΔH i).support → a.root ↦
      OriginalLeviFactorCoverCases C (C_H i) (f i)
        (∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨
          ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
            ((rootSystem a).posRootForm ℤ).rootLength (roots α))) hroots) (hcases i)
  · let P (rot : ∀ (i : J), (aH i).root → ℝ → RP (H i)) : Prop :=
      OriginalLeviEquation82b C B L θ u (E_L := Fin nL → ℝ) (F := fun i ↦ Model (H i))
        hC (fun i ↦ (hL.comp (hu i)).continuous) m_L m' ℓ ℓ' r₀ rH νV Z d κ (EK := F_K) rot
    have hunit' : P (fun i α t ↦ q i α (sl2Rotation t)) := by
      set_option backward.isDefEq.respectTransparency true in
      exact hunit
    set_option backward.isDefEq.respectTransparency true in
    exact Eq.mp (congrArg P hrot'.symm) hunit'

end Langlands.RealCoveringGroups
