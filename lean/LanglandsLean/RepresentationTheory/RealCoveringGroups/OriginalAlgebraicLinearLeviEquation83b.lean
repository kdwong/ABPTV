import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicFiltrationGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviEquation83b
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentIsogeny
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation84
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorGroupHom

/-! # Equation (8.3)(b) on the original associated linear Levi -/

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

local instance algebraicLinearLeviEquation83b_isAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

private theorem normalizedPrincipalSeriesUnitarizable_iff_spherical_of_trivial
    {H F A : Type*} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H] [AddCommGroup A] [Module ℝ A]
    (B K : Subgroup H) (m : B →* ↥(B ⊓ K)) (ℓ : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) (κ : Representation ℂ K ℂ)
    (hκ : κ = Representation.trivial ℂ K ℂ) :
    normalizedPrincipalSeriesUnitarizable (F := F) B K m ℓ
      (κ.comp (Subgroup.inclusion inf_le_right)) roots ν κ ↔
      SphericalPrincipalSeriesUnitarizable (F := F) B K m ℓ roots ν := by
  subst κ
  rfl

set_option autoImplicit false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 250000 in
private abbrev algebraicLinearLeviClaim
    {E_B E_K V EndA : Type}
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
    (hpos : ∀ v : V, pos (Multiplicative.ofAdd v) = lieGroupExp (I := Chart G) (c.symm v : Tangent G)) : Prop :=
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
    ∀ (ψ : ∀ i, (ΔH i).support → sl →ₗ⁅ℝ⁆ Tangent (H i))
      (q : ∀ i, (ΔH i).support → SL →* RP (H i)),
    (∀ i α, ψ i α ≠ 0) →
    (∀ i α, ψ i α sl2E ∈ rootSpace (aH i) (α.val.val : aH i → ℝ)) →
    (∀ i α, ψ i α sl2F ∈ rootSpace (aH i) (-α.val.val : Weight ℝ (aH i) (Tangent (H i)))) →
    (∀ i α X, ψ i α (sl2NegativeTranspose X) =
      mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i) (ψ i α X)) →
    (∀ i α, ContMDiff IS (Chart (H i)) ∞ (q i α)) →
    (∀ i α (x : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart (H i)) (q i α) x = ψ i α (sl2TangentLieEquiv x)) →
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    let νV := ν.comp c.symm.toLinearMap
    let roots₀ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val Y ∧ (ν (coroot α.val)).im = 0)).image
      (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ∃ (n : ℕ) (cL : ChartedSpace (Fin n → ℝ) L), letI := cL
    ∃ lL : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ L, letI := lL
    ∃ (m_L : BL →* ↥(BL ⊓ KL)) (u : ∀ i, RP (H i) →* L),
      let f i := L.subtype.comp (u i)
      ∃ (hKf : ∀ i, K_H i ≤ K.comap (f i)) (d : ∀ i, A_H i →L[ℝ] V),
        Continuous m_L ∧
        (∀ z, m_L (Subgroup.inclusion inf_le_left z) = z) ∧
        (∀ i (x : (ΔH i).support), d i (cH i ((rootSystem (aH i)).coroot x)) =
          c (coroot ((eH i).symm x).val.val.val)) ∧
        (letI : DecidableEq J := Classical.decEq J
         ∃ e : (Z × (⨁ i, A_H i)) ≃ₗ[ℝ] V,
          ∀ (z : Z) (x : ⨁ i, A_H i), e (z, x) = (z : V) +
            DirectSum.toModule ℝ J V (fun i ↦ (d i).toLinearMap) x) ∧
        (∀ i x, (νV (d i x)).im = 0) ∧
        let κ₀ := κ.comp (L.subtype.subgroupComap K)
        let δ₀ := κ₀.comp (Subgroup.inclusion (show BL ⊓ KL ≤ KL from inf_le_right))
        let κ_H (i : J) := κ.comp (((f i).subgroupComap K).comp (Subgroup.inclusion (hKf i)))
        let δ i := (κ_H i).comp (Subgroup.inclusion (show B_H i ⊓ K_H i ≤ K_H i from inf_le_right))
        let ℓ₀ := ℓ.comp (L.subtype.subgroupComap B)
        let ν_H i := νV.comp (d i).toLinearMap
        let factorTest (i : J) : Prop :=
          normalizedPrincipalSeriesUnitarizable (F := Model (H i)) (B_H i) (K_H i)
            (m_H i) (ℓH i) (δ i) (rH i) (ν_H i) (κ_H i)
        (∀ i, factorTest i ↔ SphericalPrincipalSeriesUnitarizable (F := Model (H i))
          (B_H i) (K_H i) (m_H i) (ℓH i) (rH i) (ν_H i)) ∧
        let leviTest := normalizedPrincipalSeriesUnitarizable (F := Fin n → ℝ)
          BL KL m_L ℓ₀ δ₀ roots₀ νV κ₀
        (leviTest ↔ (∀ x : Z, (νV (x : V)).re = 0) ∧ ∀ i, factorTest i) ∧
        (leviTest ↔ (∀ x : Z, (νV (x : V)).re = 0) ∧
          ∀ i, SphericalPrincipalSeriesUnitarizable (F := Model (H i))
            (B_H i) (K_H i) (m_H i) (ℓH i) (rH i) (ν_H i))

set_option autoImplicit false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Equation (8.3)(b) on the original associated linear Levi of a dominant
imaginary parameter. Construct its positive center and the simple-factor
multiplication, and restrict the original linear compact character to the
actual Levi and simple factor compact subgroups.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalAlgebraicLinearLevi_equation83b
    {E_B E_K V EndA : Type}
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
    (hpos : ∀ v : V, pos (Multiplicative.ofAdd v) = lieGroupExp (I := Chart G) (c.symm v : Tangent G)) :
    algebraicLinearLeviClaim (E_B := E_B) (E_K := E_K) G B_alg T hB_alg hT hSplit j hj
      ϑ hϑ θ hreal hc hθ hθi hθC a hneg c ν Δ hdom Y hY hYsimple φ p hp hdp ρ hρ hρi hρd
      pos hposi hpos := by
  unfold algebraicLinearLeviClaim
  classical
  intro B A K I s L_alg L BL KL R₀ rₛ J E iT aT sT hCartan ha
  intro _ _ _ _ _ hB hK hBi hBr m _ hm hret ℓ hℓ hℓM hBLog b k hb hk hBK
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
    m_L, b_L, k_L, hm_L, _, hret_L, _, hℓM_L, hb_L, hk_L, hBK_L, hL, ⟨cI, lI, hIinc⟩, hTopology⟩ :=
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
  intro hφ hφE hφτ κ hκ
  intro H _ _ _ _ _ _ T_H hT_H hSplit_H θ_H hθ_H hθi_H B_H hCartan_H
    aH _ _ ΔH eH YH hYH hH hcen hpair hTor K_H
  intro F_B F_K A_H
  intro _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ cH hBH hBHi hBHr hcentK
  intro m_H _ _ hm_H hret_H bH kH hbH hkH hBK_H ℓH rH hℓH hBHLog hsurj_H htrace_H
  intro ψ q hψ hψE hψF hψτ hq hdq Z νV roots₀
  let (i : J) : Finite ↥(B_H i ⊓ K_H i) := by
    have h := (compactCartanIntersection_finite_and_sq_eq_one (H i) (T_H i) (hT_H i)
      (hSplit_H i) (θ_H i) (B_H i) (hCartan_H i)).1
    rw [compactCartanIntersection_eq] at h
    exact h
  let (i : J) : DiscreteTopology ↥(B_H i ⊓ K_H i) := Finite.instDiscreteTopology
  obtain ⟨hfin, hrad, hdi, hLrange, jL, u, _, hu, _, huFin, hui, huRange,
    e, he, hmaps, hSubgroups, _⟩ :=
    exists_originalLevi_componentMaps_with_inducing_subgroups G T hT.1 hSplit B hB θ hθ hθi hθC hCartan
      a hneg ν L_alg rfl φ hφ hφE hφτ p hp hdp Δ hdom Y hYsimple hBr ha hL
      H T_H hT_H hSplit_H θ_H hθ_H hθi_H B_H hCartan_H aH ΔH eH YH hYH ψ q
      hH hcen hpair hψ hψE hψF hψτ hq hdq hTor hBH hBHr m m_H hm hm_H hret hret_H
      (fun i y ↦ ⟨⟨bH i y, (hBK_H i y).2⟩, kH i y, (hBK_H i y).1⟩) hcentK
  let := hfin
  let : Fintype J := Fintype.ofFinite J
  let := hrad
  let f i := L.subtype.comp (u i)
  have hf (i : J) : ContMDiff (Chart (H i)) (Chart G) ∞ (f i) := hL.comp (hu i)
  have hdiff (i : J) (x : Tangent (H i)) :
      homLieHom (f i) (hf i) x = homLieHom L.subtype hL (homLieHom (u i) (hu i) x) :=
    DFunLike.congr_fun (homLieDifferential_comp (u i) L.subtype (hu i) hL) x
  have hfi (i : J) : Function.Injective (homLieHom (f i) (hf i)) := by
    intro x y hxy
    exact hui i (hdi ((hdiff i x).symm.trans (hxy.trans (hdiff i y))))
  let hBf (i : J) : B_H i ≤ B.comap (f i) := (hSubgroups i).1.symm.le
  let hKf (i : J) : K_H i ≤ K.comap (f i) := (hSubgroups i).2.1.symm.le
  have hsq_H (i : J) : ∀ z : ↥(B_H i ⊓ K_H i), z ^ 2 = 1 := (hSubgroups i).2.2.2.2
  have hsq : ∀ z : ↥(B ⊓ K), z ^ 2 = 1 := by
    have h := (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ B hCartan).2
    rw [compactCartanIntersection_eq] at h
    exact h
  have hℓM_H (i : J) (z : ↥(B_H i ⊓ K_H i)) :
      ℓH i (Subgroup.inclusion inf_le_left z) = 1 := by
    have hz := monoidHom_comp_inclusion_eq_one_of_sq_eq_one (B_H i) (B_H i ⊓ K_H i)
      inf_le_left (hsq_H i) (ℓH i)
    exact DFunLike.congr_fun hz z
  have hφF (α : a.root) := cartan_root_hom_F_mem_rootSpace a (mulAutDifferential θ hθ hθi)
    hneg α (φ α) (hφE α) (hφτ α)
  have hpH (α : a.root) : homLieDifferential (I := IS) (J := Chart G) (p α)
      (sl2TangentLieEquiv.symm sl2H) = (coroot α.val : Tangent G) := by
    rw [hdp, sl2TangentLieEquiv.apply_symm_apply]
    exact (sl2Hom_imageTriple (φ α) (hφ α)).h_eq_coroot
      (a.isNonZero_coe_root α) (weightSpace_le_genWeightSpace _ _ (hφE α)) (hφF α)
  have hqH (i : J) (α : (ΔH i).support) :
      homLieDifferential (I := IS) (J := Chart (H i)) (q i α) (sl2TangentLieEquiv.symm sl2H) =
      ((rootSystem (aH i)).coroot α : Tangent (H i)) := by
    rw [hdq, sl2TangentLieEquiv.apply_symm_apply]
    exact (sl2Hom_imageTriple (ψ i α) (hψ i α)).h_eq_coroot
      ((aH i).isNonZero_coe_root α.val) (hψE i α) (hψF i α)
  have hcoords (i : J) := by
    let : ConnectedSpace (m_H i).ker := inferInstance
    let : Finite (B_H i ⧸ Subgroup.connectedComponentOfOne (B_H i)) :=
      finite_components_of_finite_character_connected_kernel (m_H i)
    exact originalLeviFactor_logarithm_coordinates_of_simple_rankOne (f i) (hf i) (hfi i)
      B hB ρ hρ hρd a (aH i) (ΔH i) (fun α ↦ (e ⟨i, α⟩).val.val)
      p (q i) hp (hq i) (hmaps i) hpH (hqH i) (YH i) c (cH i) ℓ hℓ
      (B_H i) (hBf i) (hBH i) (hBHi i) (ℓH i) (hℓH i) (hBHr i) hBLog (hBHLog i)
  choose d _ hd hcoroot hlog using hcoords
  have hdb (i : J) (α : (ΔH i).support) :
      d i (((ΔH i).toCoweightBasis.map (cH i)) α) = c (coroot (e ⟨i, α⟩).val.val.val) := by
    have hbasis : ((ΔH i).toCoweightBasis.map (cH i)) α = cH i ((rootSystem (aH i)).coroot α) :=
      (Module.Basis.map_apply (ΔH i).toCoweightBasis (cH i) α).trans
        (congrArg (fun x : aH i ↦ cH i x) ((ΔH i).toCoweightBasis_apply α))
    exact (congrArg (fun v : A_H i ↦ d i v) hbasis).trans (hcoroot i α)
  have haF (i : J) :
      aH i ≤ (a.comap (homLieHom L.subtype hL)).comap (homLieHom (u i) (hu i)) := by
    intro x hx
    change (homLieHom L.subtype hL) ((homLieHom (u i) (hu i)) x) ∈ a
    have heq := (hd i ⟨x, hx⟩).trans (hdiff i x)
    exact Eq.mp (congrArg (fun X : Tangent G ↦ X ∈ a) heq)
      (c.symm (d i (cH i ⟨x, hx⟩))).property
  obtain ⟨_, _, hM₀, hBS⟩ := originalLevi_ambient_compactCartan_and_components G T hT hSplit
    ϑ hϑ θ hreal hc hθ hθi B hCartan a ν hneg ha hL hdi hLrange
  let S_H (i : J) := Subgroup.connectedComponentOfOne (RP (H i))
  have hmem (i : J) (x : RP (H i)) : x ∈ S_H i := by
    change x ∈ connectedComponent (1 : RP (H i))
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ x
  let liftToIdentity (i : J) (x : RP (H i)) : S_H i := ⟨x, hmem i x⟩
  have hcenter (i : J) (x : Subgroup.center (S_H i)) :
      ((x : S_H i) : RP (H i)) ∈ Subgroup.center (RP (H i)) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact congrArg (fun z : S_H i ↦ (z : RP (H i)))
      ((Subgroup.mem_center_iff.mp x.property) (liftToIdentity i y))
  have hcentFin (i : J) : Finite (Subgroup.center (S_H i)) := by
    let := hcen i
    exact Finite.of_injective
      (fun x ↦ (⟨((x : S_H i) : RP (H i)), hcenter i x⟩ : Subgroup.center (RP (H i))))
      (fun _ _ ht ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : Subgroup.center (RP (H i)) ↦ (z : RP (H i))) ht)))
  have hcent (i : J) : Subgroup.center (S_H i) ≤ (K_H i).comap (S_H i).subtype :=
    fun x hx ↦ hcentK i (hcenter i ⟨x, hx⟩)
  have hmeet (i : J) (x : RP (H i)) : ∃ z : ↥(B_H i ⊓ K_H i), (z : RP (H i)) ∈ connectedComponent x :=
    ⟨1, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _⟩
  have hMF (i : J) :=
    originalConnectedFactor_compactCartan_eq_exponentialCentralizer (H i) (T_H i) (hT_H i) (hSplit_H i)
      (θ_H i) (B_H i) (hCartan_H i) (aH i) (hTor i)
  have hLinearAmbient :=
    originalLinearLevi_equation83b_of_simpleFactors
      («ι» := J) (G := RP G) (E := Model G) (E_B := E_B) (E_I := Fin nB → ℝ)
      (E_L := Fin nL → ℝ) (J_L := Fin nB → ℝ) (W_L := Fin nK → ℝ)
      (V := V) (EndA := EndA) (decIndex := Classical.decEq J)
      (H := fun i : J ↦ RP (H i)) (F := fun i : J ↦ Model (H i))
      (J := F_B) (W := F_K) (A := A_H) (I := fun i : J ↦ (ΔH i).support)
      B K L hsq hB hIinc hL ρ hρ hρi hρd
      a Δ ν hdom Y hY c ℓ hℓ hBi hBr hdi hLrange hBLog θ hθ hneg pos hposi hpos κ hκ
  have hLinear := hLinearAmbient (fun i ↦ (ΔH i).toCoweightBasis.map (cH i)) e d hdb
    u hu huFin hui jL huRange aH haF
  have hFactors := hLinear B_H K_H hBf hKf hsq_H hmeet m_H hm_H hret_H ℓH hℓH hℓM_H
    (fun i x ↦ (hlog i x).symm) bH kH hbH hkH hBK_H rH hsurj_H htrace_H
  obtain ⟨_, hreal_F, hunit⟩ :=
    hFactors hcentFin hcent hMF hM₀ hBS
      m_L hm_L hret_L hℓM_L b_L k_L hb_L hk_L (fun l ↦ (hBK_L l).1) roots₀ rfl
  have htrivial (i : J) :
      κ.comp (((f i).subgroupComap K).comp (Subgroup.inclusion (hKf i))) =
        Representation.trivial ℂ (K_H i) ℂ := by
    let fK := ((f i).subgroupComap K).comp (Subgroup.inclusion (hKf i))
    change κ.comp fK = _
    apply MonoidHom.ext
    intro y
    have hy : (f i) (y : RP (H i)) ∈ connectedComponent (1 : RP G) := by
      have hmap := (hf i).continuous.mapsTo_connectedComponent (1 : RP (H i)) (hmem i y)
      simpa only [map_one] using hmap
    exact hκ ⟨fK y, hy⟩

  let ν_H i := νV.comp (d i).toLinearMap
  let κ_H (i : J) := κ.comp (((f i).subgroupComap K).comp (Subgroup.inclusion (hKf i)))
  let factorTest (i : J) : Prop :=
    normalizedPrincipalSeriesUnitarizable (F := Model (H i)) (B_H i) (K_H i) (m_H i) (ℓH i)
      ((κ_H i).comp (Subgroup.inclusion inf_le_right)) (rH i) (ν_H i) (κ_H i)
  have hsph (i : J) : factorTest i ↔ SphericalPrincipalSeriesUnitarizable (F := Model (H i))
      (B_H i) (K_H i) (m_H i) (ℓH i) (rH i) (ν_H i) := by
    exact normalizedPrincipalSeriesUnitarizable_iff_spherical_of_trivial (F := Model (H i))
      (B_H i) (K_H i) (m_H i) (ℓH i) (rH i) (ν_H i) (κ_H i) (htrivial i)
  let κ₀ := κ.comp (L.subtype.subgroupComap K)
  let δ₀ := κ₀.comp (Subgroup.inclusion (show BL ⊓ KL ≤ KL from inf_le_right))
  let ℓ₀ := ℓ.comp (L.subtype.subgroupComap B)
  let leviTest : Prop :=
    normalizedPrincipalSeriesUnitarizable (F := Fin nL → ℝ) BL KL m_L ℓ₀ δ₀ roots₀ νV κ₀
  have hunitary : leviTest ↔ (∀ x : Z, (νV (x : V)).re = 0) ∧ ∀ i, factorTest i := by
    with_reducible exact hunit
  refine ⟨nL, cL, lL, m_L, u, hKf, d, hm_L, hret_L, ?_, ?_, ?_, ?_, hunitary, ?_⟩
  · intro i α
    exact (hcoroot i α).trans (congrArg (fun β : a.root ↦ c (coroot β.val)) (he i α))
  · exact imaginaryLevi_cartan_equiv_of_simpleCoroots (decIndex := Classical.decEq J)
      a Δ ν hdom c (fun i ↦ (ΔH i).toCoweightBasis.map (cH i)) e
      (fun i ↦ (d i).toLinearMap) hdb
  · exact hreal_F
  · exact hsph
  · constructor
    · intro hLevi
      obtain ⟨hcenter, hfactor⟩ := hunitary.mp hLevi
      exact ⟨hcenter, fun i ↦ (hsph i).mp (hfactor i)⟩
    · rintro ⟨hcenter, hfactor⟩
      exact hunitary.mpr ⟨hcenter, fun i ↦ (hsph i).mpr (hfactor i)⟩

end Langlands.RealCoveringGroups
