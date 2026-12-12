import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicDominantComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGenuineSimpleRootReflection

/-! # Proposition 8.1 for the original ambient inducing families -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open LieAlgebra LieModule MeasureTheory RealCoveringGroup Representation RootPairing
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Classical Pointwise

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalRootFiniteDimensional

section Covering

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "RP" Q:arg => (pt ⟶ Grp.X Q)
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth originalComponentIsogenyAlgebraicGroup RealGroupPoints.charts
  RealGroupPoints.lieGroup RealGroupPoints.hausdorff originalComponentIsogenyRegularity
  RealGroupPoints.topologicalGroup

variable (G_alg G_alg' : Grp (Over S))
  [IsAffine G_alg.X.left] [Smooth G_alg.X.hom] [GeometricallyConnected G_alg.X.hom]
  [IsAffine G_alg'.X.left] [Smooth G_alg'.X.hom] [GeometricallyConnected G_alg'.X.hom]
  (B_alg : Subobject G_alg) (B_alg' : Subobject G_alg')
  (θ : MulAut (RP G_alg)) (θ' : MulAut (RP G_alg'))

local notation "BorelPoints" Q:arg BQ:arg => (subgroupSchemePoints Q BQ pt)

variable {EB D : Type*} {EH EK ET Ghat A V : Type}
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [CompleteSpace EH] [FiniteDimensional ℝ EH]
  [Group Ghat] [TopologicalSpace Ghat] [IsTopologicalGroup Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
  [ChartedSpace EH Ghat] [LieGroup 𝓘(ℝ, EH) ∞ Ghat]
  [HasCentralRadical ℝ (GroupLieAlgebra (Chart G_alg) (RP G_alg))]
  (C : RealCoveringGroup.AlgebraicDoubleCover (RP G_alg) Ghat)
  (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, EH)) (IG := (Chart G_alg)) C)

variable [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [ChartedSpace EK (C.preimage (cartanFixedSubgroup θ))] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage (cartanFixedSubgroup θ))] [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

include hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Proposition 8.1 for the original normalized families. At a dominant
imaginary parameter, use the original algebraic Levi realizations to
apply the real-parameter hypothesis. Weyl invariance then gives the
correspondence at every complex parameter. The associated inducing
character may be any linear pseudospherical character.

Blueprint: unitary_shimura.complex_parameter_reduction
-/
theorem originalAlgebraic_proposition81
    [ChartedSpace EB (C.preimage (BorelPoints G_alg B_alg))]
    [LieGroup 𝓘(ℝ, EB) ∞ (C.preimage (BorelPoints G_alg B_alg))]
    [ChartedSpace ET (borelThetaIntersection θ (BorelPoints G_alg B_alg))]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ (BorelPoints G_alg B_alg))]
    [Finite (C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg)))]
    [IsKilling ℝ (GroupLieAlgebra (Chart G_alg) (RP G_alg))] [IsSimple ℝ (GroupLieAlgebra (Chart G_alg) (RP G_alg))]
    (hs : ContMDiff (Chart G_alg) (Chart G_alg) ∞ θ)
    (hsi : ContMDiff (Chart G_alg) (Chart G_alg) ∞ θ.symm)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart G_alg) (RP G_alg))) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra (Chart G_alg) (RP G_alg))]
    (ha : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra (Chart G_alg) (RP G_alg)) = -X)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart G_alg) (RP G_alg))
    (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))
    (hR : IsNormalizedRootFamily (IG := (Chart G_alg)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      C (BorelPoints G_alg B_alg) (cartanFixedSubgroup θ) (compactCartanIntersection θ (BorelPoints G_alg B_alg)) θ hs hsi a φ rot)
    (Φ : a.root → RealCoveringGroup.RealSL 2 →* (RP G_alg))
    (hΦ : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G_alg) ∞ (Φ α))
    (hdΦ : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G_alg) (Φ α) 1 X = φ α (sl2TangentLieEquiv X))
    (hAcomm : ∀ u v : borelThetaIntersection θ (BorelPoints G_alg B_alg), Commute (u : (RP G_alg)) (v : (RP G_alg)))
    (R : (RP G_alg) →* Dˣ) (hlin : ContMDiff (Chart G_alg) 𝓘(ℝ, D) ∞ R) (hlininj : Function.Injective R)
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (C.preimage (BorelPoints G_alg B_alg)).subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EH) ∞ (C.preimage (cartanFixedSubgroup θ)).subtype)
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := (Chart G_alg))
      (C.proj.comp (C.preimage (BorelPoints G_alg B_alg)).subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : (C.preimage (BorelPoints G_alg B_alg)) →* (C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg)))) (hm : Continuous m) (logA : (C.preimage (BorelPoints G_alg B_alg)) →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : (C.preimage (BorelPoints G_alg B_alg)) ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) (C.preimage (BorelPoints G_alg B_alg)))
      (hY : mfderiv 𝓘(ℝ, EB) (Chart G_alg) (C.proj.comp (C.preimage (BorelPoints G_alg B_alg)).subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : (C.preimage (BorelPoints G_alg B_alg)) ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) (Chart G_alg) (C.proj.comp (C.preimage (BorelPoints G_alg B_alg)).subtype) 1 Y, hY⟩)
    (δ : Representation ℂ (C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg))) V) (κ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)

    [Representation.IsIrreducible κ]
    [Representation.IsIrreducible (κ.comp
      ((C.preimage (BorelPoints G_alg B_alg)).comap (C.preimage (cartanFixedSubgroup θ)).subtype).subtype)]
    [Nontrivial V]
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) κ)
    (hlevel : HasRepresentationLevelAtMost inferInstance κ hμ (compactRootVectors hR) (1 / 2))
    (hgen : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine κ)
    (hlogM : logA.comp ((C.preimage (cartanFixedSubgroup θ)).subtype.subgroupComap (C.preimage (BorelPoints G_alg B_alg))) = 1)
    (hres : δ.comp (m.comp ((C.preimage (cartanFixedSubgroup θ)).subtype.subgroupComap (C.preimage (BorelPoints G_alg B_alg)))) = κ.comp ((C.preimage (BorelPoints G_alg B_alg)).comap (C.preimage (cartanFixedSubgroup θ)).subtype).subtype)
    (b : Ghat → (C.preimage (BorelPoints G_alg B_alg))) (k : Ghat → (C.preimage (cartanFixedSubgroup θ))) (hBK : ∀ g, (b g : Ghat) * (k g : Ghat) = g)
    (hb : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EB) ∞ b) (hk : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EK) ∞ k)
    (hret : ∀ x : C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg)),
      m (Subgroup.inclusion (Subgroup.comap_mono
        ((compactCartanIntersection_eq θ (BorelPoints G_alg B_alg)).le.trans inf_le_left)) x) = x)
    (Δ : (IsKilling.rootSystem a).Base)
    (ℓ : (BorelPoints G_alg B_alg) →* Multiplicative A) (hlog_pullback : logA = ℓ.comp (C.proj.subgroupComap (BorelPoints G_alg B_alg)))
    (hSimple₀ : ∀ α ∈ Δ.support,
      IsAddIndecomposable (fun β : a.root ↦ (β.val : a →ₗ[ℝ] ℝ))
        {β : a.root | 0 < β.val H₀} α)
    {E'B E'K D' : Type*} {A' : Type}
    [NormedAddCommGroup E'B] [NormedSpace ℝ E'B] [FiniteDimensional ℝ E'B]
    [NormedAddCommGroup E'K] [NormedSpace ℝ E'K] [FiniteDimensional ℝ E'K]
    [IsKilling ℝ (GroupLieAlgebra (Chart G_alg') (RP G_alg'))] [IsSimple ℝ (GroupLieAlgebra (Chart G_alg') (RP G_alg'))]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart G_alg') (RP G_alg'))]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
    [NormedRing D'] [NormedAlgebra ℝ D'] [CompleteSpace D']
    (a' : LieSubalgebra ℝ (GroupLieAlgebra (Chart G_alg') (RP G_alg')))
    [a'.IsCartanSubalgebra] [IsTriangularizable ℝ a' (GroupLieAlgebra (Chart G_alg') (RP G_alg'))]
    (Δ' : (IsKilling.rootSystem a').Base)
    (e : a'.root ≃ a.root) (hΔ : ∀ α, α ∈ Δ'.support ↔ e α ∈ Δ.support)
    (D₀ : a' ≃ₗ[ℝ] a) (c' : a' ≃ₗ[ℝ] A')
    (s t : a'.root → ℝ)
    (G_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (G'_E : ConnectedDynkinSubdiagram Δ' → Grp (Over S))
    (Gℓ_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (X_E : ConnectedDynkinSubdiagram Δ → Type)
    [∀ E, Group (X_E E)] [∀ E, TopologicalSpace (X_E E)]
    (C_E : ∀ E, AlgebraicDoubleCover (RP (G_E E)) (X_E E))
    [∀ E, IsTopologicalGroup (X_E E)] [∀ E, T2Space (X_E E)] [∀ E, ConnectedSpace (X_E E)]
    (orig : OriginalSubdiagramRealization Δ G_E)
    (hC_E : ∀ E, letI := orig.geometry.affine E; IsTopologicalDoubleCover (C_E E))
    (linear : OriginalSubdiagramRealization Δ' G'_E)
    (reference : OriginalAssociatedSubdiagramRealization orig Gℓ_E)
    (hcoroot : ∀ α, D₀ (IsKilling.coroot α.val) = s α • IsKilling.coroot (e α).val)
    (hroot : ∀ α x, (e α).val (D₀ x) = t α * α.val x)
    (M' : Subgroup (RP G_alg')) [CompactSpace (cartanFixedSubgroup θ')] [Finite M']
    (hM' : M' = (BorelPoints G_alg' B_alg') ⊓ (cartanFixedSubgroup θ')) (hsq' : ∀ x : M', x ^ 2 = 1)
    (hmeet' : ∀ g : (RP G_alg'), ∃ x : M', (x : (RP G_alg')) ∈ connectedComponent g)
    [ChartedSpace E'B (BorelPoints G_alg' B_alg')] [LieGroup 𝓘(ℝ, E'B) ∞ (BorelPoints G_alg' B_alg')]
    [ChartedSpace E'K (cartanFixedSubgroup θ')] [LieGroup 𝓘(ℝ, E'K) ∞ (cartanFixedSubgroup θ')]
    (m' : (BorelPoints G_alg' B_alg') →* M') (logA' : (BorelPoints G_alg' B_alg') →* Multiplicative A')
    (μ' : Representation ℂ (cartanFixedSubgroup θ') ℂ)
    (hm' : Continuous m')
    (hret' : ∀ x : M', m' (Subgroup.inclusion (hM'.le.trans inf_le_left) x) = x)
    (hlog' : ContMDiff 𝓘(ℝ, E'B) 𝓘(ℝ, A') ∞ (fun x : (BorelPoints G_alg' B_alg') ↦ (logA' x).toAdd))
    (hlogM₀ : logA'.comp (Subgroup.inclusion (hM'.le.trans inf_le_left)) = 1)
    (b' : (RP G_alg') → (BorelPoints G_alg' B_alg')) (k' : (RP G_alg') → (cartanFixedSubgroup θ')) (hBK' : ∀ g, (b' g : (RP G_alg')) * (k' g : (RP G_alg')) = g)
    (hb' : ContMDiff (Chart G_alg') 𝓘(ℝ, E'B) ∞ b') (hk' : ContMDiff (Chart G_alg') 𝓘(ℝ, E'K) ∞ k')
    (hB' : ContMDiff 𝓘(ℝ, E'B) (Chart G_alg') ∞ (BorelPoints G_alg' B_alg').subtype)
    (hK' : ContMDiff 𝓘(ℝ, E'K) (Chart G_alg') ∞ (cartanFixedSubgroup θ').subtype)
    (R' : (RP G_alg') →* D'ˣ) (hR' : ContMDiff (Chart G_alg') 𝓘(ℝ, D') ∞ R')
    (hRi' : Function.Injective R')
    (ϑ' : GroupLieAlgebra (Chart G_alg') (RP G_alg') ≃ₗ⁅ℝ⁆ GroupLieAlgebra (Chart G_alg') (RP G_alg'))
    (ha' : ∀ X : a', ϑ' (X : GroupLieAlgebra (Chart G_alg') (RP G_alg')) = -(X : GroupLieAlgebra (Chart G_alg') (RP G_alg')))
    (φ' : a'.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart G_alg') (RP G_alg'))
    (hφ' : ∀ β, φ' β ≠ 0) (hH' : ∀ β, φ' β sl2H ∈ a')
    (hE' : ∀ β, φ' β sl2E ∈ weightSpace (GroupLieAlgebra (Chart G_alg') (RP G_alg')) (β.val : a' → ℝ))
    (hτ' : ∀ β X, φ' β (sl2NegativeTranspose X) = ϑ' (φ' β X))
    (H' : a') (hreg' : ∀ β : a'.root, β.val H' ≠ 0)
    (hSimple' : ∀ α ∈ Δ'.support,
      IsAddIndecomposable (fun β : a'.root ↦ (β.val : a' →ₗ[ℝ] ℝ)) {β : a'.root | 0 < β.val H'} α)
    (hBimage' : (LieGroups.homLieDifferential (I := 𝓘(ℝ, E'B)) (J := (Chart G_alg'))
      (BorelPoints G_alg' B_alg').subtype).toLinearMap.range =
      a'.toSubmodule ⊔ (⨆ β : {β : a'.root // 0 < β.val H'},
        (rootSpace a' (β.val.val : a' → ℝ)).toSubmodule))
    (hsum' : Function.Surjective ((mfderiv 𝓘(ℝ, E'B) (Chart G_alg') (BorelPoints G_alg' B_alg').subtype 1).coprod
      (mfderiv 𝓘(ℝ, E'K) (Chart G_alg') (cartanFixedSubgroup θ').subtype 1)))
    (hlogCartan' : ∀ (X : GroupLieAlgebra 𝓘(ℝ, E'B) (BorelPoints G_alg' B_alg'))
      (hX : mfderiv 𝓘(ℝ, E'B) (Chart G_alg') (BorelPoints G_alg' B_alg').subtype 1 X ∈ a'),
      mfderiv 𝓘(ℝ, E'B) 𝓘(ℝ, A') (fun y : (BorelPoints G_alg' B_alg') ↦ (logA' y).toAdd) 1 X =
        c' ⟨mfderiv 𝓘(ℝ, E'B) (Chart G_alg') (BorelPoints G_alg' B_alg').subtype 1 X, hX⟩)
    (rot' : a'.root → ℝ → (cartanFixedSubgroup θ'))
    (hr' : ∀ α, IsNormalizedRootRotation (IG := (Chart G_alg')) (IK := 𝓘(ℝ, E'K))
      (cartanFixedSubgroup θ').subtype (φ' α) (rot' α))
    (hpi' : ∀ α, rot' α Real.pi ∈ (BorelPoints G_alg' B_alg').comap (cartanFixedSubgroup θ').subtype)
    (hconj' : ∀ α (x : (BorelPoints G_alg' B_alg').comap (cartanFixedSubgroup θ').subtype),
      (∀ t : ℝ, rot' α t * (x : (cartanFixedSubgroup θ')) = (x : (cartanFixedSubgroup θ')) * rot' α t) ∨
      (∀ t : ℝ, rot' α t * (x : (cartanFixedSubgroup θ')) = (x : (cartanFixedSubgroup θ')) * rot' α (-t)))
    (Φ' : a'.root → RealCoveringGroup.RealSL 2 →* (RP G_alg'))
    (hΦ' : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G_alg') ∞ (Φ' α))
    (hdΦ' : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G_alg') (Φ' α) 1 X = φ' α (sl2TangentLieEquiv X))
    (hmcomp : ∀ y : (BorelPoints G_alg' B_alg'), (y : (RP G_alg')) ∈ Subgroup.connectedComponentOfOne (RP G_alg') →
      (m' y : (RP G_alg')) ∈ Subgroup.connectedComponentOfOne (RP G_alg'))
    (hμ' : ∀ x : (Subgroup.connectedComponentOfOne (RP G_alg')).comap (cartanFixedSubgroup θ').subtype, μ' (x : (cartanFixedSubgroup θ')) = 1)
    (T : Subobject G_alg) (T' : Subobject G_alg')
    (datum : OriginalSimpleFactorBorelDatum G_alg T B_alg θ a H₀)
    (datum' : OriginalSimpleFactorBorelDatum G_alg' T' B_alg' θ' a' H')
    (hScaleD : ∀ α, s α = if (IsKilling.rootSystem a).IsG2 ∨
      (∀ β, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength β ≤
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength (e α)) then 2 else 1) :
    let Bhat := C.preimage (BorelPoints G_alg B_alg)
    let Khat := C.preimage (cartanFixedSubgroup θ)
    let Mhat := C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg))
    let I := 𝓘(ℝ, EH)
    let I' := (Chart G_alg')
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val H₀)).image
      (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let roots' := (Finset.univ.filter (fun α : a'.root ↦ 0 < α.val H')).image
      (fun α ↦ (α.val : a' →ₗ[ℝ] ℝ).comp c'.symm.toLinearMap)
    let δ' := μ'.comp (Subgroup.inclusion (hM'.le.trans inf_le_right))
    let δ₀ := Representation.trivial ℂ M' ℂ
    let μ₀ := Representation.trivial ℂ (cartanFixedSubgroup θ') ℂ
    let P z := normalizedPrincipalSeries I Bhat Khat m logA δ roots z
    let P' z := normalizedPrincipalSeries I' (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') m' logA' δ' roots' z
    let Q z := normalizedPrincipalSeries I' (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') m' logA' δ₀ roots' z
    let : ∀ z, AddCommGroup (P z).toSubmodule :=
      fun z ↦ Submodule.addCommGroup (R := ℂ) (P z).toSubmodule
    let : ∀ z, AddCommGroup (P' z).toSubmodule :=
      fun z ↦ Submodule.addCommGroup (R := ℂ) (P' z).toSubmodule
    let : ∀ z, AddCommGroup (Q z).toSubmodule :=
      fun z ↦ Submodule.addCommGroup (R := ℂ) (Q z).toSubmodule
    let d z := normalizedPrincipalSeriesLieAction I Bhat Khat m logA δ roots z
    let d' z := normalizedPrincipalSeriesLieAction I' (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') m' logA' δ' roots' z
    let d₀ z := normalizedPrincipalSeriesLieAction I' (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') m' logA' δ₀ roots' z
    let : MulAction (IsKilling.rootSystem a').weylGroup (A' →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a' c'
    let D := c'.symm.trans (D₀.trans c₀)
    (∀ ν : A →ₗ[ℝ] ℂ, (∀ α ∈ Δ.support, 0 ≤ (ν (c₀ (IsKilling.coroot α.val))).im) →
      let ν' := ν.comp D.toLinearMap
      OriginalAlgebraicLeviHypotheses
        G_alg C hC.isTopologicalDoubleCover B_alg θ a c₀ (ν.comp c₀.toLinearMap) Δ H₀ ℓ κ
        G_alg' B_alg' θ' a' c' D₀ Δ' H' logA' μ' G_E G'_E Gℓ_E X_E C_E orig hC_E linear reference
        (IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I Ghat)
          (V := (P ν).toSubmodule) (P ν).toRepresentation (d ν) κ)
        (IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I' (RP G_alg'))
          (V := (P' ν').toSubmodule) (P' ν').toRepresentation (d' ν') μ')) →
    DistinguishedUnitaryShimuraCorrespondence
      (L := GroupLieAlgebra I Ghat) (L' := GroupLieAlgebra I' (RP G_alg'))
      (W := fun ν ↦ (P ν).toSubmodule) (W' := fun ν ↦ (P' ν).toSubmodule)
      D κ (fun ν ↦ (P ν).toRepresentation) d
      μ' (fun ν ↦ (P' ν).toRepresentation) d' := by
  intro Bhat Khat Mhat I I' roots roots' δ' δ₀ μ₀ P P' Q addP addP' addQ d d' d₀ action' D hInductionAndReal
  subst logA
  let logA := ℓ.comp (C.proj.subgroupComap (BorelPoints G_alg B_alg))
  let := addP
  let := addP'
  let := addQ
  let := action'
  have hM : Mhat = Bhat ⊓ Khat := by
    change C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg)) =
      C.preimage (BorelPoints G_alg B_alg) ⊓ C.preimage (cartanFixedSubgroup θ)
    rw [compactCartanIntersection_eq] <;> rfl
  let f : Mhat ≃* Bhat.comap Khat.subtype :=
    (Subgroup.subgroupOfEquivOfLe (hM.le.trans inf_le_right)).symm.trans
      (MulEquiv.subgroupCongr (show Mhat.subgroupOf Khat = Bhat.subgroupOf Khat by
        rw [hM, Subgroup.inf_subgroupOf_right]))
  have hlogM' : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1 :=
    MonoidHom.ext fun z ↦ DFunLike.congr_fun hlogM (f z)
  have hδμ : κ.comp (Subgroup.inclusion (hM.le.trans inf_le_right)) = δ :=
    MonoidHom.ext fun z ↦ (DFunLike.congr_fun hres (f z)).symm.trans (congrArg δ (hret z))
  let : Representation.IsIrreducible δ := by
    rw [← hδμ]
    exact (irreducible_comp_surjective_iff f.toMonoidHom f.surjective
      (κ.comp (Bhat.comap Khat.subtype).subtype)).mpr inferInstance
  have hμsmooth := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance κ
    (LinearEquiv.refl ℂ V)).mp hμ
  have hJ (ν : A →ₗ[ℝ] ℂ) :
      HasDistinguishedJointTypeSubquotient (g := ℂ ⊗[ℝ] GroupLieAlgebra I Ghat)
        (W := (P ν).toSubmodule) κ (P ν).toRepresentation (d ν) :=
    (normalizedPrincipalSeries_properties_of_cartan_retraction
      Bhat Khat Mhat hM m logA hm hlog hret hlogM' b k hBK hb hk δ κ hμsmooth hδμ roots ν).2.2.2
  have hδ' (ν : A' →ₗ[ℝ] ℂ) :=
    hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
      (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') M' hM' hsq' hmeet' m' logA' hm' hlog' hret' hmcomp b' k' hBK' hb' hk' μ' hμ' roots' ν
  have htriv (ν : A' →ₗ[ℝ] ℂ) :=
    hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
      (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') M' hM' hsq' hmeet' m' logA' hm' hlog' hret' hmcomp b' k' hBK' hb' hk' μ₀
        (fun _ ↦ rfl) roots' ν
  let : IsIrreducible δ₀ := trivialComplexRepresentation_irreducible
  have hJ₀ (ν : A' →ₗ[ℝ] ℂ) :
      HasDistinguishedJointTypeSubquotient (g := ℂ ⊗[ℝ] GroupLieAlgebra I' (RP G_alg'))
        (W := (Q ν).toSubmodule) μ₀ (Q ν).toRepresentation (d₀ ν) :=
    (normalizedPrincipalSeries_properties_of_cartan_retraction
      (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') M' hM' m' logA' hm' hlog' hret' hlogM₀ b' k' hBK' hb' hk' δ₀ μ₀
        (fun _ ↦ contMDiff_const) rfl roots' ν).2.2.2
  have hW₀ (α : a'.root) (hα : α ∈ Δ'.support) (ν : A' →ₗ[ℝ] ℂ) :
      let z := weylGroup.ofIdx (IsKilling.rootSystem a') α • ν
      JointCompactTypeSubquotientsEquivalent (g := ℂ ⊗[ℝ] GroupLieAlgebra I' (RP G_alg'))
        (W₁ := (Q ν).toSubmodule) (W₂ := (Q z).toSubmodule)
        μ₀ (Q ν).toRepresentation (d₀ ν) (Q z).toRepresentation (d₀ z) := by
    let B' := BorelPoints G_alg' B_alg'
    let K' := cartanFixedSubgroup θ'
    let L' := ℂ ⊗[ℝ] GroupLieAlgebra I' (RP G_alg')
    have hlogC : logA'.comp (K'.subtype.subgroupComap B') = 1 := by
      apply MonoidHom.ext
      intro u
      let x : M' := ⟨(u : K'), by rw [hM']; exact ⟨u.property, (u : K').property⟩⟩
      exact DFunLike.congr_fun hlogM₀ x
    let Hα := c' ⟨φ' α sl2H, hH' α⟩
    let αC := (Algebra.linearMap ℝ ℂ).comp
      ((α.val : a' →ₗ[ℝ] ℝ).comp c'.symm.toLinearMap)
    let slope : A' →ₗ[ℝ] ℂ := (1 / 2 : ℝ) • αC
    let z := ν Hα
    let ν₀ := ν - z • slope
    let line (w : ℂ) := ν₀ + w • slope
    obtain ⟨_, _, hreflect, hslope, hline⟩ := original_simple_root_normalized_parameter_coordinates
      a' ϑ' ha' φ' hφ' hH' hE' hτ' H' hreg' c' α (hSimple' α hα)
    have hν₀ : ν₀ Hα = 0 := by
      change ν Hα - z * slope Hα = 0
      rw [show slope Hα = 1 from hslope, mul_one, sub_self]
    have hlineη (w : ℂ) : line w - line w Hα • αC = line (-w) := by
      have h := (hreflect (line w)).symm.trans ((hline ν₀ hν₀).1 w)
      simpa only [line, neg_smul, sub_eq_add_neg] using h
    let OddPair (ξ ξ' : A' →ₗ[ℝ] ℂ) : Prop :=
      ∃ c : ℂ, c ≠ 0 ∧
        ∃ T : (Q ξ).toRepresentation.IntertwiningMap (Q ξ').toRepresentation,
          (∀ (X : L') (f : (Q ξ).toSubmodule), T (d₀ ξ X f) = d₀ ξ' X (T f)) ∧
          ∀ (f : (Q ξ).toSubmodule) (g : (Q ξ').toSubmodule) (v : ℂ),
            (∀ u : K', f.val.val (u : RP G_alg') = μ₀ u v) →
            (∀ u : K', g.val.val (u : RP G_alg') = μ₀ u v) → T f = c • g
    have hOdd (n : ℕ) :
        OddPair (line (2 * (n : ℂ) + 1)) (line (-(2 * (n : ℂ) + 1))) := by
      let w : ℂ := 2 * (n : ℂ) + 1
      let ξ := line w
      let ξ' := ξ - ξ Hα • αC
      have hw : ξ Hα = ((2 * n + 1 : ℕ) : ℂ) := by
        change ν₀ Hα + (2 * (n : ℂ) + 1) * slope Hα = _
        rw [hν₀, show slope Hα = 1 from hslope, zero_add, mul_one]
        push_cast
        rfl
      have h : OddPair ξ ξ' := by
        let : DiscreteTopology M' := Finite.instDiscreteTopology
        let : IsTopologicalGroup K' := topologicalGroup_of_lieGroup 𝓘(ℝ, E'K) ∞
        obtain ⟨T, hT, hLie, _, hc, _⟩ := exists_original_simple_root_integral_lie_intertwiner
          B' K' M' hM' hsq' hB' hK' R' hR' hRi' a' ϑ' ha' φ' hφ' hH' hE' hτ' H' hreg'
          hBimage' hsum' m' logA' hm' hlog' c' hlogCartan' b' k' hBK' hb' hk'
          α (hSimple' α hα) (rot' α) (hr' α) (hpi' α) (hconj' α) (Φ' α) (hΦ' α) (hdΦ' α) ξ n hw
        refine ⟨_, hc, T, hLie, ?_⟩
        intro f g v hf hg
        apply Subtype.ext
        apply restrictCoinduced_injective B' K' (normalizedInducingRepresentation m' logA' δ₀ roots' ξ')
          (fun y ↦ ⟨b' y, k' y, hBK' y⟩)
        apply Subtype.ext
        funext u
        change (T f).val.val (u : RP G_alg') =
          (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) * g.val.val (u : RP G_alg')
        rw [hT]
        simp only [hf, hg, μ₀, Representation.trivial_apply]
        exact intervalIntegral.integral_mul_const _ _
      exact Eq.mp (congrArg (OddPair ξ) (hlineη w)) h
    let Comparison (ξ ξ' : A' →ₗ[ℝ] ℂ) : Prop :=
      JointCompactTypeSubquotientsEquivalent
        (g := L') (W₁ := (Q ξ).toSubmodule) (W₂ := (Q ξ').toSubmodule)
        μ₀ (Q ξ).toRepresentation (d₀ ξ) (Q ξ').toRepresentation (d₀ ξ')
    let : IsTopologicalGroup K' := topologicalGroup_of_lieGroup 𝓘(ℝ, E'K) ∞
    let : Representation.IsIrreducible μ₀ := trivialComplexRepresentation_irreducible
    let : Representation.IsIrreducible (μ₀.comp (B'.comap K'.subtype).subtype) :=
      trivialComplexRepresentation_irreducible
    have hComp : Comparison (line z) (line (-z)) :=
      exists_equiv_normalizedPrincipalSeries_compactType_subquotients_of_odd_intertwiners
        B' K' m' logA' hm' hlog' δ₀ μ₀ trivialComplexRepresentation_smooth hlogC rfl
        b' k' hBK' hb' hk' roots' ν₀ slope hOdd z
    have hν : line z = ν := sub_add_cancel ν (z • slope)
    have hdiag : (⟨φ' α sl2H, hH' α⟩ : a') = IsKilling.coroot α.val := Subtype.ext
      (cartan_root_hom_H_eq_coroot a' ϑ' ha' α (φ' α) (hφ' α) (hE' α) (hτ' α))
    have hη := originalComplexInducingParameterAction_reflection a' c' α ν
    rw [← hdiag] at hη
    have hη' := hlineη z
    rw [hν] at hη'
    exact (congrArg₂ Comparison hν (hη'.symm.trans hη.symm)).mp hComp
  have hScalar := scalarComplementarySeries_eq_spherical_of_same_inducing_maps
    (EG := Model G_alg') (EK := E'K) (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ')
    M' m' logA' δ' μ' roots' hmcomp hμ' hδ' htriv
  have hTest (z : A' →ₗ[ℝ] ℂ) :
      IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I' (RP G_alg'))
        (V := (P' z).toSubmodule) (P' z).toRepresentation (d' z) μ' ↔
      IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I' (RP G_alg'))
        (V := (Q z).toSubmodule) (Q z).toRepresentation (d₀ z) μ₀ :=
    Set.ext_iff.mp hScalar z
  have hW' (α : a'.root) (hα : α ∈ Δ'.support) (ν : A' →ₗ[ℝ] ℂ) :
      let z := weylGroup.ofIdx (IsKilling.rootSystem a') α • ν
      IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I' (RP G_alg'))
        (V := (P' z).toSubmodule) (P' z).toRepresentation (d' z) μ' ↔
        IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I' (RP G_alg'))
          (V := (P' ν).toSubmodule) (P' ν).toRepresentation (d' ν) μ' := by
    intro z
    set_option backward.isDefEq.respectTransparency true in
    exact (hTest z).trans
      (((hW₀ α hα ν).unitarizable_iff (L := GroupLieAlgebra I' (RP G_alg'))
        (hJ₀ ν) (hJ₀ z)).symm.trans (hTest ν).symm)
  have hLog : OriginalBorelLogarithmInCompatibleCharts (BorelPoints G_alg B_alg) a c₀ ℓ := by
    intro E _ _ _ _ _ hBase
    have hpB : ContMDiff 𝓘(ℝ, EB) (Chart G_alg) ∞ (C.proj.comp Bhat.subtype) :=
      hC.2.comp hB
    exact originalBorel_logarithm_of_covering C hC.isTopologicalDoubleCover (BorelPoints G_alg B_alg) hBase hpB
      a c₀ ℓ hlog hlogCartan
  have hLog' : OriginalBorelLogarithmInCompatibleCharts (BorelPoints G_alg' B_alg') a' c' logA' := by
    intro E _ _ _ _ _ hBase
    exact originalBorel_logarithm_of_changeOfCharts (BorelPoints G_alg' B_alg') hB' hBase a' c' logA' hlog' hlogCartan'
  have hRestriction [mV : Module ℝ V] [IsScalarTower ℝ ℂ V]
      (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance κ)
      (hl : HasRepresentationLevelAtMost inferInstance κ hs (compactRootVectors hR) (1 / 2)) :
      letI := complexModuleReal V
      letI := complexModuleScalarTower V
      ∃ hs' : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance κ,
        HasRepresentationLevelAtMost inferInstance κ hs' (compactRootVectors hR) (1 / 2) := by
    have hmV : mV = complexModuleReal V :=
      Module.ext' _ _ fun r x ↦ (IsScalarTower.algebraMap_smul ℂ r x).symm
    subst mV
    exact ⟨hs, hl⟩
  obtain ⟨hμ₁, hlevel₁⟩ := hRestriction hμ hlevel
  let coveringUnitary (ν : A →ₗ[ℝ] ℂ) :=
    IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I Ghat)
      (V := (P ν).toSubmodule) (P ν).toRepresentation (d ν) κ
  let linearUnitary (ν' : A' →ₗ[ℝ] ℂ) :=
    IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I' (RP G_alg'))
      (V := (P' ν').toSubmodule) (P' ν').toRepresentation (d' ν') μ'
  have hdominant (ν : A →ₗ[ℝ] ℂ)
      (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (c₀ (IsKilling.coroot α.val))).im) :
      coveringUnitary ν ↔ linearUnitary (ν.comp D.toLinearMap) :=
    originalAlgebraicLevis_dominant_ambientUnitary_iff
      G_alg C hC.isTopologicalDoubleCover B_alg θ a c₀ (ν.comp c₀.toLinearMap) Δ H₀ ℓ κ
      G_alg' B_alg' θ' a' c' D₀ Δ' H' logA' μ' e s t G_E G'_E Gℓ_E X_E C_E orig hC_E linear reference
      (coveringUnitary ν) (linearUnitary (ν.comp D.toLinearMap))
      hLog hLog' hdom (fun α ↦ (hSimple₀ α.val α.property).1) (fun α ↦ (hSimple' α.val α.property).1)
      hΔ hcoroot hroot hScaleD T T' datum datum'
      hs hsi φ rot hR Φ hΦ hdΦ hμ₁ hgen inferInstance hlevel₁ hμ' (hInductionAndReal ν hdom)
  let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
    originalComplexInducingParameterAction a c₀
  let Ψ := IsKilling.rootSystem a
  let F := LinearEquiv.congrLeft ℂ ℂ D.symm
  let coverSeries := {ν : A →ₗ[ℝ] ℂ | coveringUnitary ν}
  let linearSeries := {η : A' →ₗ[ℝ] ℂ | linearUnitary η}
  let linearPreimage := F ⁻¹' linearSeries
  have hInv (U : Set (A →ₗ[ℝ] ℂ))
      (h : ∀ α ∈ Δ.support, ∀ ν, weylGroup.ofIdx Ψ α • ν ∈ U ↔ ν ∈ U)
      (w : Ψ.weylGroup) (ν : A →ₗ[ℝ] ℂ) : w • ν ∈ U ↔ ν ∈ U := by
    have hgen : Subgroup.closure (Set.range fun α : Δ.support ↦ weylGroup.ofIdx Ψ α.val) = ⊤ :=
      (TauCeti.weylGroup_eq_closure_simple Ψ Δ).symm
    have hS : Set.range (fun α : Δ.support ↦ weylGroup.ofIdx Ψ α.val) ⊆
        MulAction.stabilizer Ψ.weylGroup U := by
      rintro _ ⟨α, rfl⟩
      exact MulAction.mem_stabilizer_set.mpr (h α.val α.property)
    exact MulAction.mem_stabilizer_set.mp
      ((Subgroup.closure_le _).mpr hS (hgen.symm ▸ Subgroup.mem_top w)) ν
  have hCover (α : a.root) (hα : α ∈ Δ.support) (ν : A →ₗ[ℝ] ℂ) :
      weylGroup.ofIdx Ψ α • ν ∈ coverSeries ↔ ν ∈ coverSeries := by
    have hφ₀ := (hR.2.2.2.2.2 α).1
    have hdiag : (⟨φ α sl2H, hφ₀.2.2.1⟩ : a) = IsKilling.coroot α.val := Subtype.ext
      (cartan_root_hom_H_eq_coroot a (mulAutDifferential θ hs hsi) ha α (φ α)
        hφ₀.2.1 hφ₀.2.2.2.1 hφ₀.2.2.2.2.2)
    have hη := originalComplexInducingParameterAction_reflection a c₀ α ν
    rw [← hdiag] at hη
    have hReflection := exists_equiv_original_genuine_simple_root_subquotients
      (C := C) (hC := hC) (B := (BorelPoints G_alg B_alg)) (θ := θ)
      hs hsi a ha φ rot hR Φ hΦ hdΦ hAcomm R hlin hlininj hB hK H₀ hreg hBimage
      m hm logA hlog c₀ hlogCartan δ κ hμ hlevel hgen hlogM hres b k hBK hb hk α (hSimple₀ α hα) ν
    change coveringUnitary (weylGroup.ofIdx Ψ α • ν) ↔ coveringUnitary ν
    rw [hη]
    set_option backward.isDefEq.respectTransparency true in
    exact (hReflection.unitarizable_iff (hJ ν) (hJ _)).symm
  have hLinear (α : a.root) (hα : α ∈ Δ.support) (ν : A →ₗ[ℝ] ℂ) :
      weylGroup.ofIdx Ψ α • ν ∈ linearPreimage ↔ ν ∈ linearPreimage := by
    obtain ⟨β, rfl⟩ := e.surjective α
    change linearUnitary ((weylGroup.ofIdx Ψ (e β) • ν).comp D.toLinearMap) ↔
      linearUnitary (ν.comp D.toLinearMap)
    rw [associatedParameterPullback_simple_reflection a a' D₀ c₀ c' (e β) β
      (s β) (t β) (hcoroot β) (hroot β)]
    exact hW' β ((hΔ β).mpr hα) (ν.comp D.toLinearMap)
  have hST : coverSeries = linearPreimage := Set.ext fun ν ↦ by
    obtain ⟨w, hw⟩ := exists_original_weyl_translate_imaginary_dominant a c₀ ν Δ
    exact (hInv coverSeries hCover w ν).symm.trans
      ((hdominant (w • ν) hw).trans (hInv linearPreimage hLinear w ν))
  change Set.BijOn F coverSeries linearSeries
  rw [hST]
  exact F.bijective.bijOn_preimage

end Covering

end Langlands.RealCoveringGroups
