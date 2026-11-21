import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGenuineSimpleRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalSimpleRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalInducingParameterWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarSphericalComplementarySeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport

/-! # Simple reflections of the original normalized inducing families -/

noncomputable section

open LieAlgebra LieModule
open Representation
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalRootFiniteDimensional genuineReflectionRegularity

section Covering

variable {EG EH EB EK ET G Ghat A V D : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [CompleteSpace EH] [FiniteDimensional ℝ EH]
  [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
  [ChartedSpace EH Ghat] [LieGroup 𝓘(ℝ, EH) ∞ Ghat]
  [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
  (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
  (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, EH)) (IG := 𝓘(ℝ, EG)) C)
  (B : Subgroup G) (θ : MulAut G)

variable [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB (C.preimage B)] [LieGroup 𝓘(ℝ, EB) ∞ (C.preimage B)]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [ChartedSpace EK (C.preimage (cartanFixedSubgroup θ))] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage (cartanFixedSubgroup θ))] [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
  [ChartedSpace ET (borelThetaIntersection θ B)]
  [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
  [Finite (C.preimage (compactCartanIntersection θ B))]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

include hC in
set_option backward.isDefEq.respectTransparency false in
/-- The original simple reflection identifies the genuine distinguished
subquotients at the two reflected inducing parameters.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem original_genuine_simpleReflection_subquotients
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    (ha : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) G) = -X)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (Φ : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (Φ α))
    (hdΦ : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (Φ α) 1 X = φ α (sl2TangentLieEquiv X))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (R : G →* Dˣ) (hlin : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R) (hlininj : Function.Injective R)
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (C.preimage B).subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EH) ∞ (C.preimage (cartanFixedSubgroup θ)).subtype)
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (C.proj.comp (C.preimage B).subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : (C.preimage B) →* (C.preimage (compactCartanIntersection θ B))) (hm : Continuous m) (logA : (C.preimage B) →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : (C.preimage B) ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) (C.preimage B))
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : (C.preimage B) ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y, hY⟩)
    (δ : Representation ℂ (C.preimage (compactCartanIntersection θ B)) V) (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)

    [Representation.IsIrreducible μ]
    [Representation.IsIrreducible (μ.comp
      ((C.preimage B).comap (C.preimage (cartanFixedSubgroup θ)).subtype).subtype)]
    [Nontrivial V]
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) μ)
    (hlevel : HasRepresentationLevelAtMost inferInstance μ hμ (compactRootVectors hR) (1 / 2))
    (hgen : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ)
    (hlogM : logA.comp ((C.preimage (cartanFixedSubgroup θ)).subtype.subgroupComap (C.preimage B)) = 1)
    (hres : δ.comp (m.comp ((C.preimage (cartanFixedSubgroup θ)).subtype.subgroupComap (C.preimage B))) = μ.comp ((C.preimage B).comap (C.preimage (cartanFixedSubgroup θ)).subtype).subtype)
    (b : Ghat → (C.preimage B)) (k : Ghat → (C.preimage (cartanFixedSubgroup θ))) (hBK : ∀ g, (b g : Ghat) * (k g : Ghat) = g)
    (hb : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EB) ∞ b) (hk : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EK) ∞ k)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (ν : A →ₗ[ℝ] ℂ) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let : IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) := hR.2.2.2.2.1
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c₀
    let η := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α • ν
    let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EH) Ghat
    let P := fun ξ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) m logA δ roots ξ
    let ρ := fun ξ ↦ (P ξ).toRepresentation
    let d := fun ξ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) m logA δ roots ξ
    JointCompactTypeSubquotientsEquivalent
      (g := L) (W₁ := (P ν).toSubmodule) (W₂ := (P η).toSubmodule)
      μ (ρ ν) (d ν) (ρ η) (d η) := by
  intro roots htri act η L P ρ d
  let := htri
  let := act
  have hφ := (hR.2.2.2.2.2 α).1
  have hdiag : (⟨φ α sl2H, hφ.2.2.1⟩ : a) = IsKilling.coroot α.val := Subtype.ext
    (cartan_root_hom_H_eq_coroot a (mulAutDifferential θ hs hsi) ha α (φ α)
      hφ.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2)
  have hη := originalComplexInducingParameterAction_reflection a c₀ α ν
  rw [← hdiag] at hη
  let Q (z : A →ₗ[ℝ] ℂ) := JointCompactTypeSubquotientsEquivalent
    (g := L) (W₁ := (P ν).toSubmodule) (W₂ := (P z).toSubmodule) μ (ρ ν) (d ν) (ρ z) (d z)
  change Q (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α • ν)
  rw [hη]
  exact exists_equiv_original_genuine_simple_root_subquotients
    (C := C) (hC := hC) (B := B) (θ := θ)
    hs hsi a ha φ rot hR Φ hΦ hdΦ hAcomm R hlin hlininj hB hK H₀ hreg hBimage
    m hm logA hlog c₀ hlogCartan δ μ hμ hlevel hgen hlogM hres b k hBK hb hk α hSimple ν

end Covering

set_option backward.isDefEq.respectTransparency false in
/-- The original simple reflection identifies the spherical distinguished
subquotients at the two reflected inducing parameters.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_spherical_simpleReflection_subquotients
    {EG EB EK G A D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hφ : ∀ β, φ β ≠ 0) (hH : ∀ β, φ β sl2H ∈ a)
    (hE : ∀ β, φ β sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G) (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (hsum : Function.Surjective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c₀
    let η := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α • ν
    let P := fun ξ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ξ
    let d := fun ξ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ξ
    JointCompactTypeSubquotientsEquivalent
      (g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G)
      (W₁ := (P ν).toSubmodule) (W₂ := (P η).toSubmodule)
      (Representation.trivial ℂ K ℂ) (P ν).toRepresentation (d ν)
      (P η).toRepresentation (d η) := by
  intro roots act η P d
  let := act
  have hdiag : (⟨φ α sl2H, hH α⟩ : a) = IsKilling.coroot α.val := Subtype.ext
    (cartan_root_hom_H_eq_coroot a ϑ ha α (φ α) (hφ α) (hE α) (hτ α))
  have hη := originalComplexInducingParameterAction_reflection a c₀ α ν
  rw [← hdiag] at hη
  let Q (z : A →ₗ[ℝ] ℂ) := JointCompactTypeSubquotientsEquivalent
    (g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G)
    (W₁ := (P ν).toSubmodule) (W₂ := (P z).toSubmodule)
    (Representation.trivial ℂ K ℂ) (P ν).toRepresentation (d ν) (P z).toRepresentation (d z)
  change Q (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α • ν)
  rw [hη]
  exact jointCompactTypeSubquotientsEquivalent_original_spherical_simpleReflection
    B K M hM hsq hB hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage hsum
    m logA hm hlog c₀ hlogCartan b k hBK hb hk α hSimple r hr hpi hconj Φ hΦ hdΦ ν

set_option maxHeartbeats 1200000 in
/-- The simple-reflection comparison for the spherical constituent
implies the same unitarity comparison for an arbitrary original
linear pseudospherical character.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_scalar_unitarity_iff_of_spherical_subquotients
    {EG EK G A : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) [CompactSpace K]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M ℂ) (μ : Representation ℂ K ℂ)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (hmcomp : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    (hμ : ∀ x : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (x : K) = 1)
    (hδ : ∀ ν : A →ₗ[ℝ] ℂ, HasSphericalDistinguishedPrincipalSeriesRestriction
      (EG := EG) (EK := EK) B K M m logA δ μ roots ν)
    (htriv : ∀ ν : A →ₗ[ℝ] ℂ, HasSphericalDistinguishedPrincipalSeriesRestriction
      (EG := EG) (EK := EK) B K M m logA (Representation.trivial ℂ M ℂ)
        (Representation.trivial ℂ K ℂ) roots ν)
    (ν η : A →ₗ[ℝ] ℂ) :
    let I := 𝓘(ℝ, EG)
    let μ₀ := Representation.trivial ℂ K ℂ
    let δ₀ := Representation.trivial ℂ M ℂ
    let P z := normalizedPrincipalSeries I B K m logA δ roots z
    let Q z := normalizedPrincipalSeries I B K m logA δ₀ roots z
    let : ∀ z, AddCommGroup (P z).toSubmodule :=
      fun z ↦ Submodule.addCommGroup (R := ℂ) (P z).toSubmodule
    let : ∀ z, AddCommGroup (Q z).toSubmodule :=
      fun z ↦ Submodule.addCommGroup (R := ℂ) (Q z).toSubmodule
    let d z := normalizedPrincipalSeriesLieAction I B K m logA δ roots z
    let d₀ z := normalizedPrincipalSeriesLieAction I B K m logA δ₀ roots z
    (∀ z, HasDistinguishedJointTypeSubquotient (g := ℂ ⊗[ℝ] GroupLieAlgebra I G)
      (W := (Q z).toSubmodule) μ₀ (Q z).toRepresentation (d₀ z)) →
    JointCompactTypeSubquotientsEquivalent (g := ℂ ⊗[ℝ] GroupLieAlgebra I G)
      (W₁ := (Q ν).toSubmodule) (W₂ := (Q η).toSubmodule) μ₀ (Q ν).toRepresentation (d₀ ν)
      (Q η).toRepresentation (d₀ η) →
    (IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I G)
      (V := (P ν).toSubmodule) (P ν).toRepresentation (d ν) μ ↔
      IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I G)
        (V := (P η).toSubmodule) (P η).toRepresentation (d η) μ) := by
  intro I μ₀ δ₀ P Q addP addQ d d₀ hJ hcomp
  let := addP
  let := addQ
  have hCS := scalarComplementarySeries_eq_spherical_of_same_inducing_maps
    B K M m logA δ μ roots hmcomp hμ hδ htriv
  have htest (z : A →ₗ[ℝ] ℂ) :
      IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I G)
        (V := (P z).toSubmodule) (P z).toRepresentation (d z) μ ↔
        IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I G)
          (V := (Q z).toSubmodule) (Q z).toRepresentation (d₀ z) μ₀ := by
    exact Set.ext_iff.mp hCS z
  exact (htest ν).trans
    ((hcomp.unitarizable_iff (L := GroupLieAlgebra I G) (hJ ν) (hJ η)).trans (htest η).symm)

end Langlands.RealCoveringGroups
