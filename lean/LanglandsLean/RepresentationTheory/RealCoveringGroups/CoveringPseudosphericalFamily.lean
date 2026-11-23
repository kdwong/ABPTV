import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalParametrization

/-! # The distinguished family at fixed infinitesimal character -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] coveringPseudosphericalFamilyRegularity
  coveringPseudosphericalFamilyFiniteLie

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The distinguished constituent of the given normalized family is
the unique irreducible Harish-Chandra module with its compact type and
its infinitesimal character.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_covering_pseudospherical_family
    {EG EE EB EK ET G A : Type*} {E : Type u}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [T2Space E] [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [LieAlgebra.IsSimple ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, EE)) C)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ) (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    [ChartedSpace EB (C.preimage B)] [LieGroup 𝓘(ℝ, EB) ∞ (C.preimage B)]
    [ChartedSpace EK (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [Finite (C.preimage (compactCartanIntersection θ B))]
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EE) ∞ (C.preimage B).subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EE) ∞ (C.preimage (cartanFixedSubgroup θ)).subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    (hcartan : IsCartanInvolution (mulAutDifferential θ hs hsi))
    (hneg : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → C.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hgenM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (hcomm : ∀ x y : borelThetaIntersection θ B, Commute (x : G) (y : G))
    {n : ℕ} (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hRs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ x, (R (θ x) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R x)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a)
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (C.proj.comp (C.preimage B).subtype)).toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (c : a ≃ₗ[ℝ] A) (m : C.preimage B →* C.preimage (compactCartanIntersection θ B))
    (hm : Continuous m) (logA : C.preimage B →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : C.preimage B ↦ (logA x).toAdd))
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) (C.preimage B))
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun x : C.preimage B ↦ (logA x).toAdd) 1 Y =
        c ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y, hY⟩)
    (hret : ∀ x : C.preimage (compactCartanIntersection θ B), m (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_left)) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_left))) = 1)
    (b : E → C.preimage B) (k : E → C.preimage (cartanFixedSubgroup θ))
    (hb : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EB) ∞ b) (hk : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EK) ∞ k)
    (hprod : ∀ x, (b x : E) * (k x : E) = x) :
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ B
    let Khat := C.preimage K
    let Bhat := C.preimage B
    let Mhat := C.preimage M
    let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EE) E
    let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
    let : IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) := hR.2.2.2.2.1
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ∃ χ : (A →ₗ[ℝ] ℂ) → (Z →ₐ[ℂ] ℂ),
      (∀ ν ν', χ ν = χ ν' ↔ ∃ w : (IsKilling.rootSystem a).weylGroup, ν = w • ν') ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
        [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
        (δ : Representation ℂ Mhat W), IsPseudosphericalMType hR δ →
        (preimageCover C M).IsGenuine δ →
        ∃ μ : Representation ℂ Khat W,
          ∃ hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μ,
            μ.comp (coveredCartanInclusion hR) = δ ∧
            Representation.IsIrreducible μ ∧
            (preimageCover C K).IsGenuine μ ∧
            HasRepresentationLevelAtMost inferInstance μ hμ (compactRootVectors hR) (1 / 2) ∧
            ∀ ν : A →ₗ[ℝ] ℂ,
              let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA δ roots ν
              let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
              let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA δ roots ν
              ∃ hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ P.toRepresentation d,
                IsDistinguishedHarishChandraAtInfinitesimalCharacter (EK := EK) (V := P.toSubmodule) C K hJ (χ ν) ∧
                (∀ (τ : FDRep ℂ Khat),
                  let : Module ℝ τ := Module.restrictScalars ℝ ℂ τ
                  let : IsScalarTower ℝ ℂ τ := IsScalarTower.restrictScalars ℝ ℂ τ
                  IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ τ) τ.ρ →
                  Representation.IsIrreducible (τ.ρ.comp (coveredCartanInclusion hR)) →
                  (∃ j : Representation.IntertwiningMap τ.ρ
                    (distinguishedJointRepresentation (V := P.toSubmodule) hJ).compactAction, j ≠ 0) →
                  Nonempty (Representation.Equiv (τ.ρ.comp (coveredCartanInclusion hR)) δ)) ∧
                ∀ Y : JointRepresentation.{u} Khat g,
                  let : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
                  let : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
                  IsSimpleModule (jointActionAlgebra Y.compactAction Y.lieAction) Y.V →
                  IsHarishChandraModule (IG := 𝓘(ℝ, EE)) (IK := 𝓘(ℝ, EK))
                    Khat.subtype Y.compactAction Y.lieAction →
                  HasInfinitesimalCharacter Y.lieAction (χ ν) →
                  (∃ j : μ.IntertwiningMap Y.compactAction, j ≠ 0) → (distinguishedJointRepresentation (V := P.toSubmodule) hJ).IsIsomorphic Y := by
  obtain ⟨χ, _, hOrbit, hFamily⟩ := exists_covering_pseudospherical_family_with_surjectivity
    C hC B θ hs hsi hB hK a hcartan hneg φ rot hR f hf hdf hgenM hcomm R hRs hRi hRθ
    H hH hreg hBimage c m hm logA hlog hlogCartan hret hlogM b k hb hk hprod
  exact ⟨χ, hOrbit, hFamily⟩

end Langlands.RealCoveringGroups
