import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingFamilyCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedParameterOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointRepresentationClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCartanRecovery

import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalParametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IrreducibleHarishChandraCharacter

/-! # Exhaustion by normalized covering constituents -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance coveringPseudosphericalExhaustionRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private local instance coveringPseudosphericalExhaustionFiniteLie
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Every irreducible Harish-Chandra module containing the prescribed extension
of a genuine pseudospherical inducing type is a normalized distinguished
constituent at some complex parameter. -/
theorem exists_covering_pseudospherical_exhaustive_family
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
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
      [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
      (δ : Representation ℂ Mhat W), IsPseudosphericalMType hR δ →
      (preimageCover C M).IsGenuine δ →
      ∃ (μ : Representation ℂ Khat W)
        (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μ),
        μ.comp (coveredCartanInclusion hR) = δ ∧
        Representation.IsIrreducible μ ∧ (preimageCover C K).IsGenuine μ ∧
        HasRepresentationLevelAtMost inferInstance μ hμ (compactRootVectors hR) (1 / 2) ∧
        ∃ J : (A →ₗ[ℝ] ℂ) → JointRepresentation.{u} Khat g,
          (∀ ν : A →ₗ[ℝ] ℂ,
            let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA δ roots ν
            let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
            let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA δ roots ν
            ∃ hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule)
                μ P.toRepresentation d,
              J ν = distinguishedJointRepresentation (V := P.toSubmodule) hJ) ∧
          ∀ Y : JointRepresentation.{u} Khat g,
            let : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
            let : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
            IsSimpleModule (jointActionAlgebra Y.compactAction Y.lieAction) Y.V →
            IsHarishChandraModule (IG := 𝓘(ℝ, EE)) (IK := 𝓘(ℝ, EK))
              Khat.subtype Y.compactAction Y.lieAction →
            (∃ j : μ.IntertwiningMap Y.compactAction, j ≠ 0) →
            ∃ ν, (J ν).IsIsomorphic Y := by
  classical
  intro K M Khat Bhat Mhat g Z htri hAction roots W _ _ _ _ _ δ hδ hg
  obtain ⟨χ, hSurj, _, hFamily⟩ := exists_covering_pseudospherical_family_with_surjectivity
    C hC B θ hs hsi hB hK a hcartan hneg φ rot hR f hf hdf hgenM hcomm R hRs hRi hRθ
    H hH hreg hBimage c m hm logA hlog hlogCartan hret hlogM b k hb hk hprod
  obtain ⟨μ, hμ, hres, hirr, hgen, hlev, hJ⟩ := hFamily W δ hδ hg
  let P ν := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA δ roots ν
  let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
    fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
  let J (ν : A →ₗ[ℝ] ℂ) : JointRepresentation.{u} Khat g :=
    distinguishedJointRepresentation (V := (P ν).toSubmodule) (Classical.choose (hJ ν))
  refine ⟨μ, hμ, hres, hirr, hgen, hlev, J, fun ν ↦ ⟨Classical.choose (hJ ν), rfl⟩, ?_⟩
  intro Y _ _ hYs hYhc hYμ
  let : IsSimpleModule (jointActionAlgebra Y.compactAction Y.lieAction) Y.V := hYs
  obtain ⟨ψ, hψ⟩ := exists_infinitesimalCharacter_of_simple_harishChandra
    Khat.subtype Y.compactAction Y.lieAction hYhc
  obtain ⟨ν, hν⟩ := hSurj ψ
  have hχ : HasInfinitesimalCharacter Y.lieAction (χ ν) := hν.symm ▸ hψ
  exact ⟨ν, (Classical.choose_spec (hJ ν)).2.2 Y hYs hYhc hχ hYμ⟩

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_covering_pseudospherical_exhaustive_family
