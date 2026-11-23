import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingFamilyCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedParameterOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointRepresentationClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCartanRecovery

import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCharacterEvaluation

/-! # The distinguished family and all infinitesimal characters -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

local instance coveringPseudosphericalFamilyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance coveringPseudosphericalFamilyFiniteLie
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The distinguished constituent of the given normalized family is
the unique irreducible Harish-Chandra module with its compact type and
its infinitesimal character. Every infinitesimal character occurs among
the normalized inducing parameters.

-/
theorem exists_covering_pseudospherical_family_with_surjectivity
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
      Function.Surjective χ ∧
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
  classical
  intro K M Khat Bhat Mhat g Z htri hAction roots
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, EE) ∞
  let : DiscreteTopology Mhat := Finite.instDiscreteTopology
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  have hBK (x : E) : ∃ (b : Bhat) (k : Khat), (b : E) * (k : E) = x :=
    ⟨b x, k x, hprod x⟩
  have hj : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (C.proj.comp Khat.subtype) := hC.2.comp hK
  obtain ⟨pHC, hpHC, hFamily⟩ := exists_covering_inducingFamily_character
    C hC Bhat Khat hB hK hBK a H hreg hBimage c m hm logA hlog hlogCartan R hRs hRi
  choose cartanChar hCartanChar hχ using hFamily
  let χ (ν : A →ₗ[ℝ] ℂ) : Z →ₐ[ℂ] ℂ :=
    (UniversalEnvelopingAlgebra.lift ℂ (cartanChar ν)).comp pHC
  let r := LieEquiv.ofBijective (LieGroups.homLieHom C.proj hC.2) (hC.bijective_mfderiv 1)
  let ahat := a.comap r.toLieHom
  let Hhat : ahat := ⟨r.symm H, show r (r.symm (H : GroupLieAlgebra 𝓘(ℝ, EG) G)) ∈ a from by
    rw [r.apply_symm_apply]
    exact H.property⟩
  let HC := realTensorCartanInclusion ahat Hhat
  have hmap : ahat.map r.toLieHom = a := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hx
      refine ⟨r.symm X, ?_, r.apply_symm_apply X⟩
      change r (r.symm X) ∈ a
      simpa only [r.apply_symm_apply] using hx
  let eA := ((r.ofSubalgebras ahat a hmap).toLinearEquiv).trans c
  let Lhat := GroupLieAlgebra 𝓘(ℝ, EE) E
  let : IsKilling ℝ Lhat := r.symm.isKilling
  let : IsKilling ℂ g := isKilling_complexification
  let : ahat.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
  let : IsTriangularizable ℝ ahat Lhat := isTriangularizable_comap_lieEquiv r a
  let : (complexifiedLieSubalgebra ahat).IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedLieSubalgebra ahat
  have hHhat : r (Hhat : Lhat) = (H : GroupLieAlgebra 𝓘(ℝ, EG) G) :=
    r.apply_symm_apply _
  have hregHat := regular_comap_lieEquiv r a H Hhat hHhat hreg
  have hregC := complexified_cartan_root_regular_of_real ahat Hhat HC rfl hregHat
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
  have hSurj : Function.Surjective χ :=
    exists_normalizedParameter_of_infinitesimalCharacter ahat eA ρ HC hregC pHC hpHC
      cartanChar hCartanChar
  refine ⟨χ, hSurj, ?_, ?_⟩
  · intro ν ν'
    exact original_normalized_infinitesimalCharacters_eq_iff_weylOrbit
      r a H hreg Hhat (r.apply_symm_apply _) eA c.symm
      (fun X ↦ congrArg Subtype.val (c.symm_apply_apply ⟨r X, X.property⟩))
      HC rfl pHC hpHC ν ν' (cartanChar ν) (cartanChar ν') (hCartanChar ν) (hCartanChar ν')
  · intro W _ _ _ _ _ δ hδ hg
    let base := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem a))
    obtain ⟨μ, ⟨hμ, hres, hirr, hlevel⟩, _⟩ :=
      existsUnique_pseudospherical_compact_extension_of_irreducible_cartan
        hR hC.1 hj hneg R hRs hRi base f hf hdf hcomm δ hδ hcartan
        (inferInstance : Module.Finite ℂ W) (Module.finBasis ℂ W).equivFun hgenM
    have hgμ : (preimageCover C K).IsGenuine μ := by
      intro v
      exact (DFunLike.congr_fun (DFunLike.congr_fun hres (preimageCover C M).z) v).trans (hg v)
    refine ⟨μ, hμ, hres, hirr, hgμ, hlevel, ?_⟩
    intro ν P instP d
    have hM : Mhat = Bhat ⊓ Khat := by
      change C.preimage (compactCartanIntersection θ B) = _
      rw [compactCartanIntersection_eq]
      rfl
    let : Representation.IsIrreducible δ := hδ.1
    have hμs := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance μ (LinearEquiv.refl ℂ W)).mp hμ
    obtain ⟨_, _, _, hJ⟩ := normalizedPrincipalSeries_properties_of_cartan_retraction
      Bhat Khat Mhat hM m logA hm hlog hret hlogM b k hprod hb hk δ μ hμs hres roots ν
    have hlogz : logA (preimageCover C B).z = 1 :=
      DFunLike.congr_fun hlogM (preimageCover C M).z
    have hPg : (preimageCover C K).IsGenuine P.toRepresentation :=
      isGenuine_normalizedPrincipalSeries_of_logarithm_eq_one 𝓘(ℝ, EE) C B K M
        ((compactCartanIntersection_eq θ B).le.trans inf_le_left) m hret logA hlogz δ hg roots ν
    have hdχ : HasInfinitesimalCharacter d (χ ν) := hχ ν W δ
    have hJP : IsDistinguishedHarishChandraAtInfinitesimalCharacter
        (EK := EK) (V := P.toSubmodule) C K hJ (χ ν) :=
      normalized_distinguished_harishChandra_at_infinitesimalCharacter C B K M
        m logA δ roots ν hK hBK μ (χ ν) hPg hdχ hJ
    refine ⟨hJ, hJP, ?_, ?_⟩
    · intro τ _ _ hτ hτirr hτJ
      let : Representation.IsIrreducible
          (τ.ρ.comp (Subgroup.inclusion (hM.le.trans inf_le_right))) := hτirr
      exact nonempty_equiv_inducingType_of_distinguishedJointRepresentation
        Bhat Khat Mhat hM m logA hm hlog hret hlogM b k hprod hb hk δ roots ν
        τ.ρ hτ μ hJ hτJ
    · intro Y _ _ hYs hYhc hYχ hYμ
      let X : JointRepresentation.{u} Khat g := distinguishedJointRepresentation (V := P.toSubmodule) hJ
      let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
      let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
      let : IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V := hJP.1
      let : IsSimpleModule (jointActionAlgebra Y.compactAction Y.lieAction) Y.V := hYs
      have hreflect (α : a.root) : ∃ t : Khat, ∀ X : a,
          LieGroups.lieAdjoint (I := 𝓘(ℝ, EG)) (C.proj (t : E)) X =
            (X : GroupLieAlgebra 𝓘(ℝ, EG) G) - α.1 X • (IsKilling.coroot α.1 : GroupLieAlgebra 𝓘(ℝ, EG) G) := by
        refine ⟨rot α (Real.pi / 2), fun X ↦ ?_⟩
        let hφ := (hR.2.2.2.2.2 α).1
        have he := normalizedQuarterRotation_lieAdjoint_cartan_of_faithful R hRs hRi hneg
          hφ (hR.2.2.2.2.2 α).2.1 (f α) (hf α) (hdf α) X
        rw [cartan_root_hom_H_eq_coroot a (mulAutDifferential θ hs hsi) hneg α
          (φ α) hφ.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2] at he
        exact he
      have hμirr : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
          (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right)))) := by
        change Representation.IsIrreducible (μ.comp (coveredCartanInclusion hR))
        rw [hres]
        exact hδ.1
      obtain ⟨j, hjne⟩ := hJP.2.2.2.2
      obtain ⟨j', hjne'⟩ := hYμ
      exact exists_jointEquiv_of_covering_pseudospherical_harishChandra
        C hC B θ hs hsi hcartan hj a hR.2.2.2.1 hcomm hneg H hH hreg R hRs hRi hRθ hreflect μ hμ hμirr
        X.compactAction X.lieAction Y.compactAction Y.lieAction hJP.2.1 hYhc j j' hjne hjne' (χ ν) hJP.2.2.2.1 hYχ

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_covering_pseudospherical_family_with_surjectivity
