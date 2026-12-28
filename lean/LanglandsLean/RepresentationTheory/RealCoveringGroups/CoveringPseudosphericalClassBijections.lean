import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalCompactMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingFamilyCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalUniqueness
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.OriginalNormalizedParameterOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCartanRecovery
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.NormalizedParameterEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.IrreducibleHarishChandraCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalHarishChandraClasses
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.DistinguishedOccurrenceClasses

/-! # Parameters, exhaustion and class bijections of the normalized family -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

private theorem genuine_rational_constituent
    {G E EG EK U : Type*} {V : Type u} [Group G] [Group E] [TopologicalSpace E] [T2Space E]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG E] [LieGroup 𝓘(ℝ, EG) ∞ E]
    {C : RealCoveringGroup.AlgebraicDoubleCover G E} {K : Subgroup G}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK (C.preimage K)] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {μ : Representation ℂ (C.preimage K) U} {ρ : Representation ℂ (C.preimage K) V}
    {d : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) E) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {hJ : HasDistinguishedJointTypeSubquotient μ ρ d}
    (h : IsGenuineHarishChandraJointConstituent (EK := EK) (V := V) C K hJ)
    (D : ComplexifiedPair (IG := 𝓘(ℝ, EG)) (IC := 𝓘(ℝ, EK)) (C.preimage K).subtype)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) E)) →ₐ[ℂ] ℂ)
    (hc : HasInfinitesimalCharacter d χ) :
    ∃ X : JointRepresentation.{u} D.K (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) E),
      X.restrictGroup D.r = distinguishedJointRepresentation (V := V) hJ ∧
      IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V ∧
      IsHarishChandraModule D.pair X.compactAction X.lieAction ∧
      (preimageCover C K).IsGenuine (X.compactAction.comp D.r) ∧
      HasInfinitesimalCharacter X.lieAction χ ∧
      ∃ j : μ.IntertwiningMap (X.compactAction.comp D.r), j ≠ 0 := by
  let T := distinguishedJointRepresentation (V := V) hJ
  refine (h.2.2.2.2 D).exists.elim fun π ext ↦ ?_
  have he : π.comp D.r = T.compactAction := ext.2
  have hs : IsSimpleModule (jointActionAlgebra π T.lieAction) T.V := by
    apply (D.compact.dense.simple_iff ext.1.1.1 T.lieAction).mp
    rw [he]
    exact h.1
  refine ⟨⟨T.V, π, T.lieAction⟩, ?_, hs, ext.1, ?_, h.2.2.2.1 χ hc, ?_⟩
  · change JointRepresentation.mk T.V (π.comp D.r) T.lieAction = T
    rw [he]
  · change (preimageCover C K).IsGenuine (π.comp D.r)
    rw [he]
    exact h.2.1
  · change ∃ j : μ.IntertwiningMap (π.comp D.r), j ≠ 0
    rw [he]
    exact h.2.2.1

variable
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
  (hprod : ∀ x, (b x : E) * (k x : E) = x)
include hC hB hK hcartan hneg hf hdf hgenM hcomm hRs hRi hRθ hH hreg hBimage
  hm hlog hlogCartan hret hlogM hb hk hprod

set_option maxHeartbeats 2300000 in
/-- The distinguished constituent of the given normalized family is
the unique irreducible Harish-Chandra module with its compact type and
its infinitesimal character. Every infinitesimal character occurs among
the normalized inducing parameters.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_covering_pseudospherical_family_with_surjectivity :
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
    ∀ L : ComplexifiedPair (IG := 𝓘(ℝ, EE)) (IC := 𝓘(ℝ, EK)) Khat.subtype,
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
              ∃ (hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ P.toRepresentation d)
                (X : JointRepresentation.{u} L.K g),
                X.restrictGroup L.r = distinguishedJointRepresentation (V := P.toSubmodule) hJ ∧
                (IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V ∧
                  IsHarishChandraModule L.pair X.compactAction X.lieAction ∧
                  (preimageCover C K).IsGenuine (X.compactAction.comp L.r) ∧
                  HasInfinitesimalCharacter X.lieAction (χ ν) ∧
                  ∃ j : μ.IntertwiningMap (X.compactAction.comp L.r), j ≠ 0) ∧
                (∀ (τ : FDRep ℂ Khat),
                  let : Module ℝ τ := Module.restrictScalars ℝ ℂ τ
                  let : IsScalarTower ℝ ℂ τ := IsScalarTower.restrictScalars ℝ ℂ τ
                  IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ τ) τ.ρ →
                  Representation.IsIrreducible (τ.ρ.comp (coveredCartanInclusion hR)) →
                  (∃ j : Representation.IntertwiningMap τ.ρ
                    (distinguishedJointRepresentation (V := P.toSubmodule) hJ).compactAction, j ≠ 0) →
                  Nonempty (Representation.Equiv (τ.ρ.comp (coveredCartanInclusion hR)) δ)) ∧
                ∀ Y : JointRepresentation.{u} L.K g,
                  IsSimpleModule (jointActionAlgebra Y.compactAction Y.lieAction) Y.V →
                  IsHarishChandraModule L.pair Y.compactAction Y.lieAction →
                  HasInfinitesimalCharacter Y.lieAction (χ ν) →
                  (∃ j : μ.IntertwiningMap (Y.compactAction.comp L.r), j ≠ 0) → X.IsIsomorphic Y := by
  classical
  intro K M Khat Bhat Mhat g Z htri hAction roots L
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, EE) ∞
  let : DiscreteTopology Mhat := Finite.instDiscreteTopology
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  have hBK (x : E) : ∃ (b : Bhat) (k : Khat), (b : E) * (k : E) = x :=
    ⟨b x, k x, hprod x⟩
  have hj : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (C.proj.comp Khat.subtype) := hC.2.comp hK
  refine (exists_covering_inducingFamily_character.{0}
    C hC Bhat Khat hB hK hBK a H hreg hBimage c m hm logA hlog hlogCartan R hRs hRi).elim fun pHC h ↦ ?_
  have hpHC := h.1
  have hFamily := h.2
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
    have hExt := existsUnique_pseudospherical_compact_extension_of_irreducible_cartan
      hR hC.1 hj hneg R hRs hRi base f hf hdf hcomm δ hδ hcartan
      (inferInstance : Module.Finite ℂ W) (Module.finBasis ℂ W).equivFun hgenM
    refine hExt.exists.elim fun μ h ↦ h.elim fun hμ h ↦ ?_
    have hres := h.1
    have hgμ : (preimageCover C K).IsGenuine μ := by
      intro v
      exact (DFunLike.congr_fun (DFunLike.congr_fun hres (preimageCover C M).z) v).trans (hg v)
    refine ⟨μ, hμ, hres, h.2.1, hgμ, h.2.2, ?_⟩
    intro ν P instP d
    have hM : Mhat = Bhat ⊓ Khat := by
      change C.preimage (compactCartanIntersection θ B) = _
      rw [compactCartanIntersection_eq]
      rfl
    let : Representation.IsIrreducible δ := hδ.1
    have hμs := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance μ (LinearEquiv.refl ℂ W)).mp hμ
    have hJ := (normalizedPrincipalSeries_properties_of_cartan_retraction
      Bhat Khat Mhat hM m logA hm hlog hret hlogM b k hprod hb hk δ μ hμs hres roots ν).2.2.2
    have hlogz : logA (preimageCover C B).z = 1 :=
      DFunLike.congr_fun hlogM (preimageCover C M).z
    have hPg : (preimageCover C K).IsGenuine P.toRepresentation :=
      isGenuine_normalizedPrincipalSeries_of_logarithm_eq_one 𝓘(ℝ, EE) C B K M
        ((compactCartanIntersection_eq θ B).le.trans inf_le_left) m hret logA hlogz δ hg roots ν
    have hdχ : HasInfinitesimalCharacter d (χ ν) := hχ ν W δ
    have hJP := normalized_distinguished_harishChandra_at_infinitesimalCharacter
      (EK := EK) C B K M m logA δ roots ν hBK μ hPg hJ
    refine (genuine_rational_constituent hJP L (χ ν) hdχ).elim fun X hX ↦ ?_
    refine ⟨hJ, X, hX.1, hX.2, ?_, ?_⟩
    · intro τ _ _ hτ hτirr hτJ
      let : Representation.IsIrreducible
          (τ.ρ.comp (Subgroup.inclusion (hM.le.trans inf_le_right))) := hτirr
      exact nonempty_equiv_inducingType_of_distinguishedJointRepresentation
        Bhat Khat Mhat hM m logA hm hlog hret hlogM b k hprod hb hk δ roots ν
        τ.ρ hτ μ hJ hτJ
    · intro Y hYs hYhc hYχ hYμ
      let : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
      let : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
      let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
      let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
      let : IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V := hX.2.1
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
      obtain ⟨j, hjne⟩ := hX.2.2.2.2.2
      obtain ⟨j', hjne'⟩ := hYμ
      exact exists_jointEquiv_of_covering_pseudospherical_harishChandra
        C hC B θ hs hsi hcartan hj a hR.2.2.2.1 hcomm hneg H hH hreg R hRs hRi hRθ hreflect μ hμ hμirr
        L X.compactAction X.lieAction Y.compactAction Y.lieAction hX.2.2.1 hYhc j j' hjne hjne' (χ ν) hX.2.2.2.2.1 hYχ

set_option maxHeartbeats 2300000 in
/-- Every irreducible Harish-Chandra module containing the prescribed extension
of a genuine pseudospherical inducing type is a normalized distinguished
constituent at some complex parameter. -/
theorem exists_covering_pseudospherical_exhaustive_family :
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ B
    let Khat := C.preimage K
    let Bhat := C.preimage B
    let Mhat := C.preimage M
    let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EE) E
    let : IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) := hR.2.2.2.2.1
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ∀ (L : ComplexifiedPair (IG := 𝓘(ℝ, EE)) (IC := 𝓘(ℝ, EK)) Khat.subtype)
      (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
      [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
      (δ : Representation ℂ Mhat W), IsPseudosphericalMType hR δ →
      (preimageCover C M).IsGenuine δ →
      ∃ (μ : Representation ℂ Khat W)
        (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μ),
        μ.comp (coveredCartanInclusion hR) = δ ∧
        Representation.IsIrreducible μ ∧ (preimageCover C K).IsGenuine μ ∧
        HasRepresentationLevelAtMost inferInstance μ hμ (compactRootVectors hR) (1 / 2) ∧
        ∃ J : (A →ₗ[ℝ] ℂ) → JointRepresentation.{u} L.K g,
          (∀ ν : A →ₗ[ℝ] ℂ,
            let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA δ roots ν
            let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
            let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA δ roots ν
            ∃ hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule)
                μ P.toRepresentation d,
              (J ν).restrictGroup L.r = distinguishedJointRepresentation (V := P.toSubmodule) hJ) ∧
          ∀ Y : JointRepresentation.{u} L.K g,
            IsSimpleModule (jointActionAlgebra Y.compactAction Y.lieAction) Y.V →
            IsHarishChandraModule L.pair Y.compactAction Y.lieAction →
            (∃ j : μ.IntertwiningMap (Y.compactAction.comp L.r), j ≠ 0) →
            ∃ ν, (J ν).IsIsomorphic Y := by
  classical
  intro K M Khat Bhat Mhat g htri roots L W _ _ _ _ _ δ hδ hg
  obtain ⟨χ, hSurj, _, hFamily⟩ := exists_covering_pseudospherical_family_with_surjectivity
    C hC B θ hs hsi hB hK a hcartan hneg φ rot hR f hf hdf hgenM hcomm R hRs hRi hRθ
    H hH hreg hBimage c m hm logA hlog hlogCartan hret hlogM b k hb hk hprod L
  obtain ⟨μ, hμ, hres, hirr, hgen, hlev, hJ⟩ := hFamily W δ hδ hg
  choose witness hw using hJ
  choose J hJ using hw
  refine ⟨μ, hμ, hres, hirr, hgen, hlev, J, fun ν ↦ ⟨witness ν, (hJ ν).1⟩, ?_⟩
  intro Y hYs hYhc hYμ
  let : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
  let : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
  let : IsSimpleModule (jointActionAlgebra Y.compactAction Y.lieAction) Y.V := hYs
  obtain ⟨ψ, hψ⟩ := exists_infinitesimalCharacter_of_simple_harishChandra
    L Y.compactAction Y.lieAction hYhc
  obtain ⟨ν, hν⟩ := hSurj ψ
  have hχ : HasInfinitesimalCharacter Y.lieAction (χ ν) := hν.symm ▸ hψ
  exact ⟨ν, (hJ ν).2.2.2 Y hYs hYhc hχ hYμ⟩

set_option maxHeartbeats 2300000 in
/-- Exhaustion by the normalized $J_M$ family for the prescribed genuine
pseudospherical compact character. Each value of $J_M$ is given by the
distinguished subquotient of the original normalized principal series. -/
theorem exists_metaplectic_normalized_parameter
    (l : ℕ) (coordinates : (Fin l → ℂ) ≃ (A →ₗ[ℝ] ℂ))
    (detHalf : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) ℂ)
    (hDetSmooth : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance detHalf)
    (hDetLevel : HasRepresentationLevelAtMost inferInstance detHalf hDetSmooth
      (compactRootVectors hR) (1 / 2))
    (hDetGenuine : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine detHalf) :
    let K := cartanFixedSubgroup θ
    let Khat := C.preimage K
    let Bhat := C.preimage B
    let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EE) E
    let δ := detHalf.comp (coveredCartanInclusion hR)
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ∀ (L : ComplexifiedPair (IG := 𝓘(ℝ, EE)) (IC := 𝓘(ℝ, EK)) Khat.subtype)
      (JM : (Fin l → ℂ) → JointRepresentation.IsomorphismClasses
        (fun _ : JointRepresentation.{u} Khat g ↦ True)),
      (∀ ν : Fin l → ℂ,
        let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA δ roots (coordinates ν)
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA δ roots (coordinates ν)
        ∃ hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) detHalf P.toRepresentation d,
          JM ν = Quotient.mk _ ⟨distinguishedJointRepresentation (V := P.toSubmodule) hJ, True.intro⟩) →
      ∀ π : JointRepresentation.{u} L.K g,
        IsHarishChandraModule L.pair π.compactAction π.lieAction →
        IsSimpleModule (jointActionAlgebra π.compactAction π.lieAction) π.V →
        (π.restrictGroup L.r).ContainsCompactType (FDRep.of detHalf) →
        ∃ ν, Quotient.mk _ ⟨π.restrictGroup L.r, True.intro⟩ = JM ν := by
  classical
  intro K Khat Bhat g δ roots L JM hOriginal π hHC hirr hdet
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, EE) ∞
  let : HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hpK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (C.proj.comp Khat.subtype) := hC.2.comp hK
  have hperiod (α : a.root) : rot α (4 * Real.pi) = 1 :=
    (hR.2.2.2.2.2 α).2.1.four_pi_of_integrates C hC.1 K hpK (f α) (hf α) (hdf α)
  let : Representation.IsIrreducible detHalf := irreducible_complex_line detHalf
  have hδ : IsPseudosphericalMType hR δ :=
    isPseudosphericalMType_comp_coveredCartanInclusion hR hC.1 hpK hneg
      (inferInstance : Module.Finite ℂ ℂ) hperiod detHalf hDetSmooth hDetLevel
  have hg : (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ := fun v ↦ hDetGenuine v
  obtain ⟨μ, hμ, hres, _, _, hLevel, J, hNormalized, hExhaust⟩ :=
    exists_covering_pseudospherical_exhaustive_family C hC B θ hs hsi hB hK a
      hcartan hneg φ rot hR f hf hdf hgenM hcomm R hRs hRi hRθ H hH hreg hBimage
      c m hm logA hlog hlogCartan hret hlogM b k hb hk hprod L ℂ δ hδ hg
  have hμeq : μ = detHalf :=
    eq_of_pseudospherical_compact_restriction_eq hR hC.1 hpK hneg
      (inferInstance : Module.Finite ℂ ℂ) hperiod μ detHalf hμ hDetSmooth hLevel hDetLevel hres
  subst μ
  obtain ⟨η, hη⟩ := hExhaust π hirr hHC hdet
  let ν := coordinates.symm η
  have hIso : (J (coordinates ν)).IsIsomorphic π := by
    simpa only [ν, coordinates.apply_symm_apply] using hη
  obtain ⟨hJ, hJν⟩ := hNormalized (coordinates ν)
  obtain ⟨_, hJMν⟩ := hOriginal ν
  refine ⟨ν, ?_⟩
  rw [hJMν, ← hJν]
  symm
  apply Quotient.sound
  exact hIso.restrictGroup L.r

open CategoryTheory
attribute [local instance] fdRepModuleReal fdRepScalarTower

local instance classFDRepNorm {D : Type*} [Group D] (V : FDRep ℂ D) : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Fin (Module.finrank ℂ V) → ℂ)
    (Module.finBasis ℂ V).equivFun.toAddMonoidHom
    (Module.finBasis ℂ V).equivFun.injective

local instance classFDRepComplexNormedSpace {D : Type*} [Group D] (V : FDRep ℂ D) : NormedSpace ℂ V :=
  NormedSpace.induced ℂ V (Fin (Module.finrank ℂ V) → ℂ)
    (Module.finBasis ℂ V).equivFun.toLinearMap

local instance classFDRepRealNormedSpace {D : Type*} [Group D] (V : FDRep ℂ D) : NormedSpace ℝ V :=
  NormedSpace.induced ℝ V (Fin (Module.finrank ℂ V) → ℂ)
    ((Module.finBasis ℂ V).equivFun.toLinearMap.restrictScalars ℝ)

set_option maxHeartbeats 5200000 in
/-- Restriction and compact-type occurrence give the canonical bijections
of the genuine pseudospherical classes. The constituent attached to a
Cartan class is the distinguished quotient of its normalized induction.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_covering_pseudospherical_class_bijections :
    let K := cartanFixedSubgroup θ
    let Khat := C.preimage K
    let Bhat := C.preimage B
    let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EE) E
    let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
    let : IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) := hR.2.2.2.2.1
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let Q := genuinePseudosphericalCompactRepresentations hR
    let D := genuinePseudosphericalCartanRepresentations hR
    let res := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
    ∀ L : ComplexifiedPair (IG := 𝓘(ℝ, EE)) (IC := 𝓘(ℝ, EK)) Khat.subtype,
    ∃ (χ : (A →ₗ[ℝ] ℂ) → (Z →ₐ[ℂ] ℂ))
      (r : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃
        Quotient (isIsomorphicSetoid D.FullSubcategory)),
      (∀ ν ν', χ ν = χ ν' ↔ ∃ w : (IsKilling.rootSystem a).weylGroup, ν = w • ν') ∧
      (∀ a₀ : Q.FullSubcategory, ∃ hd : D (res.obj a₀.obj),
        r (Quotient.mk _ a₀) = Quotient.mk _ ⟨res.obj a₀.obj, hd⟩) ∧
      ∀ ν : A →ₗ[ℝ] ℂ,
        let JProp : JointRepresentation.{u} L.K g → Prop :=
          genuineHarishChandraRepresentationsContainingCompactType C K L.pair L.r Q (χ ν)
        ∃ e : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃
            JointRepresentation.IsomorphismClasses JProp,
          (∀ (a₀ : Q.FullSubcategory) (X : {X // JProp X}),
            e (Quotient.mk _ a₀) = Quotient.mk _ X ↔ (X.1.restrictGroup L.r).ContainsCompactType a₀.obj) ∧
          ∀ d₀ : D.FullSubcategory,
            ∃ (μ : Representation ℂ Khat d₀.obj) (hμ : Q (FDRep.of μ)),
              μ.comp (coveredCartanInclusion hR) = d₀.obj.ρ ∧
              r (Quotient.mk _ ⟨FDRep.of μ, hμ⟩) = Quotient.mk _ d₀ ∧
              let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA d₀.obj.ρ roots ν
              let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
              let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA d₀.obj.ρ roots ν
              ∃ (hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ P.toRepresentation d)
                (X : JointRepresentation.{u} L.K g) (hJP : JProp X),
                X.restrictGroup L.r = distinguishedJointRepresentation (V := P.toSubmodule) hJ ∧
                (r.symm.trans e) (Quotient.mk _ d₀) =
                  Quotient.mk _ ⟨X, hJP⟩ := by
  classical
  intro K Khat Bhat g Z htri hAction roots Q D res L
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, EE) ∞
  let : HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hj : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (C.proj.comp Khat.subtype) := hC.2.comp hK
  have hperiod (α : a.root) : rot α (4 * Real.pi) = 1 :=
    IsNormalizedRootRotation.four_pi_of_integrates C hC.1 K
      (hR.2.2.2.2.2 α).2.1 hj (f α) (hf α) (hdf α)
  obtain ⟨χ, _, horbit, hFamily⟩ := exists_covering_pseudospherical_family_with_surjectivity
    C hC B θ hs hsi hB hK a hcartan hneg φ rot hR f hf hdf hgenM hcomm
    R hRs hRi hRθ H hH hreg hBimage c m hm logA hlog hlogCartan hret hlogM b k hb hk hprod L
  obtain ⟨r, hr⟩ := exists_genuine_pseudosphericalRestrictionEquiv hR hC.1 hj hneg hperiod (by
    intro d₀ hd
    obtain ⟨μ, hμ, hres, hirr, _, hlevel, _⟩ := hFamily d₀ d₀.ρ hd.1 hd.2
    exact ⟨μ, hμ, hres, hirr, hlevel⟩)
  have hCartanClass (a₀ : Q.FullSubcategory) (d₀ : D.FullSubcategory)
      (i : Representation.Equiv (a₀.obj.ρ.comp (coveredCartanInclusion hR)) d₀.obj.ρ) :
      r (Quotient.mk _ a₀) = Quotient.mk _ d₀ := by
    obtain ⟨hd, h⟩ := hr a₀
    have iso : res.obj a₀.obj ≅ d₀.obj :=
      fdRepIsoOfRepresentationEquiv (π := res.obj a₀.obj) (σ := d₀.obj) i
    exact h.trans (Quotient.sound ⟨D.isoMk iso⟩)
  refine ⟨χ, r, horbit, hr, ?_⟩
  intro ν JProp
  have hChosen (d₀ : D.FullSubcategory) :=
    hFamily d₀.obj d₀.obj.ρ d₀.property.1 d₀.property.2
  have hRelation (d₀ : D.FullSubcategory) :
      ∃ (a₀ : Q.FullSubcategory) (X : {X // JProp X}),
        r (Quotient.mk _ a₀) = Quotient.mk _ d₀ ∧ (X.1.restrictGroup L.r).ContainsCompactType a₀.obj ∧
        (∀ Y : {X // JProp X}, (Y.1.restrictGroup L.r).ContainsCompactType a₀.obj → X.1.IsIsomorphic Y.1) ∧
        ∀ t : Q.FullSubcategory, (X.1.restrictGroup L.r).ContainsCompactType t.obj →
          r (Quotient.mk _ t) = Quotient.mk _ d₀ := by
    obtain ⟨μ, hμ, hres, hirr, hg, hlevel, hJ⟩ := hChosen d₀
    obtain ⟨hJ, X, hx, hJprop, hRecover, hUniq⟩ := hJ ν
    let a₀ : Q.FullSubcategory := ⟨FDRep.of μ, ⟨hμ, hirr, hlevel⟩, hg⟩
    have ha₀ : (X.restrictGroup L.r).ContainsCompactType a₀.obj := hJprop.2.2.2.2
    have hX : JProp X :=
      ⟨hJprop.1, hJprop.2.1, hJprop.2.2.1, hJprop.2.2.2.1, a₀, ha₀⟩
    let i : Representation.Equiv (μ.comp (coveredCartanInclusion hR)) d₀.obj.ρ :=
      Representation.Equiv.mk (LinearEquiv.refl ℂ d₀.obj) (by rw [hres]; exact fun _ ↦ rfl)
    refine ⟨a₀, ⟨X, hX⟩, hCartanClass a₀ d₀ i, ha₀, ?_, ?_⟩
    · intro Y hYa
      exact hUniq Y.1 Y.property.1 Y.property.2.1 Y.property.2.2.2.1 hYa
    · intro t hXt
      have ht := genuinePseudosphericalCompactRepresentations_restrict
        hR hC.1 hj hneg hperiod t.obj t.property
      rw [hx] at hXt
      obtain ⟨i⟩ := hRecover t.obj t.property.1.choose ht.1.1 hXt
      exact hCartanClass t d₀ i
  obtain ⟨e, he, heCartan⟩ := exists_distinguishedOccurrence_class_equiv L.r Q D JProp r
    (fun X ↦ X.property.2.2.2.2) hRelation
  refine ⟨e, he, ?_⟩
  intro d₀
  obtain ⟨μ, hμ, hres, hirr, hg, hlevel, hJ⟩ := hChosen d₀
  obtain ⟨hJ, X, hx, hJprop, _, _⟩ := hJ ν
  let a₀ : Q.FullSubcategory := ⟨FDRep.of μ, ⟨hμ, hirr, hlevel⟩, hg⟩
  have ha₀ : (X.restrictGroup L.r).ContainsCompactType a₀.obj := hJprop.2.2.2.2
  have hX : JProp X := ⟨hJprop.1, hJprop.2.1, hJprop.2.2.1, hJprop.2.2.2.1, a₀, ha₀⟩
  let i : Representation.Equiv (μ.comp (coveredCartanInclusion hR)) d₀.obj.ρ :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ d₀.obj) (by rw [hres]; exact fun _ ↦ rfl)
  have hd₀ := hCartanClass a₀ d₀ i
  exact ⟨μ, a₀.property, hres, hd₀, hJ, X, hX, hx, (heCartan d₀ a₀ ⟨X, hX⟩ hd₀).mpr ha₀⟩

end Langlands.RealCoveringGroups
