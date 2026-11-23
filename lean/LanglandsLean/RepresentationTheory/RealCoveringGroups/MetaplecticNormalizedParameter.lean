import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactOccurrenceBijection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarInducingType

/-! # The normalized parameter of a representation containing the metaplectic compact character -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private local instance
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, F) H) :=
  inferInstanceAs (FiniteDimensional ℝ F)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Exhaustion by the normalized $J_M$ family for the prescribed genuine
pseudospherical compact character. Each value of $J_M$ is given by the
distinguished subquotient of the original normalized principal series. -/
theorem exists_metaplectic_normalized_parameter
    {EG EE EB EK ET G A : Type*} {E : Type}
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
    {d : ℕ} (R : G →* (Matrix (Fin d) (Fin d) ℝ)ˣ)
    (hRs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ x, (R (θ x) : Matrix (Fin d) (Fin d) ℝ) =
      (↑((R x)⁻¹) : Matrix (Fin d) (Fin d) ℝ)ᵀ)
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
    (n : ℕ) (coordinates : (Fin n → ℂ) ≃ (A →ₗ[ℝ] ℂ))
    (detHalf : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) ℂ)
    (hDetSmooth : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance detHalf)
    (hDetLevel : HasRepresentationLevelAtMost inferInstance detHalf hDetSmooth
      (compactRootVectors hR) (1 / 2))
    (hDetGenuine : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine detHalf) :
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ B
    let Khat := C.preimage K
    let Bhat := C.preimage B
    let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EE) E
    let δ := detHalf.comp (coveredCartanInclusion hR)
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ∀ (JM : (Fin n → ℂ) → JointRepresentation.IsomorphismClasses
        (fun _ : JointRepresentation.{0} Khat g ↦ True)),
      (∀ ν : Fin n → ℂ,
        let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA δ roots (coordinates ν)
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA δ roots (coordinates ν)
        ∃ hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) detHalf P.toRepresentation d,
          JM ν = Quotient.mk _ ⟨distinguishedJointRepresentation (V := P.toSubmodule) hJ, True.intro⟩) →
      ∀ π : JointRepresentation.{0} Khat g,
        let : Module ℝ π.V := Module.restrictScalars ℝ ℂ π.V
        let : IsScalarTower ℝ ℂ π.V := IsScalarTower.restrictScalars ℝ ℂ π.V
        IsHarishChandraModule (IG := 𝓘(ℝ, EE)) (IK := 𝓘(ℝ, EK))
          Khat.subtype π.compactAction π.lieAction →
        IsSimpleModule (jointActionAlgebra π.compactAction π.lieAction) π.V →
        π.ContainsCompactType (FDRep.of detHalf) →
        ∃ ν, Quotient.mk _ ⟨π, True.intro⟩ = JM ν := by
  classical
  intro K M Khat Bhat g δ roots JM hOriginal π _ _ hHC hirr hdet
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, EE) ∞
  let : HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hpK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (C.proj.comp Khat.subtype) := hC.2.comp hK
  have hperiod (α : a.root) : rot α (4 * Real.pi) = 1 :=
    (hR.2.2.2.2.2 α).2.1.four_pi_of_integrates C hC.1 K hpK (f α) (hf α) (hdf α)
  let : Representation.IsIrreducible detHalf := isIrreducible_representation_on_complex detHalf
  have hδ : IsPseudosphericalMType hR δ :=
    isPseudosphericalMType_comp_coveredCartanInclusion hR hC.1 hpK hneg
      (inferInstance : Module.Finite ℂ ℂ) hperiod detHalf hDetSmooth hDetLevel
  have hg : (preimageCover C M).IsGenuine δ := fun v ↦ hDetGenuine v
  obtain ⟨μ, hμ, hres, _, _, hLevel, J, hNormalized, hExhaust⟩ :=
    exists_covering_pseudospherical_exhaustive_family C hC B θ hs hsi hB hK a
      hcartan hneg φ rot hR f hf hdf hgenM hcomm R hRs hRi hRθ H hH hreg hBimage
      c m hm logA hlog hlogCartan hret hlogM b k hb hk hprod ℂ δ hδ hg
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
  exact hIso

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_metaplectic_normalized_parameter
