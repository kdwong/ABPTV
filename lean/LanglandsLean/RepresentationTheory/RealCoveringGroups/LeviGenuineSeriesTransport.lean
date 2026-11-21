import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCoveredSeriesTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCartanConjugateConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses

/-! # The chosen genuine Cartan coefficient on a simple Levi factor -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance leviGenuineSeries_finiteDimensional {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, F) H) :=
  inferInstanceAs (FiniteDimensional ℝ F)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- An equivalence over the base of the nonsplit simple-factor cover
transports the selected Cartan and compact coefficients. The precise
normalized principal series have equivalent distinguished unitarizability
predicates, and the transported coefficients satisfy the genuine
pseudospherical conditions on the prescribed cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem genuineLeviFactor_transportedCompact_and_unitarity_iff
    {EG EK EQ ET FQ FE G E Q A V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [CompleteSpace EQ] [FiniteDimensional ℝ EQ]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET] [FiniteDimensional ℝ ET]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [AddCommGroup A] [Module ℝ A]
    [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [Group Q] [TopologicalSpace Q] [ChartedSpace FQ Q] [LieGroup 𝓘(ℝ, FQ) ∞ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : AlgebraicDoubleCover G E)
    (p : Q →* G) (e : Q ≃ₜ* E) (he : ∀ x, D.proj (e x) = p x)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [chartD : ChartedSpace EK (D.preimage (cartanFixedSubgroup θ))]
    [lieD : LieGroup 𝓘(ℝ, EK) ∞ (D.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (D.preimage (cartanFixedSubgroup θ))]
    [ChartedSpace EQ ((cartanFixedSubgroup θ).comap p)]
    [LieGroup 𝓘(ℝ, EQ) ∞ ((cartanFixedSubgroup θ).comap p)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → D.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      D B (cartanFixedSubgroup θ) (B ⊓ cartanFixedSubgroup θ) θ hs hsi a φ rot)
    [DiscreteTopology ↥(D.preimage (B ⊓ cartanFixedSubgroup θ))]
    (mQ : B.comap p →* ↥((B ⊓ cartanFixedSubgroup θ).comap p))
    (mE : D.preimage B →* D.preimage (B ⊓ cartanFixedSubgroup θ))
    [ConnectedSpace mQ.ker] (hmE : Continuous mE)
    (hQ : mQ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ↥((B ⊓ cartanFixedSubgroup θ).comap p))
    (hE : mE.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ↥(D.preimage (B ⊓ cartanFixedSubgroup θ)))
    (ℓ : B →* Multiplicative A) (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (τ : Representation ℂ ↥((B ⊓ cartanFixedSubgroup θ).comap p) V)
    [Representation.IsIrreducible τ]
    (μ : Representation ℂ ((cartanFixedSubgroup θ).comap p) V)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EQ)) inferInstance μ)
    (hres : μ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_right)) = τ) :
    letI : ChartedSpace EK ↥((cartanFixedSubgroup θ).comap D.proj) := chartD
    letI : LieGroup 𝓘(ℝ, EK) ∞ ↥((cartanFixedSubgroup θ).comap D.proj) := lieD
    let M := B ⊓ cartanFixedSubgroup θ
    let eK : (cartanFixedSubgroup θ).comap p ≃ₜ* D.preimage (cartanFixedSubgroup θ) :=
      coveringPreimageContinuousMulEquiv p D.proj e he (cartanFixedSubgroup θ)
    let eM := coveringPreimageContinuousMulEquiv p D.proj e he M
    let γ (α : a.root) (t : ℝ) := eK.symm (rot α t)
    let hγ₀ (α : a.root) : γ α 0 = 1 := (congrArg eK.symm (hR.2.2.2.2.2 α).2.1.2.1).trans eK.symm.map_one
    let τE := τ.comp eM.symm.toMonoidHom
    let μE : Representation ℂ (D.preimage (cartanFixedSubgroup θ)) V :=
      μ.comp eK.symm.toMonoidHom
    (∀ α, ¬ Module.End.HasEigenvalue (τE (prescribedRootElements hR α)) (-1)) →
    τE (preimageCover D M).z = -1 →
    HasRepresentationLevelAtMost inferInstance μ hμ
      (fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, EQ)) (γ α) (hγ₀ α)) (1 / 2) →
    let ℓQ := ℓ.comp (p.subgroupComap B)
    let ℓE := ℓ.comp (D.proj.subgroupComap B)
    let P := normalizedPrincipalSeries 𝓘(ℝ, FQ) (B.comap p) ((cartanFixedSubgroup θ).comap p)
      mQ ℓQ τ roots ν
    let R := normalizedPrincipalSeries 𝓘(ℝ, FE) (D.preimage B)
      (D.preimage (cartanFixedSubgroup θ)) mE ℓE τE roots ν
    letI : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    letI : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
    IsPseudosphericalMType hR τE ∧ (preimageCover D M).IsGenuine τE ∧
    ∃ hμE : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μE,
      (preimageCover D (cartanFixedSubgroup θ)).IsGenuine μE ∧ Representation.IsIrreducible μE ∧
      μE.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_right)) = τE ∧
      HasRepresentationLevelAtMost inferInstance μE hμE (compactRootVectors hR) (1 / 2) ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) (B.comap p)
          ((cartanFixedSubgroup θ).comap p) mQ ℓQ τ roots ν) μ ↔
       IsUnitarizableDistinguishedConstituent R.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FE) (D.preimage B)
          (D.preimage (cartanFixedSubgroup θ)) mE ℓE τE roots ν) μE) := by
  intro M eK eM γ hγ₀ τE μE hspec hsign hlevel ℓQ ℓE P R
  let K := cartanFixedSubgroup θ
  let : ChartedSpace EK ↥(K.comap D.proj) := chartD
  let : LieGroup 𝓘(ℝ, EK) ∞ ↥(K.comap D.proj) := lieD
  let : CompactSpace (D.preimage K) :=
    inferInstanceAs (CompactSpace (D.preimage (cartanFixedSubgroup θ)))
  let : DiscreteTopology ↥(M.comap D.proj) :=
    inferInstanceAs (DiscreteTopology ↥(D.preimage (B ⊓ cartanFixedSubgroup θ)))
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
  have hirr : Representation.IsIrreducible τE :=
    (irreducible_comp_surjective_iff eM.symm.toMonoidHom eM.symm.surjective τ).mpr inferInstance
  have hτG : (preimageCover D M).IsGenuine τE := fun v ↦
    congrArg (fun T : Module.End ℂ V ↦ T v) hsign
  let iE : D.preimage M →* D.preimage K := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
  let iQ : M.comap p →* K.comap p := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
  have hresE : μE.comp iE = τE := by
    apply MonoidHom.ext
    intro x
    change μ (eK.symm (iE x)) = τ (eM.symm x)
    have h : eK.symm (iE x) = iQ (eM.symm x) := Subtype.ext rfl
    rw [h]
    exact DFunLike.congr_fun hres (eM.symm x)
  have hμG : (preimageCover D K).IsGenuine μE := by
    intro v
    exact (DFunLike.congr_fun (DFunLike.congr_fun hresE (preimageCover D M).z) v).trans (hτG v)
  let : Representation.IsIrreducible (μE.comp iE) := hresE.symm ▸ hirr
  have hμirr : Representation.IsIrreducible μE := isIrreducible_of_restriction μE iE
  have heKs : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EQ) ∞ (eK.symm : D.preimage K → K.comap p) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.symm.toMonoidHom eK.symm.continuous
  let hμE := hμ.comp eK.symm.toMonoidHom heKs
  have hr (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK) ∞ (rot α) :=
    (hR.2.2.2.2.2 α).2.1.1
  have hγ (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EQ) ∞ (γ α) := heKs.comp (hr α)
  have hlevelE := hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance
    μ hμ eK.symm.toMonoidHom heKs id γ rot hγ hr hγ₀
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1) (fun _ _ ↦ rfl) (1 / 2) hlevel
  refine ⟨⟨hirr, hspec⟩, hτG, hμE, hμG, hμirr, hresE, hlevelE, ?_⟩
  have hback : μE.comp eK.toMonoidHom = μ := by
    apply MonoidHom.ext
    intro x
    exact congrArg μ (eK.symm_apply_apply x)
  have hcompare := normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv
    (FQ := FQ) (FE := FE) (B := B) (K := K) (M := M)
    p D.proj e he inf_le_left mQ mE hmE hQ hE ℓ τ roots ν μE
  change IsUnitarizableDistinguishedConstituent P.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) (B.comap p) (K.comap p)
        mQ ℓQ τ roots ν) (μE.comp eK.toMonoidHom) ↔
    IsUnitarizableDistinguishedConstituent R.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FE) (D.preimage B) (D.preimage K)
        mE ℓE τE roots ν) μE at hcompare
  rw [hback] at hcompare
  exact hcompare

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- On a nonsplit factor, the chosen Cartan coefficient extends to the
original compact subgroup. On the prescribed cover the corresponding
Cartan and compact types are genuine and pseudospherical. At the same
parameter the two distinguished constituents have equivalent
unitarizability predicates.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem genuineLeviFactor_selectedCompact_and_unitarity_iff
    {EG Eₖ Eₖ' ET FQ FE G E Q R A V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [NormedAddCommGroup Eₖ'] [NormedSpace ℝ Eₖ'] [FiniteDimensional ℝ Eₖ']
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [AddCommGroup A] [Module ℝ A]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [T2Space E] [IsTopologicalGroup E]
    [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [Group Q] [TopologicalSpace Q] [ChartedSpace FQ Q] [LieGroup 𝓘(ℝ, FQ) ∞ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : AlgebraicDoubleCover G E) (hD : IsTopologicalDoubleCover D)
    (p : Q →* G) (e : Q ≃ₜ* E) (he : ∀ x, D.proj (e x) = p x)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [ChartedSpace Eₖ (D.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, Eₖ) ∞ (D.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (D.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (D.preimage (cartanFixedSubgroup θ))]
    [ChartedSpace Eₖ' ((cartanFixedSubgroup θ).comap p)]
    [LieGroup 𝓘(ℝ, Eₖ') ∞ ((cartanFixedSubgroup θ).comap p)]
    (hKproj : ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, EG) ∞
      (D.proj.comp (D.preimage (cartanFixedSubgroup θ)).subtype))
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [(IsKilling.rootSystem a).IsIrreducible]
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hsi))
    (hneg : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → D.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, Eₖ)) (IA := 𝓘(ℝ, ET))
      D B (cartanFixedSubgroup θ) (B ⊓ cartanFixedSubgroup θ) θ hs hsi a φ rot)
    (f : a.root → RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hgenM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (hcomm : ∀ x y : borelThetaIntersection θ B, Commute (x : G) (y : G))
    (ρ : G →* Rˣ) (hρ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    [DiscreteTopology ↥((B ⊓ cartanFixedSubgroup θ).comap D.proj)]
    (mQ : B.comap p →* ↥(B.comap p ⊓ (cartanFixedSubgroup θ).comap p))
    (mE : D.preimage B →* D.preimage (B ⊓ cartanFixedSubgroup θ))
    [ConnectedSpace mQ.ker] (hmE : Continuous mE)
    (hQ : mQ.comp (Subgroup.inclusion inf_le_left) =
      MonoidHom.id ↥(B.comap p ⊓ (cartanFixedSubgroup θ).comap p))
    (hE : mE.comp (Subgroup.inclusion
      (Subgroup.comap_mono (show B ⊓ cartanFixedSubgroup θ ≤ B from inf_le_left))) =
      MonoidHom.id (D.preimage (B ⊓ cartanFixedSubgroup θ)))
    (logA : B →* Multiplicative A)
    (τ : Representation ℂ ↥(B.comap p ⊓ (cartanFixedSubgroup θ).comap p) V)
    [Representation.IsIrreducible τ]
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let K := cartanFixedSubgroup θ
    let M := B ⊓ K
    let eK : K.comap p ≃ₜ* D.preimage K := coveringPreimageContinuousMulEquiv p D.proj e he K
    let eM : M.comap p ≃ₜ* D.preimage M := coveringPreimageContinuousMulEquiv p D.proj e he M
    let iQ : ↥(B.comap p ⊓ K.comap p) →* K.comap p := Subgroup.inclusion inf_le_right
    let iE : D.preimage M →* D.preimage K :=
      Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let γ (α : a.root) (t : ℝ) := eK.symm (rot α t)
    let hzero : ∀ α : a.root, γ α 0 = 1 := fun α ↦
      (congrArg (fun x : D.preimage K ↦ eK.symm x)
        (hR.2.2.2.2.2 α).2.1.2.1).trans eK.symm.map_one
    let τE := τ.comp eM.symm.toMonoidHom
    let logQ := logA.comp (p.subgroupComap B)
    let logE := logA.comp (D.proj.subgroupComap B)
    let P := normalizedPrincipalSeries 𝓘(ℝ, FQ) (B.comap p) (K.comap p) mQ logQ τ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let U := normalizedPrincipalSeries 𝓘(ℝ, FE) (D.preimage B) (D.preimage K)
      mE logE τE positiveRoots ν
    let : AddCommGroup U.toSubmodule := Submodule.addCommGroup (R := ℂ) U.toSubmodule
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) (B.comap p) (K.comap p)
      mQ logQ τ positiveRoots ν
    let dU := normalizedPrincipalSeriesLieAction 𝓘(ℝ, FE) (D.preimage B) (D.preimage K)
      mE logE τE positiveRoots ν
    (∀ α, ¬ Module.End.HasEigenvalue (τ (eM.symm (prescribedRootElements hR α))) (-1)) →
    τ (eM.symm (preimageCover D M).z) = -1 →
    IsPseudosphericalMType hR τE ∧ (preimageCover D M).IsGenuine τE ∧
      ∃ (μ : Representation ℂ (D.preimage K) V)
        (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance μ)
        (hμQ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ')) inferInstance
          (μ.comp eK.toMonoidHom)),
        μ.comp iE = τE ∧ (preimageCover D K).IsGenuine μ ∧ Representation.IsIrreducible μ ∧
        HasRepresentationLevelAtMost inferInstance μ hμ (compactRootVectors hR) (1 / 2) ∧
        (μ.comp eK.toMonoidHom).comp iQ = τ ∧
        HasRepresentationLevelAtMost inferInstance (μ.comp eK.toMonoidHom) hμQ
          (fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ')) (γ α) (hzero α)) (1 / 2) ∧
        (IsUnitarizableDistinguishedConstituent P.toRepresentation dP (μ.comp eK.toMonoidHom) ↔
          IsUnitarizableDistinguishedConstituent U.toRepresentation dU μ) := by
  intro K M eK eM iQ iE γ hzero τE logQ logE P instP U instU dP dU hspec hsign
  let := instP
  let := instU
  let : CompleteSpace Eₖ := FiniteDimensional.complete ℝ Eₖ
  let : CompleteSpace Eₖ' := FiniteDimensional.complete ℝ Eₖ'
  have hirr : Representation.IsIrreducible τE :=
    (irreducible_comp_surjective_iff eM.symm.toMonoidHom eM.symm.surjective τ).mpr inferInstance
  have hτE : IsPseudosphericalMType hR τE := ⟨hirr, hspec⟩
  have hτG : (preimageCover D M).IsGenuine τE := fun v ↦
    congrArg (fun T : Module.End ℂ V ↦ T v) hsign
  let base := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem a))
  obtain ⟨μ, ⟨hμ, hres, hirrμ, hlevel⟩, _⟩ :=
    existsUnique_pseudospherical_compact_extension_of_irreducible_cartan
      hR hD hKproj hneg ρ hρ hρi base f hf hdf hcomm τE hτE hCartan
      (inferInstance : Module.Finite ℂ V) (Module.finBasis ℂ V).equivFun hgenM
  have hresE : μ.comp iE = τE := hres
  have hμG : (preimageCover D K).IsGenuine μ := by
    intro v
    exact (DFunLike.congr_fun (DFunLike.congr_fun hresE (preimageCover D M).z) v).trans (hτG v)
  have heK : ContMDiff 𝓘(ℝ, Eₖ') 𝓘(ℝ, Eₖ) ∞ (eK : K.comap p → D.preimage K) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.toMonoidHom eK.continuous
  have heK' : ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, Eₖ') ∞ (eK.symm : D.preimage K → K.comap p) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.symm.toMonoidHom eK.symm.continuous
  have hr (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ) ∞ (rot α) :=
    (hR.2.2.2.2.2 α).2.1.1
  have hrQ (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ') ∞ (γ α) := heK'.comp (hr α)
  let hμQ := hμ.comp eK.toMonoidHom heK
  have hlevelQ := hasRepresentationLevelAtMost_comp_of_restricted_rotations
    inferInstance μ hμ eK.toMonoidHom heK id rot γ hr hrQ
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1) hzero
    (fun α t ↦ eK.apply_symm_apply (rot α t)) (1 / 2) hlevel
  have hresQ : (μ.comp eK.toMonoidHom).comp iQ = τ := by
    apply MonoidHom.ext
    intro x
    have hj : eK (iQ x) = iE (eM x) := Subtype.ext rfl
    change μ (eK (iQ x)) = τ x
    rw [hj]
    exact (DFunLike.congr_fun hresE (eM x)).trans (congrArg τ (eM.symm_apply_apply x))
  refine ⟨hτE, hτG, μ, hμ, hμQ, hresE, hμG, hirrμ, hlevel, hresQ, hlevelQ, ?_⟩
  exact normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv
    p D.proj e he (M := M) inf_le_left mQ mE hmE hQ hE logA τ positiveRoots ν μ

set_option backward.isDefEq.respectTransparency false in
/-- Passing from the compact Cartan to the actual Borel and compact
intersection preserves every prescribed half-turn and its generation
assertion.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_normalizedRootFamily_on_borelCompactIntersection
    {EG Eₖ ET G E : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E]
    (D : AlgebraicDoubleCover G E) (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [ChartedSpace Eₖ (D.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, Eₖ) ∞ (D.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (D.preimage (cartanFixedSubgroup θ))]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → D.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, Eₖ)) (IA := 𝓘(ℝ, ET))
      D B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (hgen : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    let c := MulEquiv.subgroupCongr (congrArg D.preimage (compactCartanIntersection_eq θ B))
    ∃ hR' : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, Eₖ)) (IA := 𝓘(ℝ, ET))
        D B (cartanFixedSubgroup θ) (B ⊓ cartanFixedSubgroup θ) θ hs hsi a φ rot,
      (∀ α, c (prescribedRootElements hR α) = prescribedRootElements hR' α) ∧
        Subgroup.closure (Set.range (prescribedRootElements hR')) = ⊤ := by
  intro c
  have hR' : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, Eₖ)) (IA := 𝓘(ℝ, ET))
      D B (cartanFixedSubgroup θ) (B ⊓ cartanFixedSubgroup θ) θ hs hsi a φ rot := by
    rw [← compactCartanIntersection_eq θ B]
    exact hR
  have hc (α : a.root) : c (prescribedRootElements hR α) = prescribedRootElements hR' α :=
    Subtype.ext rfl
  refine ⟨hR', hc, ?_⟩
  have h := congrArg (Subgroup.map c.toMonoidHom) hgen
  rw [MonoidHom.map_closure, ← Set.range_comp,
    Subgroup.map_top_of_surjective _ c.surjective] at h
  change Subgroup.closure (Set.range (c ∘ prescribedRootElements hR)) = ⊤ at h
  rwa [show c ∘ prescribedRootElements hR = prescribedRootElements hR' from funext hc] at h

section PullbackConjugation

variable {H G X : Type*} [Group H] [Group G] [Group X]
  [TopologicalSpace H] [TopologicalSpace X] [IsTopologicalGroup X]
  (C : AlgebraicDoubleCover G X) (f : H →* G) (u : X) (a : H ≃ₜ* H)
  (ha : ∀ x, f (a x) = C.proj u * f x * (C.proj u)⁻¹)

local notation "P" => doubleCoverPullbackSubgroup C f
local notation "q" => C.proj.comp (doubleCoverPullbackToTotal C f)
local notation "e" => doubleCoverPullbackContinuousMulEquivOfConj C f u a ha

private theorem pullbackConj_projection (x : P) :
    q (e x) = C.proj u * q x * (C.proj u)⁻¹ := by
  change C.proj (u * x.val.2 * u⁻¹) = C.proj u * C.proj x.val.2 * (C.proj u)⁻¹
  rw [map_mul, map_mul, map_inv]

private def pullbackConjSubgroupEquiv (T : Subgroup G) (hu : C.proj u ∈ T) :
    T.comap q ≃* T.comap q := by
  have hT (x : P) : e x ∈ T.comap q ↔ x ∈ T.comap q := by
    change q (e x) ∈ T ↔ q x ∈ T
    rw [pullbackConj_projection C f u a ha]
    constructor
    · intro hx
      have h := T.mul_mem (T.mul_mem (T.inv_mem hu) hx) hu
      simpa [mul_assoc] using h
    · intro hx
      exact T.mul_mem (T.mul_mem hu hx) (T.inv_mem hu)
  exact
    { toFun := fun x ↦ ⟨e x, (hT x).mpr x.property⟩
      invFun := fun x ↦ ⟨(e).symm x, (hT ((e).symm x)).mp (by
        rw [(e).apply_symm_apply]
        exact x.property)⟩
      left_inv := fun x ↦ Subtype.ext ((e).symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext ((e).apply_symm_apply x)
      map_mul' := fun x y ↦ Subtype.ext ((e).map_mul (x : P) (y : P)) }

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Conjugation by an ambient compact Cartan element transports the
normalized series of the actual full pullback at the same parameter.
The automorphism of the base factor lies over the ambient conjugation.
The Borel logarithm is compared by an injective map to the ambient
logarithm, and the factor Cartan retraction has connected kernel.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem doubleCoverPullback_distinguished_unitarizable_iff_of_conj
    {F A A₀ V W : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F P] [LieGroup 𝓘(ℝ, F) ∞ P]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A₀] [Module ℝ A₀]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (B K : Subgroup G) (hu : C.proj u ∈ B ⊓ K)
    [DiscreteTopology ((B ⊓ K).comap q)]
    (m : B.comap q →* (B ⊓ K).comap q) [ConnectedSpace m.ker] (hm : Continuous m)
    (hret : m.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ((B ⊓ K).comap q))
    (ℓ : B.comap q →* Multiplicative A) (ℓ₀ : B →* Multiplicative A₀)
    (d : A →ₗ[ℝ] A₀) (hd : Function.Injective d)
    (hlog : ∀ x, d (ℓ x).toAdd = (ℓ₀ ((q).subgroupComap B x)).toAdd)
    (τ : Representation ℂ ((B ⊓ K).comap q) V) (μ : Representation ℂ (K.comap q) W)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let eK := pullbackConjSubgroupEquiv C f u a ha K hu.2
    let eM := pullbackConjSubgroupEquiv C f u a ha (B ⊓ K) hu
    let τ' := τ.comp eM.toMonoidHom
    let U (σ : Representation ℂ ((B ⊓ K).comap q) V) (κ : Representation ℂ (K.comap q) W) :=
      let R := normalizedPrincipalSeries 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ σ roots ν
      let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
      IsUnitarizableDistinguishedConstituent R.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ σ roots ν) κ
    U τ' (μ.comp eK.toMonoidHom) ↔ U τ μ := by
  intro eK eM τ' U
  let eB := pullbackConjSubgroupEquiv C f u a ha B hu.1
  let i : (B ⊓ K).comap q →* B.comap q := Subgroup.inclusion (Subgroup.comap_mono inf_le_left)
  have hBE : Continuous eB :=
    ((e).continuous.comp continuous_subtype_val).subtype_mk _
  have hi (x : (B ⊓ K).comap q) : eB (i x) = i (eM x) := Subtype.ext rfl
  have hcomp : (m.comp eB.toMonoidHom).comp i = eM.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change m (eB (i x)) = eM x
    rw [hi]
    exact DFunLike.congr_fun hret (eM x)
  have hm' (x : B.comap q) : m (eB x) = eM (m x) :=
    DFunLike.congr_fun
      (compactCartanRetraction_comp_eq_of_connected_ker m m i hret eB.toMonoidHom hBE hm
        eM.toMonoidHom hcomp) x
  have hℓ (x : B.comap q) : ℓ (eB x) = ℓ x := by
    apply Multiplicative.toAdd.injective
    apply hd
    let v : B := ⟨C.proj u, hu.1⟩
    have hx : (q).subgroupComap B (eB x) = v * ((q).subgroupComap B x) * v⁻¹ :=
      Subtype.ext (pullbackConj_projection C f u a ha x)
    calc
      _ = (ℓ₀ ((q).subgroupComap B (eB x))).toAdd := hlog (eB x)
      _ = (ℓ₀ ((q).subgroupComap B x)).toAdd := by
        simp only [hx, map_mul ℓ₀, map_inv ℓ₀]
        rw [mul_comm (ℓ₀ v), mul_assoc, mul_inv_cancel, mul_one]
      _ = _ := (hlog x).symm
  exact normalizedPrincipalSeries_distinguished_unitarizable_iff_of_automorphism
    e (B.comap q) (K.comap q) ((B ⊓ K).comap q) eB eK eM
    (fun _ ↦ rfl) (fun _ ↦ rfl) m ℓ hm' hℓ τ μ roots ν

private theorem eq_curves_of_discrete_ker
    {Y Z : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [Group Z]
    (p : Y →* Z) [DiscreteTopology p.ker] (r s : ℝ → Y)
    (hr : Continuous r) (hs : Continuous s) (h₀ : r 0 = s 0) (hp : ∀ t, p (r t) = p (s t)) :
    ∀ t, r t = s t := by
  let c (t : ℝ) : p.ker := ⟨r t * (s t)⁻¹, by
    change p (r t * (s t)⁻¹) = 1
    rw [map_mul, map_inv, hp t, mul_inv_cancel]⟩
  have hc : Continuous c := (hr.mul hs.inv).subtype_mk _
  intro t
  have h := congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous c hc t 0)
  change r t * (s t)⁻¹ = r 0 * (s 0)⁻¹ at h
  rw [h₀, mul_inv_cancel, mul_inv_eq_one] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- For the original nonsplit factor, the distinguished constituent
has the same unitarizability for any two irreducible constituents of the
pullback of the ambient Cartan coefficient. Both compact extensions have
level at most one half. Conjugation by the ambient Cartan acts on the
original factor and preserves or reverses each projected root rotation.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem doubleCoverPullback_distinguished_unitarizable_iff_of_cartan_constituents
    {F Fₖ A A₀ U V W J : Type*}
    [IsTopologicalGroup H] [T2Space H] [T2Space X] [Finite f.ker]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Fₖ] [NormedSpace ℝ Fₖ] [FiniteDimensional ℝ Fₖ]
    [ChartedSpace F P] [LieGroup 𝓘(ℝ, F) ∞ P]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A₀] [Module ℝ A₀]
    [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K : Subgroup G) [Finite ((B ⊓ K).comap q)]
    [ChartedSpace Fₖ (K.comap q)] [LieGroup 𝓘(ℝ, Fₖ) ∞ (K.comap q)]
    (hlift : ∀ x : C.preimage (B ⊓ K), ∃ b : H ≃ₜ* H, ∀ y,
      f (b y) = C.proj (x : X) * f y * (C.proj (x : X))⁻¹)
    (m : B.comap q →* (B ⊓ K).comap q) [ConnectedSpace m.ker] (hm : Continuous m)
    (hret : m.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ((B ⊓ K).comap q))
    (ℓ : B.comap q →* Multiplicative A) (ℓ₀ : B →* Multiplicative A₀)
    (d : A →ₗ[ℝ] A₀) (hd : Function.Injective d)
    (hlog : ∀ x, d (ℓ x).toAdd = (ℓ₀ ((q).subgroupComap B x)).toAdd)
    (ρ : Representation ℂ (C.preimage (B ⊓ K)) U) [Representation.IsIrreducible ρ]
    (τ : Representation ℂ ((B ⊓ K).comap q) V) [Representation.IsIrreducible τ]
    (σ : Representation ℂ ((B ⊓ K).comap q) W) [Representation.IsIrreducible σ]
    (μ : Representation ℂ (K.comap q) V) (η : Representation ℂ (K.comap q) W)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Fₖ)) inferInstance μ)
    (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Fₖ)) inferInstance η)
    (rot : J → ℝ → K.comap q)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fₖ) ∞ (rot i))
    (h₀ : ∀ i, rot i 0 = 1)
    (hmul : ∀ i t z, rot i (t + z) = rot i t * rot i z)
    (hper : ∀ i, rot i (4 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) = ⊤)
    (hμlevel : HasRepresentationLevelAtMost inferInstance μ hμ
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, Fₖ)) (rot i) (h₀ i)) (1 / 2))
    (hηlevel : HasRepresentationLevelAtMost inferInstance η hη
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, Fₖ)) (rot i) (h₀ i)) (1 / 2))
    (hrot : ∀ (x : C.preimage (B ⊓ K)) i,
      (∀ t, (C.proj (x : X))⁻¹ * q (rot i t) * C.proj (x : X) = q (rot i t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * q (rot i t) * C.proj (x : X) = q (rot i (-t))))
    (endM : J → (B ⊓ K).comap q)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let iM : (B ⊓ K).comap q →* K.comap q := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let jM := (doubleCoverPullbackToTotal C f).subgroupComap (C.preimage (B ⊓ K))
    let R := normalizedPrincipalSeries 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ τ roots ν
    let S := normalizedPrincipalSeries 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ σ roots ν
    let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
    let : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
    (∀ i, iM (endM i) = rot i Real.pi) →
    μ.comp iM = τ → η.comp iM = σ →
    (∃ i : Representation.IntertwiningMap τ (ρ.comp jM), Function.Injective i) →
    (∃ i : Representation.IntertwiningMap σ (ρ.comp jM), Function.Injective i) →
    (IsUnitarizableDistinguishedConstituent R.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ τ roots ν) μ ↔
    IsUnitarizableDistinguishedConstituent S.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ σ roots ν) η) := by
  classical
  intro iM jM R S addR addS hend hτ hσ ⟨v, hv⟩ ⟨w, hw⟩
  choose b hb using hlift
  let eM (x : C.preimage (B ⊓ K)) :=
    pullbackConjSubgroupEquiv C f (x⁻¹ : C.preimage (B ⊓ K)) (b x⁻¹) (hb x⁻¹) (B ⊓ K)
      (x⁻¹).property
  have hM (x : C.preimage (B ⊓ K)) (y : (B ⊓ K).comap q) :
      jM (eM x y) = x⁻¹ * jM y * x := by
    apply Subtype.ext
    change (x : X)⁻¹ * y.val.val.2 * ((x : X)⁻¹)⁻¹ = (x : X)⁻¹ * y.val.val.2 * (x : X)
    rw [inv_inv]
  obtain ⟨x, ⟨Fδ⟩⟩ :=
    exists_equiv_factorCartan_constituents_of_lifted_conj (N := ↥((B ⊓ K).comap q))
      jM eM hM ρ τ σ v hv w hw
  let u₁ : X := (x⁻¹ : C.preimage (B ⊓ K))
  let c := doubleCoverPullbackContinuousMulEquivOfConj C f u₁ (b x⁻¹) (hb x⁻¹)
  let eK := pullbackConjSubgroupEquiv C f u₁ (b x⁻¹) (hb x⁻¹) K (x⁻¹).property.2
  have heK : ContMDiff 𝓘(ℝ, Fₖ) 𝓘(ℝ, Fₖ) ∞ eK :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.toMonoidHom
      ((c.continuous.comp continuous_subtype_val).subtype_mk _)
  have hfinite : Finite (q).ker := by
    let : Finite C.proj.ker := proj_ker_finite C
    let p (y : (q).ker) : f.ker × C.proj.ker :=
      (⟨y.val.val.1, y.val.property.trans y.property⟩, ⟨y.val.val.2, y.property⟩)
    exact Finite.of_injective p fun y z h ↦
      Subtype.ext (Subtype.ext (Prod.ext
        (congrArg (fun t : f.ker × C.proj.ker ↦ t.1.val) h)
        (congrArg (fun t : f.ker × C.proj.ker ↦ t.2.val) h)))
  let : Finite (q).ker := hfinite
  have hsign (i : J) : (∀ t, eK (rot i t) = rot i t) ∨ (∀ t, eK (rot i t) = rot i (-t)) := by
    have lift (s : ℝ → K.comap q) (hsc : Continuous s) (hs₀ : s 0 = 1)
        (hp : ∀ t, (C.proj (x : X))⁻¹ * q (rot i t) * C.proj (x : X) = q (s t)) :
        ∀ t, eK (rot i t) = s t := by
      have hproj (t : ℝ) : q (c (rot i t)) = q (s t) := by
        change q (doubleCoverPullbackContinuousMulEquivOfConj C f u₁ (b x⁻¹) (hb x⁻¹)
          (rot i t)) = q (s t)
        rw [pullbackConj_projection C f u₁ (b x⁻¹) (hb x⁻¹)]
        simpa only [u₁, Subgroup.coe_inv, map_inv, inv_inv] using hp t
      have hz : c (rot i 0) = (s 0 : P) := by
        rw [h₀ i, hs₀]
        exact c.map_one
      exact fun t ↦ Subtype.ext
        (eq_curves_of_discrete_ker q _ _ (c.continuous.comp (continuous_subtype_val.comp (hs i).continuous))
          (continuous_subtype_val.comp hsc) hz hproj t)
    rcases hrot x i with h | h
    · exact Or.inl (lift (rot i) (hs i).continuous (h₀ i) h)
    · exact Or.inr (lift (fun t ↦ rot i (-t)) ((hs i).continuous.comp continuous_neg)
        (by simpa only [neg_zero] using h₀ i) h)
  let μ' := μ.comp eK.toMonoidHom
  let hμ' := hμ.comp eK.toMonoidHom heK
  have hlevel' := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance μ hμ eK.toMonoidHom heK id rot rot hs hs h₀ h₀ hsign (1 / 2) hμlevel
  have hends (i : J) (z : V) : Fδ (μ' (rot i Real.pi) z) = η (rot i Real.pi) (Fδ z) := by
    have hi (y : (B ⊓ K).comap q) : eK (iM y) = iM (eM x y) := Subtype.ext rfl
    rw [← hend i]
    change Fδ (μ (eK (iM (endM i))) z) = η (iM (endM i)) (Fδ z)
    rw [hi, show μ (iM (eM x (endM i))) = τ (eM x (endM i)) from DFunLike.congr_fun hτ _,
      show η (iM (endM i)) = σ (endM i) from DFunLike.congr_fun hσ _]
    exact DFunLike.congr_fun (Fδ.toIntertwiningMap.isIntertwining' (endM i)) z
  have hF := intertwines_of_pseudospherical_rotation_endpoints
    inferInstance inferInstance μ' η hμ' hη rot hs h₀ hmul hper
    hlevel'.2 hηlevel.2 hgen Fδ.toLinearEquiv.toLinearMap hends
  let Fκ : Representation.Equiv μ' η :=
    .mk Fδ.toLinearEquiv (fun g ↦ LinearMap.ext (hF g))
  exact (doubleCoverPullback_distinguished_unitarizable_iff_of_conj
      C f u₁ (b x⁻¹) (hb x⁻¹) B K (x⁻¹).property m hm hret ℓ ℓ₀ d hd hlog τ μ roots ν).symm.trans
    (normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
      (E := F) (B.comap q) (K.comap q) ((B ⊓ K).comap q) m ℓ _ σ μ' η Fδ Fκ roots ν)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- A nonsplit product coordinate with the same second projection as the
full pullback has the same distinguished unitarizability test. The
compact extension of the selected tensor coefficient is transported
along the coordinate equivalence. The full pullback can use any
irreducible constituent of the restricted ambient coefficient with
its pseudospherical compact extension.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem doubleCoverPullback_coordinate_unitarizable_iff_of_cartan_constituents
    {F Fₖ FQ FQₖ Q A A₀ U V W J : Type*}
    [IsTopologicalGroup H] [T2Space H] [T2Space X] [Finite f.ker]
    [Group Q] [TopologicalSpace Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Fₖ] [NormedSpace ℝ Fₖ] [FiniteDimensional ℝ Fₖ]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup FQₖ] [NormedSpace ℝ FQₖ] [FiniteDimensional ℝ FQₖ]
    [ChartedSpace F P] [LieGroup 𝓘(ℝ, F) ∞ P]
    [ChartedSpace FQ Q] [LieGroup 𝓘(ℝ, FQ) ∞ Q]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A₀] [Module ℝ A₀]
    [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (g : Q →* X) (c : Q ≃ₜ* P) (hc : ∀ x, doubleCoverPullbackToTotal C f (c x) = g x)
    (qF : P →* G) (hqF : qF = q) (p : Q →* G) (hpF : p = C.proj.comp g)
    (B K : Subgroup G) [Finite ((B ⊓ K).comap qF)]
    [ChartedSpace Fₖ (K.comap qF)] [LieGroup 𝓘(ℝ, Fₖ) ∞ (K.comap qF)]
    (hlift : ∀ x : C.preimage (B ⊓ K), ∃ b : H ≃ₜ* H, ∀ y,
      f (b y) = C.proj (x : X) * f y * (C.proj (x : X))⁻¹)
    (m : B.comap qF →* (B ⊓ K).comap qF) [ConnectedSpace m.ker] (hm : Continuous m)
    (hret : m.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ((B ⊓ K).comap qF))
    (ℓ : B.comap qF →* Multiplicative A) (ℓ₀ : B →* Multiplicative A₀)
    (d : A →ₗ[ℝ] A₀) (hd : Function.Injective d)
    (hlog : ∀ x, d (ℓ x).toAdd = (ℓ₀ ((qF).subgroupComap B x)).toAdd)
    (ρ : Representation ℂ (C.preimage (B ⊓ K)) U) [Representation.IsIrreducible ρ]
    (σ : Representation ℂ ((B ⊓ K).comap qF) W) [Representation.IsIrreducible σ]
    (η : Representation ℂ (K.comap qF) W)
    (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Fₖ)) inferInstance η)
    (rot : J → ℝ → K.comap qF)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fₖ) ∞ (rot i))
    (h₀ : ∀ i, rot i 0 = 1)
    (hmul : ∀ i t z, rot i (t + z) = rot i t * rot i z)
    (hper : ∀ i, rot i (4 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) = ⊤)
    (hηlevel : HasRepresentationLevelAtMost inferInstance η hη
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, Fₖ)) (rot i) (h₀ i)) (1 / 2))
    (hrot : ∀ (x : C.preimage (B ⊓ K)) i,
      (∀ t, (C.proj (x : X))⁻¹ * qF (rot i t) * C.proj (x : X) = qF (rot i t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * qF (rot i t) * C.proj (x : X) = qF (rot i (-t))))
    (endM : J → (B ⊓ K).comap qF)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let hp : ∀ x, qF (c x) = p x := fun x ↦
      (DFunLike.congr_fun hqF (c x)).trans ((congrArg C.proj (hc x)).trans (DFunLike.congr_fun hpF x).symm)
    let eK := coveringPreimageContinuousMulEquiv p qF c hp K
    let γ (i : J) (t : ℝ) := eK.symm (rot i t)
    let hγ₀ (i : J) : γ i 0 = 1 := (congrArg eK.symm (h₀ i)).trans eK.symm.map_one
    let iM : (B ⊓ K).comap qF →* K.comap qF := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let iQ : (B ⊓ K).comap p →* K.comap p := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let jM : (B ⊓ K).comap qF →* C.preimage (B ⊓ K) :=
      ((doubleCoverPullbackToTotal C f).comp ((B ⊓ K).comap qF).subtype).codRestrict _
        (fun x ↦ by change q (x : P) ∈ B ⊓ K; rw [← hqF]; exact x.property)
    let jQ : (B ⊓ K).comap p →* C.preimage (B ⊓ K) :=
      (g.comp ((B ⊓ K).comap p).subtype).codRestrict _
        (fun x ↦ by change (C.proj.comp g) (x : Q) ∈ B ⊓ K; rw [← hpF]; exact x.property)
    ∀ [ChartedSpace FQₖ (K.comap p)] [LieGroup 𝓘(ℝ, FQₖ) ∞ (K.comap p)]
      (mQ : B.comap p →* (B ⊓ K).comap p) [ConnectedSpace mQ.ker],
      mQ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
        MonoidHom.id ((B ⊓ K).comap p) →
    ∀ (ℓQ : B.comap p →* Multiplicative A),
      (∀ x, d (ℓQ x).toAdd = (ℓ₀ (p.subgroupComap B x)).toAdd) →
    ∀ (τ : Representation ℂ ((B ⊓ K).comap p) V) [Representation.IsIrreducible τ]
      (μ : Representation ℂ (K.comap p) V)
      (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, FQₖ)) inferInstance μ),
      HasRepresentationLevelAtMost inferInstance μ hμ
        (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, FQₖ)) (γ i) (hγ₀ i)) (1 / 2) →
    (∀ i, iM (endM i) = rot i Real.pi) →
    μ.comp iQ = τ → η.comp iM = σ →
    (∃ a : Representation.IntertwiningMap τ (ρ.comp jQ), Function.Injective a) →
    (∃ a : Representation.IntertwiningMap σ (ρ.comp jM), Function.Injective a) →
    let R := normalizedPrincipalSeries 𝓘(ℝ, FQ) (B.comap p) (K.comap p) mQ ℓQ τ roots ν
    let S := normalizedPrincipalSeries 𝓘(ℝ, F) (B.comap qF) (K.comap qF) m ℓ σ roots ν
    let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
    let : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
    (IsUnitarizableDistinguishedConstituent R.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) (B.comap p) (K.comap p) mQ ℓQ τ roots ν) μ ↔
    IsUnitarizableDistinguishedConstituent S.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) (B.comap qF) (K.comap qF) m ℓ σ roots ν) η) := by
  subst qF
  subst p
  let p := C.proj.comp g
  intro hp eK γ hγ₀ iM iQ jM jQ _ _ mQ _ hQ ℓQ hlogQ
    τ _ μ hμ hμlevel hend hτ hσ ⟨v, hv⟩ hσemb R S addR addS
  let := addR
  let := addS
  let eM := coveringPreimageContinuousMulEquiv p q c hp (B ⊓ K)
  let eB := coveringPreimageContinuousMulEquiv p q c hp B
  let τ' := τ.comp eM.symm.toMonoidHom
  let μ' := μ.comp eK.symm.toMonoidHom
  let : Representation.IsIrreducible τ' :=
    (irreducible_comp_surjective_iff eM.symm.toMonoidHom eM.symm.surjective τ).mpr inferInstance
  have heK : ContMDiff 𝓘(ℝ, Fₖ) 𝓘(ℝ, FQₖ) ∞ eK.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.symm.toMonoidHom eK.symm.continuous
  let hμ' := hμ.comp eK.symm.toMonoidHom heK
  have hγ (i : J) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, FQₖ) ∞ (γ i) := heK.comp (hs i)
  have hμ'level := hasRepresentationLevelAtMost_comp_of_restricted_rotations
    inferInstance μ hμ eK.symm.toMonoidHom heK id γ rot hγ hs hγ₀ h₀
    (fun _ _ ↦ rfl) (1 / 2) hμlevel
  have hres : μ'.comp iM = τ' := by
    apply MonoidHom.ext
    intro x
    change μ (eK.symm (iM x)) = τ (eM.symm x)
    have hx : eK.symm (iM x) = iQ (eM.symm x) := Subtype.ext rfl
    rw [hx]
    exact DFunLike.congr_fun hτ (eM.symm x)
  have hj : jQ.comp eM.symm.toMonoidHom = jM := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    change g (c.symm x) = doubleCoverPullbackToTotal C f x
    rw [← hc, c.apply_symm_apply]
  have hτemb : ∃ a : Representation.IntertwiningMap τ' (ρ.comp jM), Function.Injective a := by
    refine ⟨⟨v.toLinearMap, fun x ↦ ?_⟩, hv⟩
    have hx := v.isIntertwining' (eM.symm x)
    have hy : jQ (eM.symm x) = jM x := DFunLike.congr_fun hj x
    change v.toLinearMap.comp (τ (eM.symm x)) = (ρ (jQ (eM.symm x))).comp v.toLinearMap at hx
    rw [hy] at hx
    exact hx
  have hlogs (x : B.comap p) : ℓ (eB x) = ℓQ x := by
    apply Multiplicative.toAdd.injective
    apply hd
    rw [hlog, hlogQ]
    exact congrArg (fun y : B ↦ (ℓ₀ y).toAdd) (Subtype.ext (hp x))
  let : DiscreteTopology ((B ⊓ K).comap q) := Finite.instDiscreteTopology
  let T := normalizedPrincipalSeries 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ τ' roots ν
  let : AddCommGroup T.toSubmodule := Submodule.addCommGroup (R := ℂ) T.toSubmodule
  have hcompare :
      IsUnitarizableDistinguishedConstituent R.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) (B.comap p) (K.comap p) mQ ℓQ τ roots ν)
        (μ'.comp eK.toMonoidHom) ↔
      IsUnitarizableDistinguishedConstituent T.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ τ' roots ν) μ' :=
    normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv_of_logarithm
      (FQ := FQ) (FE := F) p q c hp (M := B ⊓ K) inf_le_left mQ m hm hQ hret ℓQ ℓ hlogs τ roots ν μ'
  have hback : μ'.comp eK.toMonoidHom = μ := by
    apply MonoidHom.ext
    intro x
    exact congrArg μ (eK.symm_apply_apply x)
  rw [hback] at hcompare
  exact hcompare.trans
    (doubleCoverPullback_distinguished_unitarizable_iff_of_cartan_constituents
      C f B K hlift m hm hret ℓ ℓ₀ d hd hlog ρ τ' σ μ' η hμ' hη rot hs h₀ hmul hper hgen
      hμ'level hηlevel hrot endM roots ν hend hres hσ hτemb hσemb)

end PullbackConjugation

end Langlands.RealCoveringGroups
