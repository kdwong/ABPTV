import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation82b

/-! # Compact types on the pullback of a single simple factor -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- A genuine Cartan constituent on a simple factor extends to the compact subgroup.
On the connected component, each occurring Cartan constituent has a compact
extension of level at most one half with the same unitarity criterion.
For a split pullback this is the spherical criterion on the base.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLeviFactor_exists_compactType_and_unitarizable_iff
    {G X H F EB EK Eₖ A A₀ U W I J : Type}
    [Group G] [Group X] [Group H] [TopologicalSpace X] [TopologicalSpace H]
    [IsTopologicalGroup X] [IsTopologicalGroup H] [T2Space X] [T2Space H] [ConnectedSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup A₀] [Module ℝ A₀]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
    (C : AlgebraicDoubleCover G X) (f : H →* G) [Finite f.ker]
    (B K : Subgroup G) [ChartedSpace Eₖ (C.preimage K)] [LieGroup 𝓘(ℝ, Eₖ) ∞ (C.preimage K)]
    (κ : Representation ℂ (C.preimage K) U)
    (hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance κ)
    (ξ : J → ℝ → C.preimage K) (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ) ∞ (ξ j))
    (hξ₀ : ∀ j, ξ j 0 = 1) (hξneg : ∀ j t, ξ j (-t) = (ξ j t)⁻¹)
    (hκlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ)) (ξ j) (hξ₀ j)) (1 / 2))
    (hκend : ∀ j, ¬ Module.End.HasEigenvalue (κ (ξ j Real.pi)) (-1))
    (hlift : ∀ x : C.preimage (B ⊓ K), ∃ a : H ≃ₜ* H, ∀ y,
      f (a y) = C.proj (x : X) * f y * (C.proj (x : X))⁻¹)
    (ℓ₀ : B →* Multiplicative A₀) (d : A →ₗ[ℝ] A₀) (hd : Function.Injective d)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := doubleCoverPullbackSubgroup C f
    let D := doubleCoverPullback C f
    let R := Subgroup.connectedComponentOfOne P
    let pR := D.proj.comp R.subtype
    let qF := f.comp D.proj
    let qR := f.comp pR
    let B_H := B.comap f
    let K_H := K.comap f
    let BF := D.preimage B_H
    let KF := D.preimage K_H
    let MF := D.preimage (B_H ⊓ K_H)
    let BR := B_H.comap pR
    let KR := K_H.comap pR
    let MR := (B_H ⊓ K_H).comap pR
    let i₀ : C.preimage (B ⊓ K) →* C.preimage K := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let iF : MF →* KF := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let iR : MR →* KR := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let jF : MF →* C.preimage (B ⊓ K) := doubleCoverPullbackPreimageToAmbient C f (B ⊓ K)
    let jR : MR →* C.preimage (B ⊓ K) := jF.comp (R.subtype.subgroupComap MF)
    let kF : KF →* C.preimage K := doubleCoverPullbackPreimageToAmbient C f K
    let kR : KR →* C.preimage K := kF.comp (R.subtype.subgroupComap KF)
    let ρ := κ.comp i₀
    IsIrreducible ρ → ρ (preimageCover C (B ⊓ K)).z = -1 →
    IsCoveringMap (D.proj : P → H) →
    (ConnectedSpace P ∨ ∃ s : H →* P, Continuous s ∧ D.proj.comp s = MonoidHom.id H) →
    (∀ x : ↥(B_H ⊓ K_H), x ^ 2 = 1) →
    ∀ [DiscreteTopology ↥(B_H ⊓ K_H)] (mBase : B_H →* ↥(B_H ⊓ K_H)),
      Continuous mBase → (∀ x, mBase (Subgroup.inclusion inf_le_left x) = x) →
    ∀ [ChartedSpace F P] [LieGroup 𝓘(ℝ, F) ∞ P]
      [ChartedSpace F R] [LieGroup 𝓘(ℝ, F) ∞ R]
      [ChartedSpace EB BF] [LieGroup 𝓘(ℝ, EB) ∞ BF]
      [ChartedSpace EK KF] [LieGroup 𝓘(ℝ, EK) ∞ KF] [CompactSpace KF] [Finite MF]
      [ChartedSpace EK KR] [LieGroup 𝓘(ℝ, EK) ∞ KR],
    ∀ (b : P → BF) (k : P → KF),
      (∀ x, (b x : P) * (k x : P) = x) →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EB) ∞ b → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EK) ∞ k →
    ∀ (mF : BF →* MF) (mR : BR →* MR)
      [connF : ConnectedSpace mF.ker] [connR : ConnectedSpace mR.ker],
      Continuous mF → Continuous mR →
      mF.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) = MonoidHom.id MF →
      mR.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) = MonoidHom.id MR →
    ∀ (logBase : B_H →* Multiplicative A),
    let ℓF := logBase.comp (D.proj.subgroupComap B_H)
    let ℓR := logBase.comp (pR.subgroupComap B_H)
    ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : BF ↦ (ℓF x).toAdd) →
    (∀ x : BF, d (ℓF x).toAdd = (ℓ₀ (qF.subgroupComap B x)).toAdd) →
    ∀ (γ : I → ℝ → KR) (_hsγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK) ∞ (γ i))
      (hγ₀ : ∀ i, γ i 0 = 1),
      (∀ i s t, γ i (s + t) = γ i s * γ i t) → (∀ i, γ i (4 * Real.pi) = 1) →
      (Subgroup.closure (Set.range fun x : I × ℝ ↦ γ x.1 x.2) = ⊤) →
    ∀ (endR : I → MR), (∀ i, iR (endR i) = γ i Real.pi) →
      (Function.Injective pR → Subgroup.closure (Set.range endR) = ⊤) →
      (∀ i, ∃ j : J, (∀ t, kR (γ i t) = ξ j t) ∨ (∀ t, kR (γ i t) = ξ j (-t))) →
      (∀ (x : C.preimage (B ⊓ K)) i,
        (∀ t, (C.proj (x : X))⁻¹ * qR (γ i t) * C.proj (x : X) = qR (γ i t)) ∨
          (∀ t, (C.proj (x : X))⁻¹ * qR (γ i t) * C.proj (x : X) = qR (γ i (-t)))) →
    ∀ (σ : Representation ℂ MF W) [IsIrreducible σ],
      (∃ e : IntertwiningMap σ (ρ.comp jF), Function.Injective e) →
    let factorUnitary (η : Representation ℂ KF W) : Prop :=
      let FF := normalizedPrincipalSeries 𝓘(ℝ, F) BF KF mF ℓF σ roots ν
      let : AddCommGroup FF.toSubmodule := Submodule.addCommGroup (R := ℂ) FF.toSubmodule
      IsUnitarizableDistinguishedConstituent FF.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) BF KF mF ℓF σ roots ν) η
    ∃ η : Representation ℂ KF W, η.comp iF = σ ∧
      (ConnectedSpace P → OriginalLeviFullCompactData (EK := EK) D B_H K_H
        (fun i t ↦ pR (γ i t)) σ η) ∧
      ((∃ s : H →* P, Continuous s ∧ D.proj.comp s = MonoidHom.id H) →
        (factorUnitary η ↔ SphericalPrincipalSeriesUnitarizable (F := F) B_H K_H mBase logBase roots ν)) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
        [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
        (τ : Representation ℂ MR V) [IsIrreducible τ],
        (∃ e : IntertwiningMap τ (ρ.comp jR), Function.Injective e) →
        ∃ (μ : Representation ℂ KR V) (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μ),
          μ.comp iR = τ ∧
          HasRepresentationLevelAtMost inferInstance μ hμ
            (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, EK)) (γ i) (hγ₀ i)) (1 / 2) ∧
          let FR := normalizedPrincipalSeries 𝓘(ℝ, F) BR KR mR ℓR τ roots ν
          let : AddCommGroup FR.toSubmodule := Submodule.addCommGroup (R := ℂ) FR.toSubmodule
          IsUnitarizableDistinguishedConstituent FR.toRepresentation
            (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) BR KR mR ℓR τ roots ν) μ ↔ factorUnitary η := by
  classical
  intro P D R pR qF qR B_H K_H BF KF MF BR KR MR i₀ iF iR jF jR kF kR ρ
    hρ hz hcov hclass hsq _ mBase hmBase hretBase
    _ _ chartR lieR _ _ chartKF lieKF _ finiteMF chartKR lieKR b k hbk hb hk
    mF mR connF connR hmF hmR hretF hretR logBase ℓF ℓR hℓF hlogF
    γ hsγ hγ₀ hγmul hγper hγgen endR hend hgenEnd hmatch hrot σ _ ⟨vF, hvF⟩ factorUnitary
  let : IsIrreducible ρ := hρ
  have hD := hcov.isLocalHomeomorph
  have hFK (x : MF) : kF (iF x) = i₀ (jF x) := Subtype.ext rfl
  have hRK (x : MR) : kR (iR x) = i₀ (jR x) := Subtype.ext rfl
  let z := (preimageCover D (B_H ⊓ K_H)).z
  have hzσ : σ z = -1 := by
    apply LinearMap.ext
    intro x
    apply hvF
    change vF (σ z x) = vF (-x)
    rw [vF.isIntertwining, map_neg]
    change ρ (jF z) (vF x) = -(vF x)
    rw [show jF z = (preimageCover C (B ⊓ K)).z from Subtype.ext rfl, hz]
    rfl
  have hps (i : I) : ¬ Module.End.HasEigenvalue ((ρ.comp jR) (endR i)) (-1) := by
    change ¬ Module.End.HasEigenvalue (κ (i₀ (jR (endR i)))) (-1)
    rw [← hRK, hend]
    obtain ⟨j, h | h⟩ := hmatch i
    · rw [h]; exact hκend j
    · rw [h, hξneg, hasEigenvalue_inv_neg_one_iff]; exact hκend j
  rcases hclass with hconnected | ⟨s, hs, hsproj⟩
  · let : ConnectedSpace P := hconnected
    let w := doubleCoverPullbackToTotal C f
    let : ChartedSpace EK (K.comap qF) := chartKF
    let : LieGroup 𝓘(ℝ, EK) ∞ (K.comap qF) := lieKF
    let : Finite ↥((B ⊓ K).comap qF) := finiteMF
    let : ChartedSpace EK (K.comap qR) := chartKR
    let : LieGroup 𝓘(ℝ, EK) ∞ (K.comap qR) := lieKR
    obtain ⟨e, he⟩ := exists_topologicalMulEquiv_connectedComponent_of_connected_equiv
      (ContinuousMulEquiv.refl P)
    let c := e.symm
    have hc (x : R) : c x = (x : P) :=
      (DFunLike.congr_fun he (c x)).symm.trans (congrArg Subtype.val (e.apply_symm_apply x))
    have hproj (x : R) : qF (c x) = qR x := congrArg qF (hc x)
    let cK := coveringPreimageContinuousMulEquiv qR qF c hproj K
    let cM := coveringPreimageContinuousMulEquiv qR qF c hproj (B ⊓ K)
    let rot (i : I) (t : ℝ) := cK (γ i t)
    let endF (i : I) := cM (endR i)
    let : CompleteSpace Eₖ := FiniteDimensional.complete ℝ Eₖ
    let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
    have hcK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EK) ∞ cK :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom cK.toMonoidHom cK.continuous
    have hsrot (i : I) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK) ∞ (rot i) := hcK.comp (hsγ i)
    have hrot₀ (i : I) : rot i 0 = 1 := (congrArg cK (hγ₀ i)).trans cK.map_one
    have hmul (i : I) (t z : ℝ) : rot i (t + z) = rot i t * rot i z := by
      exact (congrArg cK (hγmul i t z)).trans (cK.map_mul _ _)
    have hper (i : I) : rot i (4 * Real.pi) = 1 := (congrArg cK (hγper i)).trans cK.map_one
    have hgen : Subgroup.closure (Set.range fun x : I × ℝ ↦ rot x.1 x.2) = ⊤ := by
      change Subgroup.closure (Set.range (cK.toMonoidHom ∘ fun x : I × ℝ ↦ γ x.1 x.2)) = ⊤
      rw [Set.range_comp, ← MonoidHom.map_closure, hγgen,
        Subgroup.map_top_of_surjective _ cK.surjective]
    have hendF (i : I) : iF (endF i) = rot i Real.pi :=
      Subtype.ext (congrArg (fun x : KR ↦ c (x : R)) (hend i))
    have hrotproj (i : I) (t : ℝ) : qF (rot i t) = qR (γ i t) := hproj (γ i t : R)
    have hrotF (x : C.preimage (B ⊓ K)) (i : I) :
        (∀ t, (C.proj (x : X))⁻¹ * qF (rot i t) * C.proj (x : X) = qF (rot i t)) ∨
          (∀ t, (C.proj (x : X))⁻¹ * qF (rot i t) * C.proj (x : X) = qF (rot i (-t))) := by
      simpa only [hrotproj] using hrot x i
    have hcont : Continuous kF := by
      apply continuous_induced_rng.mpr
      change Continuous (fun x : KF ↦ ((x : P) : H × X).2)
      exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hkF : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, Eₖ) ∞ kF :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom kF hcont
    let β : Representation ℂ KF U := κ.comp kF
    let hβ := hκ.comp kF hkF
    have hrotK (i : I) (t : ℝ) : kF (rot i t) = kR (γ i t) :=
      Subtype.ext (congrArg w (hc (γ i t : R)))
    choose j hj using hmatch
    have hβlevel := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
      inferInstance κ hκ kF hkF j ξ rot hsξ hsrot hξ₀ hrot₀
      (fun i ↦ by simpa only [hrotK] using hj i) (1 / 2) hκlevel
    have hβM : β.comp iF = ρ.comp jF :=
      MonoidHom.ext (fun x ↦ congrArg κ (hFK x))
    let vF' : IntertwiningMap σ (β.comp iF) :=
      ⟨vF.toLinearMap, fun x ↦ by rw [hβM]; exact vF.isIntertwining' x⟩
    have hvF' : Function.Injective vF' := hvF
    obtain ⟨compactType, hη, hηres, hηlevel, _⟩ := exists_compactExtension_of_cartanEmbedding
      iF β hβ rot hsrot hrot₀ hmul hper hgen hβlevel endF hendF σ vF' hvF'
    refine ⟨compactType, hηres, ?_, ?_, ?_⟩
    · intro _
      refine ⟨hzσ, chartKF, lieKF, rot, hrot₀, hη, (fun i ↦ (hsrot i).continuous), ?_, ?_, hηlevel⟩
      · intro i t
        exact congrArg D.proj (hc (γ i t : R))
      · intro i
        refine ⟨endF i, hendF i, ?_⟩
        have hCartan : jF (endF i) = jR (endR i) :=
          Subtype.ext (congrArg w (hc (endR i : R)))
        have hambient : ¬ Module.End.HasEigenvalue (ρ (jF (endF i))) (-1) := by
          rw [hCartan]
          exact hps i
        intro heig
        obtain ⟨v, hv, hv₀⟩ := heig.exists_hasEigenvector
        apply hambient
        refine Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ hv₀ (hvF (h.trans vF.map_zero.symm))⟩
        let x : MF := endF i
        have hvσ : σ x v = (-1 : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
        exact (IntertwiningMap.isIntertwining σ (ρ.comp jF) vF x v).symm.trans
          ((congrArg vF hvσ).trans (vF.map_smul _ _))
    · rintro ⟨s, hs, hsproj⟩
      exact (doubleCover_not_exists_continuous_section D hcov
        ⟨⟨s, hs⟩, funext (DFunLike.congr_fun hsproj)⟩).elim
    intro V _ _ _ _ _ τ _ ⟨vR, hvR⟩
    let τ' := τ.comp cM.symm.toMonoidHom
    let : IsIrreducible τ' :=
      (irreducible_comp_surjective_iff cM.symm.toMonoidHom cM.symm.surjective τ).mpr inferInstance
    have hRtoF (x : MF) : jR (cM.symm x) = jF x :=
      Subtype.ext (congrArg w ((hc (c.symm (x : P))).symm.trans (c.apply_symm_apply x)))
    let a : IntertwiningMap τ' (β.comp iF) :=
      ⟨vR.toLinearMap, fun x ↦ by
        rw [hβM]
        have h := vR.isIntertwining' (cM.symm x)
        change vR.toLinearMap.comp (τ (cM.symm x)) =
          (ρ (jR (cM.symm x))).comp vR.toLinearMap at h
        rwa [hRtoF] at h⟩
    obtain ⟨μ', hμ', hres', hμlevel', _⟩ := exists_compactExtension_of_cartanEmbedding
      iF β hβ rot hsrot hrot₀ hmul hper hgen hβlevel endF hendF τ' a hvR
    let compactRep := μ'.comp cK.toMonoidHom
    let hμ := hμ'.comp cK.toMonoidHom hcK
    refine ⟨compactRep, hμ, ?_, ?_, ?_⟩
    · apply MonoidHom.ext
      intro x
      change μ' (cK (iR x)) = τ x
      have hx : cK (iR x) = iF (cM x) := Subtype.ext rfl
      rw [hx, show μ' (iF (cM x)) = τ (cM.symm (cM x)) from DFunLike.congr_fun hres' (cM x),
        cM.symm_apply_apply]
    · exact hasRepresentationLevelAtMost_comp_of_restricted_rotations
        inferInstance μ' hμ' cK.toMonoidHom hcK id rot γ hsrot hsγ hrot₀ hγ₀
        (fun _ _ ↦ rfl) (1 / 2) hμlevel'
    intro FR addP
    let := addP
    let eB := coveringPreimageContinuousMulEquiv qR qF c hproj B
    have hlog (x : BR) : ℓF (eB x) = ℓR x :=
      congrArg logBase (Subtype.ext (congrArg D.proj (hc (x : R))))
    let : DiscreteTopology MF := Finite.instDiscreteTopology
    let mF' : B.comap qF →* ↥((B ⊓ K).comap qF) := mF
    let mR' : B.comap qR →* ↥((B ⊓ K).comap qR) := mR
    let : ConnectedSpace mF'.ker := connF
    let : ConnectedSpace mR'.ker := connR
    let : DiscreteTopology ↥((B ⊓ K).comap qF) := Finite.instDiscreteTopology
    have hcompare :=
      normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv_of_logarithm
        (FQ := F) (FE := F) (A := A) (V := V) (W := V) qR qF c hproj
        (B := B) (K := K) (M := B ⊓ K) inf_le_left
        mR' mF' hmF hretR hretF ℓR ℓF hlog τ roots ν μ'
    have hprojF : qF = C.proj.comp w := MonoidHom.ext fun x ↦ x.property
    have hτ : ∃ t : IntertwiningMap τ' (ρ.comp jF), Function.Injective t :=
      ⟨⟨a.toLinearMap, fun x ↦ by rw [← hβM]; exact a.isIntertwining' x⟩, hvR⟩
    have htransfer := doubleCoverPullback_distinguished_unitarizable_iff_of_cartan_constituents
        (F := F) (Fₖ := EK) (V := V) (W := W) (U := U) (J := I)
        C f qF hprojF B K hlift mF' hmF hretF ℓF ℓ₀ d hd hlogF ρ τ' σ μ' compactType
        hμ' hη rot hsrot hrot₀ hmul hper hgen hμlevel' hηlevel hrotF endF roots ν
        hendF hres' hηres hτ ⟨vF, hvF⟩
    exact Iff.trans hcompare htransfer
  · obtain ⟨e, _, he⟩ := exists_topologicalMulEquiv_connectedComponent_of_cover_section
      D.proj hD s hs hsproj
    have heproj (x : R) : e.symm x = pR x :=
      (DFunLike.congr_fun he (e.symm x)).symm.trans (congrArg pR (e.apply_symm_apply x))
    have hpRi : Function.Injective pR := (funext heproj) ▸ e.symm.injective
    have hsqR (i : I) : endR i ^ 2 = 1 := by
      apply Subtype.ext
      apply hpRi
      exact congrArg (fun z : ↥(B_H ⊓ K_H) ↦ (z : H)) (hsq (pR.subgroupComap (B_H ⊓ K_H) (endR i)))
    have htriv := representation_eq_one_of_generated_by_involutions (ρ.comp jR) endR (hgenEnd hpRi) hsqR hps
    have hσtriv (x : MF) (hx : (x : P) ∈ R) : σ x = 1 := by
      let y : MR := ⟨⟨x, hx⟩, x.property⟩
      have hj : jF x = jR y := Subtype.ext rfl
      apply LinearMap.ext
      intro w
      apply hvF
      change vF (σ x w) = vF w
      rw [vF.isIntertwining]
      change ρ (jF x) (vF w) = vF w
      rw [hj, show ρ (jR y) = 1 from htriv y]
      rfl
    let : DiscreteTopology MF := Finite.instDiscreteTopology
    let : LocallyConnectedSpace P := ChartedSpace.locallyConnectedSpace F P
    let : Fact (IsOpen (R : Set P)) := ⟨isOpen_connectedComponent⟩
    let qB := R.subtype.subgroupComap BF
    let qM := R.subtype.subgroupComap MF
    let iB : MR →* BR := Subgroup.inclusion (Subgroup.comap_mono inf_le_left)
    have hqB : Continuous qB :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hcoord : (mF.comp qB).comp iB = qM := by
      apply MonoidHom.ext
      intro x
      exact DFunLike.congr_fun hretF (qM x)
    have hmR' : qM.comp mR = mF.comp qB :=
      (compactCartanRetraction_comp_eq_of_connected_ker
        mF mR iB hretR qB hqB hmF qM hcoord).symm
    let : Finite ↥(D.preimage B_H ⊓ D.preimage K_H) := finiteMF
    obtain ⟨compactType, hηres, hConnected, hbase⟩ :=
      splitLeviFactor_extendCartan_and_unitarity_iff (F := F) D hD s hs hsproj
        B_H K_H hsq mF hmF (DFunLike.congr_fun hretF) mR hmR' ℓF hℓF
        b k hbk hb hk σ hzσ hσtriv roots ν
    refine ⟨compactType, hηres, ?_, ?_, ?_⟩
    · intro hconn
      let := hconn
      exact (doubleCover_not_exists_continuous_section D hcov
        ⟨⟨s, hs⟩, funext (DFunLike.congr_fun hsproj)⟩).elim
    · intro _
      exact hbase (m₀_connected := connR) mBase hmBase hretBase logBase (MonoidHom.ext fun _ ↦ rfl)
    intro V _ _ _ _ _ τ _ ⟨vR, hvR⟩
    let compactRep := Representation.trivial ℂ KR V
    let μ₀ := Representation.trivial ℂ KR ℂ
    let τ₀ := Representation.trivial ℂ MR ℂ
    obtain ⟨hμ, hres, _, ⟨eμ⟩, hlevel⟩ :=
      exists_sphericalCompact_extension_on_selectedCartan 𝓘(ℝ, EK) iR jR ρ htriv τ vR hvR
        (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, EK)) (γ a) (hγ₀ a))
    let eτ : Representation.Equiv τ₀ τ :=
      .mk eμ.toLinearEquiv fun x ↦ by
        rw [← hres]
        exact eμ.toIntertwiningMap.isIntertwining' (iR x)
    have hR := normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
      (E := F) BR KR MR mR ℓR τ₀ τ μ₀ compactRep eτ eμ roots ν
    let : Finite MR := Finite.of_injective qM fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun y : MF ↦ (y : P)) h))
    let : DiscreteTopology MR := Finite.instDiscreteTopology
    have hcharts := @normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv_of_logarithm
      H R R F F A ℂ ℂ _ _ _ _ _ _ _ _ _ _ _ _ _ chartR lieR
      (openSubgroupChartedSpace R) (openSubgroupLieGroup 𝓘(ℝ, F) R) _ _ _ _ _ _ _ _ _
      pR pR (ContinuousMulEquiv.refl R) (fun _ ↦ rfl) (B_H ⊓ K_H) B_H K_H inf_le_left
      (inferInstanceAs (DiscreteTopology MR)) mR mR connR hmR hretR hretR ℓR (ℓF.comp qB)
      (fun _ ↦ rfl) τ₀ roots ν μ₀
    exact ⟨compactRep, hμ, hres, hlevel.mono (by norm_num),
      hR.symm.trans (hcharts.trans hConnected.symm)⟩

end Langlands.RealCoveringGroups
