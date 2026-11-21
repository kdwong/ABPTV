import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralEvaluationPropagation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineNormalizedInducingDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanWeyl

/-! # Infinitesimal characters of a fixed covering inducing family -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isCartanSubalgebra_comap_lieEquiv
attribute [local instance] isTriangularizable_comap_lieEquiv
attribute [local instance] isCartanSubalgebra_complexifiedLieSubalgebra

local instance inducingFamilyCharacterRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance inducingFamilyCharacterFiniteLie
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The Borel image and Cartan logarithm of the given inducing family
determine one opposite projection and the infinitesimal character of
each member of the family.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_covering_inducingFamily_character
    {EG EE EB EK G E A M D : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [T2Space E] [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, EE)) C)
    (B K : Subgroup E)
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K] [ConnectedSpace K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EE) ∞ (B.subtype : B → E))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EE) ∞ (K.subtype : K → E))
    (hBK : ∀ x : E, ∃ (b : B) (k : K), (b : E) * (k : E) = x)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (C.proj.comp B.subtype)).toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (c : a ≃ₗ[ℝ] A) (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : B ↦ (logA x).toAdd))
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp B.subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun x : B ↦ (logA x).toAdd) 1 Y =
        c ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp B.subtype) 1 Y, hY⟩)
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R) :
    let r := LieEquiv.ofBijective (LieGroups.homLieHom C.proj hC.2) (hC.bijective_mfderiv 1)
    let ahat := a.comap r.toLieHom
    let h := complexifiedLieSubalgebra ahat
    let Lhat := GroupLieAlgebra 𝓘(ℝ, EE) E
    let g := ℂ ⊗[ℝ] Lhat
    let U := UniversalEnvelopingAlgebra ℂ g
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    let Hhat : ahat := ⟨r.symm H, show r (r.symm H) ∈ a from
      (r.apply_symm_apply (H : GroupLieAlgebra 𝓘(ℝ, EG) G)).symm ▸ H.property⟩
    let HC := realTensorCartanInclusion ahat Hhat
    ∃ pHC : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h,
      (∀ z : Subalgebra.center ℂ U, (z : U) -
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl) (pHC z) ∈
        Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra h HC) (v : U),
          u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}) ∧
      ∀ (ν : A →ₗ[ℝ] ℂ), ∃ cartanChar : h →ₗ⁅ℂ⁆ ℂ,
        (∀ (X : ahat) (Z : h), (Z : g) = 1 ⊗ₜ[ℝ] (X : Lhat) →
          cartanChar Z = (ν + ρ) (c ⟨r X, X.property⟩)) ∧
        ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
          [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] (δ : Representation ℂ M W),
          let P := normalizedPrincipalSeries 𝓘(ℝ, EE) B K m logA δ roots ν
          let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
          HasInfinitesimalCharacter (g := g) (V := P.toSubmodule)
            (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) B K m logA δ roots ν)
            ((UniversalEnvelopingAlgebra.lift ℂ cartanChar).comp pHC) := by
  classical
  intro r ahat h Lhat g U roots ρ Hhat HC
  let : IsKilling ℝ Lhat := r.symm.isKilling
  let : IsKilling ℂ g := isKilling_complexification
  have hH : r (Hhat : Lhat) = (H : GroupLieAlgebra 𝓘(ℝ, EG) G) := r.apply_symm_apply _
  have hHC : (HC : g) = 1 ⊗ₜ[ℝ] (Hhat : Lhat) := rfl
  have hregHat := regular_comap_lieEquiv r a H Hhat hH hreg
  have hregC := complexified_cartan_root_regular_of_real ahat Hhat HC hHC hregHat
  obtain ⟨pHC, hcong, huniq⟩ := existsUnique_opposite_harishChandra_projection_positive h HC hregC
  refine ⟨pHC, hcong, fun ν ↦ ?_⟩
  have hmap : ahat.map r.toLieHom = a := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      refine ⟨r.symm X, ?_, r.apply_symm_apply X⟩
      change r (r.symm X) ∈ a
      simpa only [r.apply_symm_apply] using hX
  let eA : ahat ≃ₗ[ℝ] A :=
    ((r.ofSubalgebras ahat a hmap).toLinearEquiv).trans c
  have heA (X : ahat) : eA X = c ⟨r X, X.property⟩ := rfl
  obtain ⟨cartanChar, hCartanChar, _⟩ := existsUnique_complexified_cartan_character ahat ((ν + ρ).comp eA.toLinearMap)
  refine ⟨cartanChar, fun X Z hZ ↦ (hCartanChar X Z hZ).trans (congrArg (ν + ρ) (heA X)), ?_⟩
  intro W _ _ _ _ _ δ P instP
  let dB := LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EE)) B.subtype
  have hcomp : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (C.proj.comp B.subtype)).toLinearMap = r.toLinearMap.comp dB.toLinearMap := by
    ext Y
    exact DFunLike.congr_fun (LieGroups.homLieDifferential_comp B.subtype C.proj hB hC.2) Y
  have hBhatImage : dB.toLinearMap.range = ahat.toSubmodule ⊔
      (⨆ β : {β : ahat.root // 0 < β.1 Hhat}, (rootSpace ahat (β.1.1 : ahat → ℝ)).toSubmodule) := by
    have he : (r.toLinearMap.comp dB.toLinearMap).range.comap r.toLinearMap = dB.toLinearMap.range := by
      rw [LinearMap.range_comp, Submodule.comap_map_eq_of_injective r.injective]
    rw [← he, ← hcomp, hBimage]
    exact cartan_sup_positive_root_sum_comap_lieEquiv r a H Hhat hH
  let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) B K m logA δ roots ν
  have hCartan (X : ahat) (f : P.toSubmodule) :
      (d (1 ⊗ₜ[ℝ] (X : Lhat)) f).val.val 1 = (ν + ρ) (eA X) • f.val.val 1 := by
    have hx : (X : Lhat) ∈ dB.toLinearMap.range :=
      hBhatImage.symm ▸ Submodule.mem_sup_left X.property
    obtain ⟨Y, hY⟩ := hx
    have hy : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EE) B.subtype 1 Y = (X : Lhat) := hY
    have hz : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp B.subtype) 1 Y = r (X : Lhat) := by
      exact (LinearMap.congr_fun hcomp Y).trans (congrArg r hy)
    have hmem : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp B.subtype) 1 Y ∈ a := hz ▸ X.property
    have hlogY := (hlogCartan Y hmem).trans
      (congrArg c (Subtype.ext hz : (⟨_, hmem⟩ : a) = ⟨r X, X.property⟩))
    rw [← hy]
    have hval := original_normalizedPrincipalSeries_borel_identity_value_of_discrete_cartan
      𝓘(ℝ, EE) B K 𝓘(ℝ, EB) hB m logA δ hm hlog roots ν f Y
    rw [hlogY, ← heA X] at hval
    exact hval
  let : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hRd := injective_mfderiv_of_finite_ker R hR
  let Rhat := R.comp C.proj
  have hRhat : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, D) ∞ Rhat := hR.comp hC.2
  have hRhatd : Function.Injective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, D)) Rhat) := by
    rw [LieGroups.homLieDifferential_comp C.proj R hC.2 hR]
    exact hRd.comp (hC.bijective_mfderiv 1).injective
  have hpositive (X : Lhat) (hX : X ∈ (⨆ β : {β : ahat.root // 0 < β.1 Hhat},
      (rootSpace ahat (β.1.1 : ahat → ℝ)).toSubmodule)) (f : P.toSubmodule) :
      (d (1 ⊗ₜ[ℝ] X) f).val.val 1 = 0 :=
    original_normalizedPrincipalSeries_positive_identity_zero_of_discrete_cartan
      𝓘(ℝ, EE) B K 𝓘(ℝ, EB) hB Rhat hRhat hRhatd ahat Hhat hregHat
      hBhatImage m logA δ hm hlog roots ν f X hX
  obtain ⟨cartanChar', qHC, hCartanChar', hq, χ, hχ, hinf⟩ :=
    exists_normalizedPrincipalSeries_infinitesimal_character_of_real_identities
      𝓘(ℝ, EE) B K 𝓘(ℝ, EK) hK hBK ahat Hhat HC hHC hregHat eA
      m logA δ roots ν hCartan hpositive
  have hEq : cartanChar' = cartanChar := by
    have hz : cartanChar'.toLinearMap - cartanChar.toLinearMap = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul ahat
      intro X hX
      change cartanChar' ⟨_, hX⟩ - cartanChar ⟨_, hX⟩ = 0
      rw [hCartanChar' X ⟨_, hX⟩ rfl, hCartanChar X ⟨_, hX⟩ rfl]
      change (ν + ρ) (eA X) - (ν + ρ) (eA X) = 0
      exact sub_self _
    exact LieHom.ext fun X ↦ DFunLike.congr_fun (sub_eq_zero.mp hz) X
  rwa [hχ, hEq, huniq qHC hq] at hinf

end Langlands.RealCoveringGroups
