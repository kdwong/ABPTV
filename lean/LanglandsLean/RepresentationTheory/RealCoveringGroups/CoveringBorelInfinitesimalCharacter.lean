import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanLogarithmEvaluation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralEvaluationPropagation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanPullback

/-!
# The original covering Borel factorization and its parameter character

The actual covering Cartan, lifted Borel differential image and original
logarithm factorization give the real Cartan evaluation and positive-root
vanishing identities for the actual normalized induced functions.

The positive roots are the literal finite image of the original positive
base roots in the original torus tangent coordinates. One opposite
Harish-Chandra projection is chosen before quantifying over the parameter.
Uniqueness of that projection identifies every parameterwise construction
with the same fixed projection, and the resulting character acts by
scalars on the entire actual smooth compact-finite induced space.

The covering realization is the faithful base realization composed with
the actual covering projection. Its actual differential is injective;
faithfulness of the covering realization is not assumed.

Multiplicative A denotes the original additive logarithm coordinates
written multiplicatively. Tensor products are ordinary scalar extension.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Classical
open LieAlgebra LieModule Topology

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isCartanSubalgebra_comap_lieEquiv
attribute [local instance] isTriangularizable_comap_lieEquiv
attribute [local instance] isCartanSubalgebra_complexifiedLieSubalgebra

local instance coveringBorelCharacterRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance coveringBorelCharacterFiniteLie
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original covering Borel factorization constructs the normalized
parameter character and scalar action, with a single opposite projection
chosen before quantifying over all original parameters.

The inducing roots are the original positive base roots in the original
torus coordinates. The Cartan and positive-root evaluation identities,
and injectivity of the actual covering realization differential, are derived.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_covering_normalizedPrincipalSeries_character_of_borel_factorization
    {EU ET EG EB Ehat EK U T G Ghat A M₀ Mhat W D : Type*}
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] [CompleteSpace EU]
    [FiniteDimensional ℝ EU]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [FiniteDimensional ℝ ET]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [FiniteDimensional ℝ Ehat]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [Group U] [TopologicalSpace U] [T2Space U] [ChartedSpace EU U]
    [LieGroup 𝓘(ℝ, EU) ∞ U]
    [Group T] [TopologicalSpace T] [T2Space T] [ChartedSpace ET T]
    [LieGroup 𝓘(ℝ, ET) ∞ T]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G]
    [LieGroup 𝓘(ℝ, EG) ∞ G] [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ChartedSpace Ehat Ghat]
    [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    [Group Mhat] [TopologicalSpace Mhat] [DiscreteTopology Mhat]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (i : U →* G) (hi : IsClosedEmbedding i) (his : ContMDiff 𝓘(ℝ, EU) 𝓘(ℝ, EG) ∞ i)
    [ChartedSpace EB i.range] [LieGroup 𝓘(ℝ, EB) ∞ i.range]
    (p : U →* T) (hp : ContMDiff 𝓘(ℝ, EU) 𝓘(ℝ, ET) ∞ p)
    (s : T →* U) (hs : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EU) ∞ s)
    (j : T →* G) (hj : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EG) ∞ j)
    (hjinj : Function.Injective j)
    (hsp : p.comp s = MonoidHom.id T) (hsj : i.comp s = j)
    (c : GroupLieAlgebra 𝓘(ℝ, ET) T ≃ₗ[ℝ] A)
    (m₀ : i.range →* M₀) (hm₀ : Continuous m₀) (k : M₀ →* G)
    (log₀ : i.range →* Multiplicative A)
    (hlog₀ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : i.range ↦ (log₀ x).toAdd))
    (hfactor : ∀ u : U, k (m₀ (i.rangeRestrict u)) *
      j (lieGroupExp (I := 𝓘(ℝ, ET)) (c.symm (log₀ (i.rangeRestrict u)).toAdd)) = j (p u))
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, Ehat)) C)
    (r : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hr : ∀ X, r X = LieGroups.homLieDifferential
      (I := 𝓘(ℝ, Ehat)) (J := 𝓘(ℝ, EG)) C.proj X)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (eT : GroupLieAlgebra 𝓘(ℝ, ET) T ≃ₗ[ℝ] a)
    (_heT : ∀ X, (eT X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      LieGroups.homLieDifferential (I := 𝓘(ℝ, ET)) (J := 𝓘(ℝ, EG)) j X)
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (hQimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      i.range.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (eA : a.comap r.toLieHom ≃ₗ[ℝ] A)
    (hcoords : ∀ X : a.comap r.toLieHom,
      mfderiv 𝓘(ℝ, Ehat) 𝓘(ℝ, EG) C.proj 1
        (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
      mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EG) j 1 (c.symm (eA X)))
    (Hhat : a.comap r.toLieHom)
    (hH : r (Hhat : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) = (H : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (HC : complexifiedLieSubalgebra (a.comap r.toLieHom))
    (hHC : (HC : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
      (1 : ℂ) ⊗ₜ[ℝ] (Hhat : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat))
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRinj : Function.Injective R)
    (K : Subgroup Ghat) [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    [ConnectedSpace K]
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, Ehat) ∞ (K.subtype : K → Ghat))
    (hBK : ∀ g : Ghat, ∃ (b : C.preimage i.range) (k : K), (b : Ghat) * (k : Ghat) = g)
    (mhat : C.preimage i.range →* Mhat) (hmhat : Continuous mhat)
    (δ : Representation ℂ Mhat W) :
    let ahat := a.comap r.toLieHom
    let h := complexifiedLieSubalgebra ahat
    let Uhat := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat)
    let inclusion := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let positiveLeft := Submodule.span ℂ {u : Uhat |
      ∃ (X : positiveRootSubalgebra h HC) (v : Uhat),
        u = UniversalEnvelopingAlgebra.ι ℂ
          (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) * v}
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (Weight.toLinear ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) α.1).comp
        (c.symm.trans eT).toLinearMap)
    let loghat := log₀.comp (C.proj.subgroupComap i.range)
    ∃ pHC : Subalgebra.center ℂ Uhat →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h,
      (∀ z : Subalgebra.center ℂ Uhat, (z : Uhat) - inclusion (pHC z) ∈ positiveLeft) ∧
      ∀ ν : A →ₗ[ℝ] ℂ,
        let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat) (C.preimage i.range) K
          mhat loghat δ roots ν
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) (C.preimage i.range) K
          mhat loghat δ roots ν
        let ρ := (1 / 2 : ℝ) •
          (LinearMap.comp (Algebra.linearMap ℝ ℂ) (∑ α ∈ roots, α))
        ∃ «λ» : h →ₗ⁅ℂ⁆ ℂ,
          (∀ (X : ahat) (Z : h),
            (Z : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
              (1 : ℂ) ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) →
            «λ» Z = (ν + ρ) (eA X)) ∧
          ∃ χ : Subalgebra.center ℂ Uhat →ₐ[ℂ] ℂ,
            χ = (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp pHC ∧
            HasInfinitesimalCharacter d χ := by
  dsimp only
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  let Q := i.range
  let Qhat := C.preimage Q
  let := coverPreimageChartedSpace (V := EB) C Q hC.1
  let : LieGroup 𝓘(ℝ, EB) ∞ Qhat := coverPreimage_lieGroup (V := EB) C Q hC.1
  let ahat := a.comap r.toLieHom
  let : IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) := r.symm.isKilling
  let : IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) :=
    isKilling_complexification
  let h := complexifiedLieSubalgebra ahat
  have hregHat : ∀ β : ahat.root, β.1 Hhat ≠ 0 :=
    regular_comap_lieEquiv r a H Hhat hH hreg
  have hregC := complexified_cartan_root_regular_of_real ahat Hhat HC hHC hregHat
  obtain ⟨pHC, hcong, huniq⟩ :=
    existsUnique_opposite_harishChandra_projection_positive h HC hregC
  refine ⟨pHC, hcong, ?_⟩
  intro ν
  let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
    (fun α ↦ (Weight.toLinear ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) α.1).comp
      (c.symm.trans eT).toLinearMap)
  let loghat := log₀.comp (C.proj.subgroupComap Q)
  let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat) Qhat K mhat loghat δ roots ν
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) Qhat K mhat loghat δ roots ν
  let ρ := (1 / 2 : ℝ) •
    (LinearMap.comp (Algebra.linearMap ℝ ℂ) (∑ α ∈ roots, α))
  have hQ := (smooth_range_subtype_and_mfderiv_range 𝓘(ℝ, EB) i hi his).1
  obtain ⟨hQhat, hQhatImage⟩ :=
    coveringPreimage_differential_range_eq_cartan_sup_positive_roots C.proj hC.1
      hC.isLocalDiffeomorph r hr a H Hhat hH Q hQ hQimage
  have hπ := coverPreimage_proj_isLocalDiffeomorph (V := EB) C Q hC.1
  have hloghat : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞
      (fun x : Qhat ↦ (loghat x).toAdd) := hlog₀.comp hπ.contMDiff
  let : Finite i.ker := by rw [i.ker_eq_bot_iff.mpr hi.injective]; infer_instance
  let : Finite j.ker := by rw [j.ker_eq_bot_iff.mpr hjinj]; infer_instance
  let : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRinj]; infer_instance
  have hii := injective_mfderiv_of_finite_ker i his
  have hji := injective_mfderiv_of_finite_ker j hj
  have hRd : Function.Injective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EG)) (J := 𝓘(ℝ, D)) R) := injective_mfderiv_of_finite_ker R hR
  let Rhat := R.comp C.proj
  have hRhat : ContMDiff 𝓘(ℝ, Ehat) 𝓘(ℝ, D) ∞ Rhat := hR.comp hC.2
  have hRhatd : Function.Injective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, Ehat)) (J := 𝓘(ℝ, D)) Rhat) := by
    rw [LieGroups.homLieDifferential_comp C.proj R hC.2 hR]
    exact hRd.comp (hC.bijective_mfderiv 1).injective
  have hCartan (X : ahat) (f : P.toSubmodule) :
      (d (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat)) f).val.val 1 =
        (ν + ρ) (eA X) • f.val.val 1 := by
    exact original_normalizedPrincipalSeries_cartan_identity_of_borel_factorization
      i hi his p hp s hs j hj hii hji hsp hsj c m₀ hm₀ k log₀ hlog₀ hfactor C hC
      ahat eA hcoords K mhat hmhat δ roots ν X f
  have hpositive (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat)
      (hX : X ∈ (⨆ α : {α : ahat.root // 0 < α.1 Hhat},
        (rootSpace ahat (α.1.1 : ahat → ℝ)).toSubmodule)) (f : P.toSubmodule) :
      (d (1 ⊗ₜ[ℝ] X) f).val.val 1 = 0 := by
    exact original_normalizedPrincipalSeries_positive_identity_zero_of_discrete_cartan
      𝓘(ℝ, Ehat) Qhat K 𝓘(ℝ, EB) hQhat Rhat hRhat hRhatd ahat Hhat hregHat
      hQhatImage mhat loghat δ hmhat hloghat roots ν f X hX
  obtain ⟨«λ», qHC, hvalue, hq, χ, hχ, hinf⟩ :=
    exists_normalizedPrincipalSeries_infinitesimal_character_of_real_identities
      𝓘(ℝ, Ehat) Qhat K 𝓘(ℝ, EK) hK hBK ahat Hhat HC hHC hregHat eA
      mhat loghat δ roots ν hCartan hpositive
  have hqp : qHC = pHC := huniq qHC hq
  refine ⟨«λ», hvalue, χ, ?_, hinf⟩
  rw [hχ, hqp]


end Langlands.RealCoveringGroups
