import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanLogarithmDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineNormalizedInducingDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedSubgroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure

/-!
# Cartan evaluation on the original covered principal series

The actual base Borel closed embedding, its original torus retraction,
and the original Cartan factorization identify the logarithm differential
on the smooth double cover. The original normalized principal-series
Lie action therefore has the prescribed parameter-plus-half-sum Cartan
weight after evaluation at the identity, for every inducing Cartan type.

The map from the covering Borel to the base Borel is constructed from
the actual covering restriction and the existing equivalence onto the
closed image. Its differential is surjective. The original logarithm,
Cartan coordinate isomorphism and induced functions remain unchanged.

`Multiplicative A` denotes the additive real vector coordinates written
as a group. The notation `1 ⊗ₜ[ℝ] X` is the canonical real generator in
the ordinary complexified covering Lie algebra.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold TensorProduct Topology

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] principalSeriesLieGroup

local instance coveringCartanEvaluationRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- For the actual smooth double cover and original base Borel factorization,
the original normalized principal-series Lie action has parameter-plus-half-sum
Cartan weight at the identity in the prescribed original coordinates. -/
theorem original_normalizedPrincipalSeries_cartan_identity_of_borel_factorization
    {EU ET EG EB Ehat U T G Ghat A M₀ Mhat W : Type*}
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
    [Group U] [TopologicalSpace U] [T2Space U] [ChartedSpace EU U]
    [LieGroup 𝓘(ℝ, EU) ∞ U]
    [Group T] [TopologicalSpace T] [T2Space T] [ChartedSpace ET T]
    [LieGroup 𝓘(ℝ, ET) ∞ T]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G]
    [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ChartedSpace Ehat Ghat]
    [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    [Group Mhat] [TopologicalSpace Mhat] [DiscreteTopology Mhat]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (i : U →* G) (hi : IsClosedEmbedding i) (his : ContMDiff 𝓘(ℝ, EU) 𝓘(ℝ, EG) ∞ i)
    [ChartedSpace EB i.range] [LieGroup 𝓘(ℝ, EB) ∞ i.range]
    (p : U →* T) (hp : ContMDiff 𝓘(ℝ, EU) 𝓘(ℝ, ET) ∞ p)
    (s : T →* U) (hs : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EU) ∞ s)
    (j : T →* G) (hj : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EG) ∞ j)
    (hii : Function.Injective (mfderiv 𝓘(ℝ, EU) 𝓘(ℝ, EG) i (1 : U)))
    (hji : Function.Injective (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EG) j (1 : T)))
    (hsp : p.comp s = MonoidHom.id T) (hsj : i.comp s = j)
    (c : GroupLieAlgebra 𝓘(ℝ, ET) T ≃ₗ[ℝ] A)
    (m₀ : i.range →* M₀) (hm₀ : Continuous m₀) (k : M₀ →* G)
    (log₀ : i.range →* Multiplicative A)
    (hlog₀ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : i.range ↦ (log₀ x).toAdd))
    (hfactor : ∀ u : U, k (m₀ (i.rangeRestrict u)) *
      j (lieGroupExp (I := 𝓘(ℝ, ET)) (c.symm (log₀ (i.rangeRestrict u)).toAdd)) = j (p u))
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, Ehat)) C)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat)) (eA : a ≃ₗ[ℝ] A)
    (hcoords : ∀ X : a, mfderiv 𝓘(ℝ, Ehat) 𝓘(ℝ, EG) C.proj 1
      (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
        mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EG) j 1 (c.symm (eA X)))
    (K : Subgroup Ghat) (mhat : C.preimage i.range →* Mhat) (hmhat : Continuous mhat)
    (δ : Representation ℂ Mhat W) (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let loghat := log₀.comp (C.proj.subgroupComap i.range)
    let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat) (C.preimage i.range) K
      mhat loghat δ roots ν
    let ρ := (1 / 2 : ℝ) •
      (LinearMap.comp (Algebra.linearMap ℝ ℂ) (∑ α ∈ roots, α))
    ∀ (X : a) (f : P.toSubmodule),
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) (C.preimage i.range) K
        mhat loghat δ roots ν (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat)) f).val.val 1 =
          (ν + ρ) (eA X) • f.val.val 1 := by
  intro loghat P ρ X f
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  let Q := i.range
  let Qhat := C.preimage Q
  let := coverPreimageChartedSpace (V := EB) C Q hC.1
  let : LieGroup 𝓘(ℝ, EB) ∞ Qhat := coverPreimage_lieGroup (V := EB) C Q hC.1
  let e : Q ≃* U := (MonoidHom.ofInjective hi.injective).symm
  let h : U ≃ₜ Q :=
    (MonoidHom.ofInjective hi.injective).toEquiv.toHomeomorphOfIsInducing
      (hi.toIsEmbedding.codRestrict (i.range : Set G) (fun u ↦ ⟨u, rfl⟩)).isInducing
  have hes : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EU) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMonoidHom h.symm.continuous
  have heis : ContMDiff 𝓘(ℝ, EU) 𝓘(ℝ, EB) ∞ e.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm.toMonoidHom h.continuous
  let π : Qhat →* Q := C.proj.subgroupComap Q
  have hπ : IsLocalDiffeomorph 𝓘(ℝ, EB) 𝓘(ℝ, EB) ∞ π :=
    coverPreimage_proj_isLocalDiffeomorph (V := EB) C Q hC.1
  let q : Qhat →* U := e.toMonoidHom.comp π
  have hq : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EU) ∞ q := hes.comp hπ.contMDiff
  have hqs : Function.Surjective (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EU) q (1 : Qhat)) := by
    have hπs : Function.Surjective
        (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EB)) π) :=
      ((hπ 1).mfderivToContinuousLinearEquiv (by simp)).surjective
    change Function.Surjective
      (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EU)) q)
    rw [LieGroups.homLieDifferential_comp π e.toMonoidHom hπ.contMDiff hes]
    exact (LieGroups.equivLieEquiv e hes heis).surjective.comp hπs
  have hQ := (smooth_range_subtype_and_mfderiv_range 𝓘(ℝ, EB) i hi his).1
  have hb : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Ehat) ∞ (Qhat.subtype : Qhat → Ghat) := by
    have hc : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞
        ((C.proj : Ghat → G) ∘ Qhat.subtype) := hQ.comp hπ.contMDiff
    intro x
    exact contMDiffAt_of_comp_of_injective_mfderiv
      (hC.isLocalDiffeomorph (x : Ghat)).contMDiffAt
      ((hC.isLocalDiffeomorph (x : Ghat)).mfderivToContinuousLinearEquiv (by simp)).injective
      continuous_subtype_val.continuousAt (hc x)
  have hcomm : C.proj.comp Qhat.subtype = i.comp q := by
    apply MonoidHom.ext
    intro x
    exact (MonoidHom.apply_ofInjective_symm hi.injective (π x)).symm
  have hre (y : Q) : i.rangeRestrict (e y) = y :=
    (MonoidHom.ofInjective hi.injective).apply_symm_apply y
  have hfactorhat (x : Qhat) : k ((m₀.comp π) x) *
      j (lieGroupExp (I := 𝓘(ℝ, ET)) (c.symm (loghat x).toAdd)) = j (p (q x)) := by
    have hx := hfactor (e (π x))
    rw [hre] at hx
    exact hx
  have hloghat : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞
      (fun x : Qhat ↦ (loghat x).toAdd) := hlog₀.comp hπ.contMDiff
  let F : P.toSubmodule →ₗ[ℂ] W := {
    toFun := fun v ↦ v.val.val 1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) Qhat K mhat loghat δ roots ν
  have hBorel (Y : GroupLieAlgebra 𝓘(ℝ, EB) Qhat) (v : P.toSubmodule) :
      F (d (1 ⊗ₜ[ℝ] mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, Ehat) Qhat.subtype 1 Y) v) =
        (ν + ρ) (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun x : Qhat ↦ (loghat x).toAdd) 1 Y) •
          F v := by
    exact original_normalizedPrincipalSeries_borel_identity_value_of_discrete_cartan
      𝓘(ℝ, Ehat) Qhat K 𝓘(ℝ, EB) hb mhat loghat δ hmhat hloghat roots ν v Y
  exact cartan_evaluation_of_logarithm_factorization
    𝓘(ℝ, EB) 𝓘(ℝ, ET) 𝓘(ℝ, EG) 𝓘(ℝ, EU) 𝓘(ℝ, Ehat)
    (m₀.comp π) (hm₀.comp hπ.contMDiff.continuous) k q hq hqs
    p hp s hs i his j hj hii hji hsp hsj C.proj hC.2 (hC.bijective_mfderiv 1).injective
    Qhat.subtype hb hcomm c loghat hloghat hfactorhat a eA hcoords (ν + ρ) d F hBorel X f

end Langlands.RealCoveringGroups
