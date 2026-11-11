import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonBorelOriginalProjections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonBorelBaseCartanLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteOriginalBorelPreimageComponents

/-!
# Original common Borel logarithms from the finite covering

The original finite covering and finite Cartan retraction imply that the
actual common Borel has finitely many components. Its actual pullback
atlas gives the original smooth inclusion squares and original first
Borel differential image required by the base-Cartan logarithm theorem.

`Multiplicative V` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalCommonBorelLogarithmRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance originalCommonBorelLogarithmFiniteDimensional
    {EE E : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
    [FiniteDimensional ℝ EE] [Group E] [TopologicalSpace E] [ChartedSpace EE E] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, EE) E) :=
  inferInstanceAs (FiniteDimensional ℝ EE)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The global original logarithm identity follows from the actual
finite common cover and original Borel and Cartan differential formulas.
The common Borel atlas and its finite component quotient are derived.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_commonBorel_logarithms_eq_of_finite_cover
    {EE EG₁ EG₂ EB₁ EB₂ E G₁ G₂ V₁ V₂ A : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [CompleteSpace EG₁]
    [FiniteDimensional ℝ EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [CompleteSpace EG₂]
    [FiniteDimensional ℝ EG₂]
    [NormedAddCommGroup EB₁] [NormedSpace ℝ EB₁] [CompleteSpace EB₁]
    [FiniteDimensional ℝ EB₁]
    [NormedAddCommGroup EB₂] [NormedSpace ℝ EB₂] [CompleteSpace EB₂]
    [FiniteDimensional ℝ EB₂]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (P₁ : E →* G₁) (P₂ : E →* G₂)
    (hP₁ : IsCoveringMap (P₁ : E → G₁))
    (hdP₁ : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ P₁)
    (hP₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ P₂)
    [Finite P₁.ker]
    (B₁ : Subgroup G₁) (B₂ : Subgroup G₂)
    [ChartedSpace EB₁ B₁] [LieGroup 𝓘(ℝ, EB₁) ∞ B₁]
    [ChartedSpace EB₂ B₂] [LieGroup 𝓘(ℝ, EB₂) ∞ B₂]
    (hi₁ : ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EG₁) ∞ B₁.subtype)
    (hi₂ : ContMDiff 𝓘(ℝ, EB₂) 𝓘(ℝ, EG₂) ∞ B₂.subtype)
    (hB : B₁.comap P₁ = B₂.comap P₂)
    (M₁ : Subgroup G₁) [Finite M₁] (hMB₁ : M₁ ≤ B₁)
    (m₁ : B₁ →* M₁) (hm₁ : Continuous m₁)
    (hret₁ : ∀ x : M₁, m₁ (Subgroup.inclusion hMB₁ x) = x)
    [SimplyConnectedSpace m₁.ker] [LocallyPathConnectedSpace m₁.ker]
    (R : G₁ →* Aˣ) (hR : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, A) ∞ R)
    (hRi : Function.Injective R)
    (e : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)
    (hrel : ∀ X, e (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) P₁ X) =
        LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) P₂ X)
    (a₁ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁)) [a₁.IsCartanSubalgebra]
    (a₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (hmap : a₁.map e.toLieHom = a₂) (H₁ : a₁)
    (hBimage : (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁)) B₁.subtype).toLinearMap.range =
        a₁.toSubmodule ⊔ (⨆ α : {α : a₁.root // 0 < α.1 H₁},
          (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule))
    (c₁ : a₁ ≃ₗ[ℝ] V₁) (c₂ : a₂ ≃ₗ[ℝ] V₂)
    (log₁ : B₁ →* Multiplicative V₁) (log₂ : B₂ →* Multiplicative V₂)
    (hlog₁ : ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, V₁) ∞ (fun b ↦ (log₁ b).toAdd))
    (hlog₂ : ContMDiff 𝓘(ℝ, EB₂) 𝓘(ℝ, V₂) ∞ (fun b ↦ (log₂ b).toAdd))
    (hcartan₁ : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB₁) B₁)
      (hY : LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁)) B₁.subtype Y ∈ a₁),
      mfderiv 𝓘(ℝ, EB₁) 𝓘(ℝ, V₁) (fun b ↦ (log₁ b).toAdd) 1 Y =
        c₁ ⟨LieGroups.homLieDifferential
          (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁)) B₁.subtype Y, hY⟩)
    (hcartan₂ : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB₂) B₂)
      (hY : LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EB₂)) (J := 𝓘(ℝ, EG₂)) B₂.subtype Y ∈ a₂),
      mfderiv 𝓘(ℝ, EB₂) 𝓘(ℝ, V₂) (fun b ↦ (log₂ b).toAdd) 1 Y =
        c₂ ⟨LieGroups.homLieDifferential
          (I := 𝓘(ℝ, EB₂)) (J := 𝓘(ℝ, EG₂)) B₂.subtype Y, hY⟩) :
    ∀ b : B₁.comap P₁, (log₁ (P₁.subgroupComap B₁ b)).toAdd =
      (c₂.symm.trans ((e.ofSubalgebras a₁ a₂ hmap).symm.toLinearEquiv.trans c₁))
        (log₂ (P₂.subgroupComap B₂ ((MulEquiv.subgroupCongr hB) b))).toAdd := by
  let Bh := B₁.comap P₁
  let q₁ := P₁.subgroupComap B₁
  have hq₁ : IsCoveringMap (q₁ : Bh → B₁) := hP₁.restrictPreimage (B₁ : Set G₁)
  let charts := localHomeomorphPullbackChartedSpace (V := EB₁) hq₁.isLocalHomeomorph
  let := charts
  let lie := localHomeomorphPullback_lieGroup (V := EB₁) q₁ hq₁.isLocalHomeomorph
  let := lie
  let q₂ := (P₂.subgroupComap B₂).comp (MulEquiv.subgroupCongr hB).toMonoidHom
  let : Finite (Bh ⧸ Subgroup.connectedComponentOfOne Bh) :=
    finite_components_original_borel_preimage P₁ hP₁ B₁ M₁ hMB₁ m₁ hm₁ hret₁
  obtain ⟨hi, hq₁s, hq₂s, hc₁, hc₂, himage⟩ :=
    commonBorel_original_projections_and_differential_image
      P₁ P₂ hP₁ hdP₁ hP₂ B₁ B₂ hi₁ hi₂ hB
  have hdp₁ : Function.Injective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) P₁) :=
    ((hdP₁ (1 : E)).mfderivToContinuousLinearEquiv (by simp)).injective
  have hjimage : ((LieGroups.homLieHom P₁ hdP₁.contMDiff).comp
      (LieGroups.homLieHom Bh.subtype hi)).toLinearMap.range =
        a₁.toSubmodule ⊔ (⨆ α : {α : a₁.root // 0 < α.1 H₁},
          (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) :=
    himage.trans hBimage
  exact commonBorel_logarithms_eq_through_original_base_cartan
    P₁ P₂ hdP₁.contMDiff hP₂ hdp₁ e hrel Bh B₁ B₂ hi hi₁ hi₂
      q₁ q₂ hq₁s hq₂s hc₁ hc₂ R hR hRi a₁ a₂ hmap H₁ hjimage
      c₁ c₂ log₁ log₂ hlog₁ hlog₂ hcartan₁ hcartan₂

end Langlands.RealCoveringGroups
