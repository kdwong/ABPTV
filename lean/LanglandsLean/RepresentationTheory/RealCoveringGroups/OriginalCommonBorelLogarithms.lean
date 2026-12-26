import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteInducingComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization
import TauCeti.Geometry.Lie.AutomaticSmoothness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonBorelBaseCartanLogarithms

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

namespace Langlands.RealCoveringGroups

/-!
## Finitely many components of the original Borel inverse image

The original finite covering kernel makes the actual finite Cartan
inverse image finite. The existing original lifted retraction has a
connected kernel, the continuous image of its original kernel section.
-/

section

open Topology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The full original Borel inverse image has finitely many connected
components. Its lifted Cartan target is finite and its lifted kernel
connected, both derived from the original covering and retraction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_components_original_borel_preimage
    {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : E →* G) (hp : IsCoveringMap (p : E → G)) [Finite p.ker]
    (B M : Subgroup G) [Finite M] (hMB : M ≤ B)
    (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker] :
    Finite ((B.comap p) ⧸ Subgroup.connectedComponentOfOne (B.comap p)) := by
  let M₀ := M.subgroupOf B
  let eM : M₀ ≃* M := Subgroup.subgroupOfEquivOfLe hMB
  let : Finite M₀ := Finite.of_injective eM eM.injective
  let m₀ : B →* M₀ := eM.symm.toMonoidHom.comp m
  have hker : m₀.ker = m.ker :=
    MonoidHom.ker_comp_of_injective m eM.symm.toMonoidHom eM.symm.injective
  let : SimplyConnectedSpace m₀.ker := by rw [hker]; infer_instance
  let : LocallyPathConnectedSpace m₀.ker := by rw [hker]; infer_instance
  have heM : Continuous eM.symm :=
    ((show Continuous (fun x : M ↦ (x : G)) from continuous_subtype_val).subtype_mk
      (fun x ↦ hMB x.property)).subtype_mk _
  have hm₀ : Continuous m₀ := heM.comp hm
  have hret₀ (x : M₀) : m₀ (x : B) = x := by
    apply eM.injective
    change eM (eM.symm (m (x : B))) = eM x
    rw [eM.apply_symm_apply]
    exact hret (eM x)
  let q := p.subgroupComap B
  have hq : IsCoveringMap (q : B.comap p → B) := hp.restrictPreimage (B : Set G)
  let k : q.ker → p.ker := fun x ↦ ⟨((x : B.comap p) : E), by
    exact congrArg (fun z : B ↦ (z : G)) x.property⟩
  have hki : Function.Injective k := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : p.ker ↦ (z : E)) h
  let : Finite q.ker := Finite.of_injective k hki
  let : Finite (M₀.comap q) := finite_comap_of_finite_ker q M₀
  obtain ⟨s, r, hs, hps, hr, hcomm, hfix, hrker, hnormal⟩ :=
    exists_covering_finiteCartan_projection q hq M₀ m₀ hm₀ hret₀
  let f : m₀.ker → r.ker := fun x ↦ ⟨s x, by
    rw [hrker]
    exact ⟨x, rfl⟩⟩
  have hf : Continuous f := hs.subtype_mk _
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ : (y : B.comap p) ∈ s.range := hrker ▸ y.property
    exact ⟨x, Subtype.ext hx⟩
  let : ConnectedSpace r.ker := hfs.connectedSpace hf
  exact finite_components_of_finite_character_connected_kernel r

end

/-!
## The actual common Borel projections and original differential image

The first original covering supplies the atlas on its literal Borel
inverse image. Equality with the second original inverse image gives
the second restricted projection on this same subgroup. Both original
inclusion squares and the original first Borel Lie image are retained.
-/

section

open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The actual original common Borel has both smooth restricted
projections, their commuting inclusion squares, and precisely the
original first Borel Lie image under the first ambient projection.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem commonBorel_original_projections_and_differential_image
    {EE EG₁ EG₂ EB₁ EB₂ E G₁ G₂ : Type*}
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
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (P₁ : E →* G₁) (P₂ : E →* G₂)
    (hP₁ : IsCoveringMap (P₁ : E → G₁))
    (hdP₁ : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ P₁)
    (hP₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ P₂)
    (B₁ : Subgroup G₁) (B₂ : Subgroup G₂)
    [ChartedSpace EB₁ B₁] [LieGroup 𝓘(ℝ, EB₁) ∞ B₁]
    [ChartedSpace EB₂ B₂] [LieGroup 𝓘(ℝ, EB₂) ∞ B₂]
    (hi₁ : ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EG₁) ∞ B₁.subtype)
    (hi₂ : ContMDiff 𝓘(ℝ, EB₂) 𝓘(ℝ, EG₂) ∞ B₂.subtype)
    (hB : B₁.comap P₁ = B₂.comap P₂) :
    let Bh := B₁.comap P₁
    let q₁ := P₁.subgroupComap B₁
    let hq₁ : IsCoveringMap (q₁ : Bh → B₁) :=
      hP₁.restrictPreimage (B₁ : Set G₁)
    let charts := localHomeomorphPullbackChartedSpace (V := EB₁) hq₁.isLocalHomeomorph
    let := charts
    let lie := localHomeomorphPullback_lieGroup (V := EB₁) q₁ hq₁.isLocalHomeomorph
    let := lie
    let q₂ := (P₂.subgroupComap B₂).comp (MulEquiv.subgroupCongr hB).toMonoidHom
    ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EE) ∞ Bh.subtype ∧
      ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EB₁) ∞ q₁ ∧
      ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EB₂) ∞ q₂ ∧
      B₁.subtype.comp q₁ = P₁.comp Bh.subtype ∧
      B₂.subtype.comp q₂ = P₂.comp Bh.subtype ∧
      ((LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) P₁).comp
        (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EE))
          Bh.subtype)).toLinearMap.range =
        (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁))
          B₁.subtype).toLinearMap.range := by
  dsimp only
  let Bh := B₁.comap P₁
  let q₁ := P₁.subgroupComap B₁
  have hq₁ : IsCoveringMap (q₁ : Bh → B₁) := hP₁.restrictPreimage (B₁ : Set G₁)
  let charts := localHomeomorphPullbackChartedSpace (V := EB₁) hq₁.isLocalHomeomorph
  let := charts
  let lie := localHomeomorphPullback_lieGroup (V := EB₁) q₁ hq₁.isLocalHomeomorph
  let := lie
  let q₂ := (P₂.subgroupComap B₂).comp (MulEquiv.subgroupCongr hB).toMonoidHom
  obtain ⟨hi, _⟩ := coveringPreimage_subtype_smooth_and_differential_range
    P₁ hP₁ hdP₁ B₁ hi₁
  have hqd : IsLocalDiffeomorph 𝓘(ℝ, EB₁) 𝓘(ℝ, EB₁) ∞ q₁ :=
    localHomeomorphPullback_isLocalDiffeomorph (V := EB₁) hq₁.isLocalHomeomorph
  have hq₂c : Continuous q₂ :=
    (hP₂.continuous.comp continuous_subtype_val).subtype_mk _
  have hq₂s : ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EB₂) ∞ q₂ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom q₂ hq₂c
  have hc₁ : B₁.subtype.comp q₁ = P₁.comp Bh.subtype := rfl
  have hc₂ : B₂.subtype.comp q₂ = P₂.comp Bh.subtype := by
    ext x
    rfl
  let dq₁ := LieGroups.homLieDifferential
    (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EB₁)) q₁
  let di₁ := LieGroups.homLieDifferential
    (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁)) B₁.subtype
  have hdq₁ : Function.Surjective dq₁ :=
    ((hqd (1 : Bh)).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hchain : (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) P₁).comp
        (LieGroups.homLieDifferential
          (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EE)) Bh.subtype) = di₁.comp dq₁ := by
    rw [← LieGroups.homLieDifferential_comp Bh.subtype P₁ hi hdP₁.contMDiff,
      ← hc₁, LieGroups.homLieDifferential_comp q₁ B₁.subtype hqd.contMDiff hi₁]
  refine ⟨hi, hqd.contMDiff, hq₂s, hc₁, hc₂, ?_⟩
  rw [hchain]
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨dq₁ Y, rfl⟩
  · rintro ⟨Y, rfl⟩
    obtain ⟨Z, hZ⟩ := hdq₁ Y
    exact ⟨Z, congrArg di₁ hZ⟩

end

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold

attribute [local instance] finiteDimensionalGroupLieAlgebra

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
