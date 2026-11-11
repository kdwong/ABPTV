import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization

/-!
# Common logarithms through the original first base Cartan

The actual common Borel Lie algebra is embedded into the original first
base Lie algebra by the actual first projection. Its original positive-
root image and the two original inclusion squares give the logarithm
comparison in the precise original base Cartan coordinates.

`Multiplicative V` denotes the additive original Cartan coordinate group.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance commonBorelBaseCartanRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance commonBorelBaseCartanFiniteDimensional
    {EE E : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
    [FiniteDimensional ℝ EE] [Group E] [TopologicalSpace E] [ChartedSpace EE E] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, EE) E) :=
  inferInstanceAs (FiniteDimensional ℝ EE)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original common Borel logarithms agree in the exact coordinate
map of the original base Cartan equivalence. The proof uses the actual
first base Lie algebra as ambient Lie algebra for the common Borel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem commonBorel_logarithms_eq_through_original_base_cartan
    {EE EG₁ EG₂ EB EB₁ EB₂ E G₁ G₂ V₁ V₂ A : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [CompleteSpace EG₁]
    [FiniteDimensional ℝ EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [CompleteSpace EG₂]
    [FiniteDimensional ℝ EG₂]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EB₁] [NormedSpace ℝ EB₁] [CompleteSpace EB₁]
    [FiniteDimensional ℝ EB₁]
    [NormedAddCommGroup EB₂] [NormedSpace ℝ EB₂] [CompleteSpace EB₂]
    [FiniteDimensional ℝ EB₂]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (P₁ : E →* G₁) (P₂ : E →* G₂)
    (hP₁ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ P₁)
    (hP₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ P₂)
    (hdP₁ : Function.Injective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) P₁))
    (e : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)
    (hrel : ∀ X, e (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) P₁ X) =
        LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) P₂ X)
    (B : Subgroup E) (B₁ : Subgroup G₁) (B₂ : Subgroup G₂)
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EB₁ B₁] [LieGroup 𝓘(ℝ, EB₁) ∞ B₁]
    [ChartedSpace EB₂ B₂] [LieGroup 𝓘(ℝ, EB₂) ∞ B₂]
    [Finite (B ⧸ Subgroup.connectedComponentOfOne B)]
    (hBi : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EE) ∞ B.subtype)
    (hB₁i : ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EG₁) ∞ B₁.subtype)
    (hB₂i : ContMDiff 𝓘(ℝ, EB₂) 𝓘(ℝ, EG₂) ∞ B₂.subtype)
    (q₁ : B →* B₁) (q₂ : B →* B₂)
    (hq₁ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EB₁) ∞ q₁)
    (hq₂ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EB₂) ∞ q₂)
    (hcomm₁ : B₁.subtype.comp q₁ = P₁.comp B.subtype)
    (hcomm₂ : B₂.subtype.comp q₂ = P₂.comp B.subtype)
    (R : G₁ →* Aˣ) (hR : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, A) ∞ R)
    (hRi : Function.Injective R)
    (a₁ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁)) [a₁.IsCartanSubalgebra]
    (a₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (hmap : a₁.map e.toLieHom = a₂) (H₁ : a₁)
    (himage : ((LieGroups.homLieHom P₁ hP₁).comp
      (LieGroups.homLieHom B.subtype hBi)).toLinearMap.range =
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
    ∀ b : B, (log₁ (q₁ b)).toAdd =
      (c₂.symm.trans ((e.ofSubalgebras a₁ a₂ hmap).symm.toLinearEquiv.trans c₁))
        (log₂ (q₂ b)).toAdd := by
  let I := 𝓘(ℝ, EE)
  let IB := 𝓘(ℝ, EB)
  let I₁ := 𝓘(ℝ, EG₁)
  let I₂ := 𝓘(ℝ, EG₂)
  let IB₁ := 𝓘(ℝ, EB₁)
  let IB₂ := 𝓘(ℝ, EB₂)
  let dp₁ := LieGroups.homLieHom P₁ hP₁
  let dp₂ := LieGroups.homLieHom P₂ hP₂
  let di := LieGroups.homLieHom B.subtype hBi
  let j := dp₁.comp di
  let di₁ := LieGroups.homLieDifferential (I := IB₁) (J := I₁) B₁.subtype
  let di₂ := LieGroups.homLieDifferential (I := IB₂) (J := I₂) B₂.subtype
  let dq₁ := LieGroups.homLieDifferential (I := IB) (J := IB₁) q₁
  let dq₂ := LieGroups.homLieDifferential (I := IB) (J := IB₂) q₂
  let f := e.ofSubalgebras a₁ a₂ hmap
  let F := (c₂.symm.trans (f.symm.toLinearEquiv.trans c₁)).toContinuousLinearEquiv
  let : FiniteDimensional ℝ (GroupLieAlgebra I₁ G₁) :=
    inferInstanceAs (FiniteDimensional ℝ EG₁)
  let : Finite B.subtype.ker := by
    rw [B.subtype.ker_eq_bot_iff.mpr Subtype.coe_injective]
    infer_instance
  let : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hdi : Function.Injective di := injective_mfderiv_of_finite_ker B.subtype hBi
  have hji : Function.Injective j := hdP₁.comp hdi
  have hRd : Function.Injective (LieGroups.homLieDifferential
      (I := I₁) (J := 𝓘(ℝ, A)) R) := injective_mfderiv_of_finite_ker R hR
  let RB := R.comp (P₁.comp B.subtype)
  have hRB : ContMDiff IB 𝓘(ℝ, A) ∞ RB := hR.comp (hP₁.comp hBi)
  have hRBd : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := 𝓘(ℝ, A)) RB) := by
    rw [LieGroups.homLieDifferential_comp (P₁.comp B.subtype) R (hP₁.comp hBi) hR,
      LieGroups.homLieDifferential_comp B.subtype P₁ hBi hP₁]
    exact hRd.comp (hdP₁.comp hdi)
  have hc₁ : di₁.comp dq₁ =
      (LieGroups.homLieDifferential (I := I) (J := I₁) P₁).comp
        (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype) := by
    rw [← LieGroups.homLieDifferential_comp q₁ B₁.subtype hq₁ hB₁i, hcomm₁,
      LieGroups.homLieDifferential_comp B.subtype P₁ hBi hP₁]
  have hc₂ : di₂.comp dq₂ =
      (LieGroups.homLieDifferential (I := I) (J := I₂) P₂).comp
        (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype) := by
    rw [← LieGroups.homLieDifferential_comp q₂ B₂.subtype hq₂ hB₂i, hcomm₂,
      LieGroups.homLieDifferential_comp B.subtype P₂ hBi hP₂]
  let l₁ := log₁.comp q₁
  let l₂ := log₂.comp q₂
  have hl₁ : ContMDiff IB 𝓘(ℝ, V₁) ∞ (fun b ↦ (l₁ b).toAdd) := hlog₁.comp hq₁
  have hl₂ : ContMDiff IB 𝓘(ℝ, V₂) ∞ (fun b ↦ (l₂ b).toAdd) := hlog₂.comp hq₂
  apply originalBorel_vectorCharacters_eq_of_cartan_differentials IB
    RB hRB hRBd j hji a₁ H₁ himage l₁ l₂ hl₁ hl₂ F
  intro Y hY
  let X : a₁ := ⟨j Y, hY⟩
  have hv₁ : di₁ (dq₁ Y) = (X : GroupLieAlgebra I₁ G₁) :=
    congrArg (fun D ↦ D Y) hc₁
  have hv₂ : di₂ (dq₂ Y) = (f X : GroupLieAlgebra I₂ G₂) := by
    have h := congrArg (fun D ↦ D Y) hc₂
    exact h.trans (hrel (di Y)).symm
  have hm₁ : di₁ (dq₁ Y) ∈ a₁ := by rw [hv₁]; exact X.property
  have hm₂ : di₂ (dq₂ Y) ∈ a₂ := by rw [hv₂]; exact (f X).property
  have hd₁ : mfderiv IB 𝓘(ℝ, V₁) (fun b ↦ (l₁ b).toAdd) 1 Y = c₁ X := by
    have h := congrArg (fun D ↦ D Y) (mfderiv_comp
      (I := IB) (I' := IB₁) (I'' := 𝓘(ℝ, V₁)) 1
        (hlog₁.mdifferentiableAt (by simp)) (hq₁.mdifferentiableAt (by simp)))
    change mfderiv IB 𝓘(ℝ, V₁) (fun b ↦ (l₁ b).toAdd) 1 Y =
      mfderiv IB₁ 𝓘(ℝ, V₁) (fun b ↦ (log₁ b).toAdd) (q₁ 1) (dq₁ Y) at h
    rw [q₁.map_one, hcartan₁ _ hm₁] at h
    have heq : (⟨di₁ (dq₁ Y), hm₁⟩ : a₁) = X :=
      Subtype.ext hv₁
    rw [heq] at h
    exact h
  have hd₂ : mfderiv IB 𝓘(ℝ, V₂) (fun b ↦ (l₂ b).toAdd) 1 Y = c₂ (f X) := by
    have h := congrArg (fun D ↦ D Y) (mfderiv_comp
      (I := IB) (I' := IB₂) (I'' := 𝓘(ℝ, V₂)) 1
        (hlog₂.mdifferentiableAt (by simp)) (hq₂.mdifferentiableAt (by simp)))
    change mfderiv IB 𝓘(ℝ, V₂) (fun b ↦ (l₂ b).toAdd) 1 Y =
      mfderiv IB₂ 𝓘(ℝ, V₂) (fun b ↦ (log₂ b).toAdd) (q₂ 1) (dq₂ Y) at h
    rw [q₂.map_one, hcartan₂ _ hm₂] at h
    have heq : (⟨di₂ (dq₂ Y), hm₂⟩ : a₂) = f X :=
      Subtype.ext hv₂
    rw [heq] at h
    exact h
  rw [hd₁, hd₂]
  change c₁ X = c₁ (f.symm (c₂.symm (c₂ (f X))))
  rw [c₂.symm_apply_apply, f.symm_apply_apply]

end Langlands.RealCoveringGroups
