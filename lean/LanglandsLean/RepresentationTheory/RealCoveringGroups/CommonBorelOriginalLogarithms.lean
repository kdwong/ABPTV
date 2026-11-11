import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanLogarithmSection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization

/-!
# The original logarithms on the same actual common Borel

The actual original commuting inclusion squares and original full-Cartan
logarithm differentials give the precise coordinate comparison upstairs.
The original positive-root Borel differential image and finite component
quotient then give the literal global logarithm identity.

`Multiplicative V` denotes the original additive real vector coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance commonBorelOriginalLogRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance commonBorelOriginalLogFiniteDimensional
    {EE E : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
    [FiniteDimensional ℝ EE] [Group E] [TopologicalSpace E] [ChartedSpace EE E] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, EE) E) :=
  inferInstanceAs (FiniteDimensional ℝ EE)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The actual original logarithms pulled back to the same original
common Borel agree in the precise composite full-Cartan coordinates.
The required faithful infinitesimal Borel realization and full pulled-
back Cartan differential identity are derived in the proof.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem commonBorel_original_logarithms_eq_in_cartan_coordinates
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
    (p₁ : E →* G₁) (p₂ : E →* G₂)
    (hp₁ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ p₁)
    (hp₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ p₂)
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
    (hcomm₁ : B₁.subtype.comp q₁ = p₁.comp B.subtype)
    (hcomm₂ : B₂.subtype.comp q₂ = p₂.comp B.subtype)
    (R : E →* Aˣ) (hR : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, A) ∞ R)
    (hRd : Function.Injective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, A)) R))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EE) E)) [a.IsCartanSubalgebra]
    (H : a)
    (himage : (LieGroups.homLieHom B.subtype hBi).toLinearMap.range = a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (a₁ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))
    (a₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (c₁ : a₁ ≃ₗ[ℝ] V₁) (c₂ : a₂ ≃ₗ[ℝ] V₂)
    (A₁ : a ≃ₗ[ℝ] V₁) (A₂ : a ≃ₗ[ℝ] V₂)
    (hA₁ : ∀ X : a, LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ (X : GroupLieAlgebra 𝓘(ℝ, EE) E) =
        (c₁.symm (A₁ X) : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))
    (hA₂ : ∀ X : a, LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ (X : GroupLieAlgebra 𝓘(ℝ, EE) E) =
        (c₂.symm (A₂ X) : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (log₁ : B₁ →* Multiplicative V₁) (log₂ : B₂ →* Multiplicative V₂)
    (hlog₁ : ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, V₁) ∞ (fun b ↦ (log₁ b).toAdd))
    (hlog₂ : ContMDiff 𝓘(ℝ, EB₂) 𝓘(ℝ, V₂) ∞ (fun b ↦ (log₂ b).toAdd))
    (hcartan₁ : ∀ Y : GroupLieAlgebra 𝓘(ℝ, EB₁) B₁,
      ∀ hY : LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁)) B₁.subtype Y ∈ a₁,
      mfderiv 𝓘(ℝ, EB₁) 𝓘(ℝ, V₁) (fun b ↦ (log₁ b).toAdd) 1 Y =
        c₁ ⟨LieGroups.homLieDifferential
          (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁)) B₁.subtype Y, hY⟩)
    (hcartan₂ : ∀ Y : GroupLieAlgebra 𝓘(ℝ, EB₂) B₂,
      ∀ hY : LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EB₂)) (J := 𝓘(ℝ, EG₂)) B₂.subtype Y ∈ a₂,
      mfderiv 𝓘(ℝ, EB₂) 𝓘(ℝ, V₂) (fun b ↦ (log₂ b).toAdd) 1 Y =
        c₂ ⟨LieGroups.homLieDifferential
          (I := 𝓘(ℝ, EB₂)) (J := 𝓘(ℝ, EG₂)) B₂.subtype Y, hY⟩) :
    ∀ b : B, (log₁ (q₁ b)).toAdd = (A₂.symm.trans A₁) (log₂ (q₂ b)).toAdd := by
  let I := 𝓘(ℝ, EE)
  let IB := 𝓘(ℝ, EB)
  let I₁ := 𝓘(ℝ, EG₁)
  let I₂ := 𝓘(ℝ, EG₂)
  let IB₁ := 𝓘(ℝ, EB₁)
  let IB₂ := 𝓘(ℝ, EB₂)
  let : FiniteDimensional ℝ (GroupLieAlgebra I E) :=
    inferInstanceAs (FiniteDimensional ℝ EE)
  let j := LieGroups.homLieHom B.subtype hBi
  let dp₁ := LieGroups.homLieDifferential (I := I) (J := I₁) p₁
  let dp₂ := LieGroups.homLieDifferential (I := I) (J := I₂) p₂
  let di₁ := LieGroups.homLieDifferential (I := IB₁) (J := I₁) B₁.subtype
  let di₂ := LieGroups.homLieDifferential (I := IB₂) (J := I₂) B₂.subtype
  let dq₁ := LieGroups.homLieDifferential (I := IB) (J := IB₁) q₁
  let dq₂ := LieGroups.homLieDifferential (I := IB) (J := IB₂) q₂
  have hc₁ : di₁.comp dq₁ = dp₁.comp (LieGroups.homLieDifferential
      (I := IB) (J := I) B.subtype) := by
    rw [← LieGroups.homLieDifferential_comp q₁ B₁.subtype hq₁ hB₁i,
      hcomm₁, LieGroups.homLieDifferential_comp B.subtype p₁ hBi hp₁]
  have hc₂ : di₂.comp dq₂ = dp₂.comp (LieGroups.homLieDifferential
      (I := IB) (J := I) B.subtype) := by
    rw [← LieGroups.homLieDifferential_comp q₂ B₂.subtype hq₂ hB₂i,
      hcomm₂, LieGroups.homLieDifferential_comp B.subtype p₂ hBi hp₂]
  let : Finite B.subtype.ker := by
    rw [B.subtype.ker_eq_bot_iff.mpr Subtype.coe_injective]
    infer_instance
  have hji : Function.Injective j := injective_mfderiv_of_finite_ker B.subtype hBi
  let RB := R.comp B.subtype
  have hRB : ContMDiff IB 𝓘(ℝ, A) ∞ RB := hR.comp hBi
  have hRBd : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := 𝓘(ℝ, A)) RB) := by
    rw [LieGroups.homLieDifferential_comp B.subtype R hBi hR]
    exact hRd.comp hji
  let f := log₁.comp q₁
  let g := log₂.comp q₂
  have hf : ContMDiff IB 𝓘(ℝ, V₁) ∞ (fun b ↦ (f b).toAdd) := hlog₁.comp hq₁
  have hg : ContMDiff IB 𝓘(ℝ, V₂) ∞ (fun b ↦ (g b).toAdd) := hlog₂.comp hq₂
  let e := (A₂.symm.trans A₁).toContinuousLinearEquiv
  apply originalBorel_vectorCharacters_eq_of_cartan_differentials IB
    RB hRB hRBd j hji a H himage f g hf hg e
  intro Y hY
  let X : a := ⟨j Y, hY⟩
  have hv₁ : di₁ (dq₁ Y) =
      (c₁.symm (A₁ X) : GroupLieAlgebra I₁ G₁) := by
    have h := congrArg (fun D ↦ D Y) hc₁
    exact h.trans (hA₁ X)
  have hv₂ : di₂ (dq₂ Y) =
      (c₂.symm (A₂ X) : GroupLieAlgebra I₂ G₂) := by
    have h := congrArg (fun D ↦ D Y) hc₂
    exact h.trans (hA₂ X)
  have hm₁ : di₁ (dq₁ Y) ∈ a₁ := hv₁ ▸ (c₁.symm (A₁ X)).property
  have hm₂ : di₂ (dq₂ Y) ∈ a₂ := hv₂ ▸ (c₂.symm (A₂ X)).property
  have hd₁ : mfderiv IB 𝓘(ℝ, V₁) (fun b ↦ (f b).toAdd) 1 Y = A₁ X := by
    have hc := mfderiv_comp (I := IB) (I' := IB₁) (I'' := 𝓘(ℝ, V₁)) 1
      (hlog₁.mdifferentiableAt (by simp)) (hq₁.mdifferentiableAt (by simp))
    have h := congrArg (fun D ↦ D Y) hc
    change mfderiv IB 𝓘(ℝ, V₁) (fun b ↦ (f b).toAdd) 1 Y =
      mfderiv IB₁ 𝓘(ℝ, V₁) (fun b ↦ (log₁ b).toAdd) (q₁ 1) (dq₁ Y) at h
    rw [q₁.map_one, hcartan₁ _ hm₁] at h
    have heq : (⟨di₁ (dq₁ Y), hm₁⟩ : a₁) = c₁.symm (A₁ X) :=
      Subtype.ext hv₁
    rw [heq, c₁.apply_symm_apply] at h
    exact h
  have hd₂ : mfderiv IB 𝓘(ℝ, V₂) (fun b ↦ (g b).toAdd) 1 Y = A₂ X := by
    have hc := mfderiv_comp (I := IB) (I' := IB₂) (I'' := 𝓘(ℝ, V₂)) 1
      (hlog₂.mdifferentiableAt (by simp)) (hq₂.mdifferentiableAt (by simp))
    have h := congrArg (fun D ↦ D Y) hc
    change mfderiv IB 𝓘(ℝ, V₂) (fun b ↦ (g b).toAdd) 1 Y =
      mfderiv IB₂ 𝓘(ℝ, V₂) (fun b ↦ (log₂ b).toAdd) (q₂ 1) (dq₂ Y) at h
    rw [q₂.map_one, hcartan₂ _ hm₂] at h
    have heq : (⟨di₂ (dq₂ Y), hm₂⟩ : a₂) = c₂.symm (A₂ X) :=
      Subtype.ext hv₂
    rw [heq, c₂.apply_symm_apply] at h
    exact h
  rw [hd₁, hd₂]
  change A₁ X = A₁ (A₂.symm (A₂ X))
  rw [A₂.symm_apply_apply]

end Langlands.RealCoveringGroups
