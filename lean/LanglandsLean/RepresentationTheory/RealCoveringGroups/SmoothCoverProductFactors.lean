import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyConnectedSubgroupLift
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smooth product factors on a covering group

The factors are constructed in the original inverse-image subgroups. A
continuous lift of the first factor determines the second by division in
the covering group. For a first factor in the product of two simply
connected subgroups, the canonical sections give the continuous lift.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

private theorem contMDiff_of_comp_localDiffeomorph
    {EX HX EY HY EZ HZ X Y Z : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
    {IZ : ModelWithCorners ℝ EZ HZ}
    [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace Y] [ChartedSpace HY Y]
    [TopologicalSpace Z] [ChartedSpace HZ Z]
    {q : Y → Z} (hq : IsLocalDiffeomorph IY IZ ∞ q)
    {f : X → Y} (hf : Continuous f) (h : ContMDiff IX IZ ∞ (q ∘ f)) :
    ContMDiff IX IY ∞ f := by
  intro x
  have hs := (hq (f x)).localInverse_contMDiffAt.comp x h.contMDiffAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [(hq (f x)).localInverse_eventuallyEq_left.comp_tendsto
    (hf.tendsto x)] with y hy
  exact hy.symm

/-- If the first product factor has a continuous lift, a smooth product
factorization lifts to the original inverse-image subgroups.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem exists_smooth_cover_product_factors
    {G E EG HG EE HE EB HB EK HK EB' HB' EK' HK' : Type*}
    [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalGroup E]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
    {IG : ModelWithCorners ℝ EG HG} {IE : ModelWithCorners ℝ EE HE}
    [ChartedSpace HG G] [ChartedSpace HE E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
    [NormedAddCommGroup EK'] [NormedSpace ℝ EK'] [TopologicalSpace HK']
    {IB : ModelWithCorners ℝ EB HB} {IK : ModelWithCorners ℝ EK HK}
    {IB' : ModelWithCorners ℝ EB' HB'} {IK' : ModelWithCorners ℝ EK' HK'}
    [ChartedSpace HB B] [ChartedSpace HK K]
    [ChartedSpace HB' (C.preimage B)] [ChartedSpace HK' (C.preimage K)]
    (hp : ContMDiff IE IG ∞ C.proj)
    (hpB : IsLocalDiffeomorph IB' IB ∞ (fun x : C.preimage B ↦ C.proj.subgroupComap B x))
    (hpK : IsLocalDiffeomorph IK' IK ∞ (fun x : C.preimage K ↦ C.proj.subgroupComap K x))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (ℓ : E → E) (hℓ : Continuous ℓ) (hℓp : ∀ x, C.proj (ℓ x) = (b (C.proj x) : G)) :
    ∃ b' : E → C.preimage B, ∃ k' : E → C.preimage K,
      ContMDiff IE IB' ∞ b' ∧ ContMDiff IE IK' ∞ k' ∧
        ∀ x, (b' x : E) * (k' x : E) = x := by
  have hkp (x : E) : C.proj ((ℓ x)⁻¹ * x) = (k (C.proj x) : G) := by
    calc
      _ = (b (C.proj x) : G)⁻¹ * C.proj x := by rw [map_mul, map_inv, hℓp]
      _ = (b (C.proj x) : G)⁻¹ * ((b (C.proj x) : G) * (k (C.proj x) : G)) :=
        congrArg ((b (C.proj x) : G)⁻¹ * ·) (hBK (C.proj x)).symm
      _ = _ := inv_mul_cancel_left _ _
  let b' (x : E) : C.preimage B :=
    ⟨ℓ x, by change C.proj (ℓ x) ∈ B; rw [hℓp]; exact (b (C.proj x)).property⟩
  let k' (x : E) : C.preimage K :=
    ⟨(ℓ x)⁻¹ * x, by change C.proj ((ℓ x)⁻¹ * x) ∈ K; rw [hkp]; exact (k (C.proj x)).property⟩
  have hb' : Continuous b' := hℓ.subtype_mk _
  have hk' : Continuous k' := (hℓ.inv.mul continuous_id).subtype_mk _
  have hbcomp : (fun x : C.preimage B ↦ C.proj.subgroupComap B x) ∘ b' = b ∘ C.proj :=
    funext fun x ↦ Subtype.ext (hℓp x)
  have hkcomp : (fun x : C.preimage K ↦ C.proj.subgroupComap K x) ∘ k' = k ∘ C.proj :=
    funext fun x ↦ Subtype.ext (hkp x)
  refine ⟨b', k', contMDiff_of_comp_localDiffeomorph hpB hb' ?_,
    contMDiff_of_comp_localDiffeomorph hpK hk' ?_, fun x ↦ ?_⟩
  · rw [hbcomp]
    exact hb.comp hp
  · rw [hkcomp]
    exact hk.comp hp
  · exact mul_inv_cancel_left (ℓ x) x

private theorem exists_continuous_cover_lift_of_simplyConnected_factors_aux
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) (A N : Subgroup G)
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
    (a : G → A) (n : G → N) (ha : Continuous a) (hn : Continuous n) :
    ∃ ℓ : E → E, Continuous ℓ ∧
      (∀ x, C.proj (ℓ x) = (a (C.proj x) : G) * (n (C.proj x) : G)) ∧
      (∀ x, a (C.proj x) = 1 → n (C.proj x) = 1 → ℓ x = 1) := by
  obtain ⟨sA, ⟨hAs, hAp, _⟩, _⟩ := existsUnique_preimage_section_of_simplyConnected C hp A
  obtain ⟨sN, ⟨hNs, hNp, _⟩, _⟩ := existsUnique_preimage_section_of_simplyConnected C hp N
  let ℓ (x : E) : E := (sA (a (C.proj x)) : E) * (sN (n (C.proj x)) : E)
  refine ⟨ℓ, (continuous_subtype_val.comp (hAs.comp (ha.comp hp.continuous))).mul
    (continuous_subtype_val.comp (hNs.comp (hn.comp hp.continuous))), ?_, ?_⟩
  · intro x
    dsimp [ℓ]
    rw [map_mul]
    exact congrArg₂ (· * ·)
      (congrArg (fun z : A ↦ (z : G)) (DFunLike.congr_fun hAp (a (C.proj x))))
      (congrArg (fun z : N ↦ (z : G)) (DFunLike.congr_fun hNp (n (C.proj x))))
  · intro x hxA hxN
    simp [ℓ, hxA, hxN]

/-- The product of the canonical sections over two simply connected factors
gives a continuous lift of their product along the covering projection.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem exists_continuous_cover_lift_of_simplyConnected_factors
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) (A N : Subgroup G)
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
    (a : G → A) (n : G → N) (ha : Continuous a) (hn : Continuous n) :
    ∃ ℓ : E → E, Continuous ℓ ∧
      ∀ x, C.proj (ℓ x) = (a (C.proj x) : G) * (n (C.proj x) : G) := by
  obtain ⟨ℓ, hℓ, hℓp, _⟩ :=
    exists_continuous_cover_lift_of_simplyConnected_factors_aux C hp A N a n ha hn
  exact ⟨ℓ, hℓ, hℓp⟩

/-- Continuous product factors normalized on the compact subgroup give a
continuous retraction onto its full inverse image in the cover.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem preconnectedSpace_preimage_of_simplyConnected_factors
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [PreconnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) (A N K : Subgroup G)
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
    (a : G → A) (n : G → N) (k : G → K) (ha : Continuous a) (hn : Continuous n)
    (hprod : ∀ g, (a g : G) * (n g : G) * (k g : G) = g)
    (hA : ∀ g ∈ K, a g = 1) (hN : ∀ g ∈ K, n g = 1) :
    PreconnectedSpace (C.preimage K) := by
  obtain ⟨ℓ, hℓ, hℓp, hℓ₁⟩ :=
    exists_continuous_cover_lift_of_simplyConnected_factors_aux C hp A N a n ha hn
  have hproj (x : E) : C.proj ((ℓ x)⁻¹ * x) = (k (C.proj x) : G) := by
    rw [map_mul, map_inv, hℓp]
    exact (congrArg (((a (C.proj x) : G) * (n (C.proj x) : G))⁻¹ * ·)
      (hprod (C.proj x)).symm).trans (inv_mul_cancel_left _ _)
  let r (x : E) : C.preimage K :=
    ⟨(ℓ x)⁻¹ * x, by change C.proj ((ℓ x)⁻¹ * x) ∈ K; rw [hproj]; exact (k (C.proj x)).property⟩
  have hr : Continuous r := (hℓ.inv.mul continuous_id).subtype_mk _
  have hs : Function.Surjective r := by
    intro x
    refine ⟨(x : E), Subtype.ext ?_⟩
    change (ℓ x)⁻¹ * (x : E) = x
    rw [hℓ₁ x (hA (C.proj x) x.property) (hN (C.proj x) x.property), inv_one, one_mul]
  exact hs.denseRange.preconnectedSpace hr

end Langlands.RealCoveringGroups
