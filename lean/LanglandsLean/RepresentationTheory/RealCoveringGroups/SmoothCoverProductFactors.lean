import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyConnectedSubgroupLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph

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

/-- A continuous lift of a smooth map through a local diffeomorphism is
smooth, with the specified smooth structures.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem contMDiff_of_comp_localDiffeomorph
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

section Pullback

open RealCoveringGroup

variable {H G V W EH HH EG HG EV HV EW HW : Type*}
  [Group H] [Group G] [Group V] [Group W]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [TopologicalSpace HH]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [TopologicalSpace HV]
  [NormedAddCommGroup EW] [NormedSpace ℝ EW] [TopologicalSpace HW]
  {IH : ModelWithCorners ℝ EH HH} {IG : ModelWithCorners ℝ EG HG}
  {IV : ModelWithCorners ℝ EV HV} {IW : ModelWithCorners ℝ EW HW}
  [TopologicalSpace H] [ChartedSpace HH H] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace V] [ChartedSpace HV V] [TopologicalSpace W] [ChartedSpace HW W]
  (C : AlgebraicDoubleCover G V) (f : H →* G)
  (hC : IsLocalDiffeomorph IV IG ∞ (C.proj : V → G)) (hf : ContMDiff IH IG ∞ f)

end Pullback

/-- If the first product factor has a continuous lift and the subgroup
projections are local diffeomorphisms, the smooth product factorization
lifts to the two subgroup inverse images.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem exists_smooth_product_factors_of_lift
    {G E EG HG EE HE EB HB EK HK EB' HB' EK' HK' : Type*}
    [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalGroup E]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
    {IG : ModelWithCorners ℝ EG HG} {IE : ModelWithCorners ℝ EE HE}
    [ChartedSpace HG G] [ChartedSpace HE E]
    (p : E →* G) (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
    [NormedAddCommGroup EK'] [NormedSpace ℝ EK'] [TopologicalSpace HK']
    {IB : ModelWithCorners ℝ EB HB} {IK : ModelWithCorners ℝ EK HK}
    {IB' : ModelWithCorners ℝ EB' HB'} {IK' : ModelWithCorners ℝ EK' HK'}
    [ChartedSpace HB B] [ChartedSpace HK K]
    [ChartedSpace HB' (B.comap p)] [ChartedSpace HK' (K.comap p)]
    (hp : ContMDiff IE IG ∞ p)
    (hpB : IsLocalDiffeomorph IB' IB ∞ (fun x : B.comap p ↦ p.subgroupComap B x))
    (hpK : IsLocalDiffeomorph IK' IK ∞ (fun x : K.comap p ↦ p.subgroupComap K x))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (ℓ : E → E) (hℓ : Continuous ℓ) (hℓp : ∀ x, p (ℓ x) = (b (p x) : G)) :
    ∃ b' : E → B.comap p, ∃ k' : E → K.comap p,
      ContMDiff IE IB' ∞ b' ∧ ContMDiff IE IK' ∞ k' ∧
        ∀ x, (b' x : E) * (k' x : E) = x := by
  have hkp (x : E) : p ((ℓ x)⁻¹ * x) = (k (p x) : G) := by
    calc
      _ = (b (p x) : G)⁻¹ * p x := by rw [map_mul, map_inv, hℓp]
      _ = (b (p x) : G)⁻¹ * ((b (p x) : G) * (k (p x) : G)) :=
        congrArg ((b (p x) : G)⁻¹ * ·) (hBK (p x)).symm
      _ = _ := inv_mul_cancel_left _ _
  let b' (x : E) : B.comap p :=
    ⟨ℓ x, by change p (ℓ x) ∈ B; rw [hℓp]; exact (b (p x)).property⟩
  let k' (x : E) : K.comap p :=
    ⟨(ℓ x)⁻¹ * x, by change p ((ℓ x)⁻¹ * x) ∈ K; rw [hkp]; exact (k (p x)).property⟩
  have hb' : Continuous b' := hℓ.subtype_mk _
  have hk' : Continuous k' := (hℓ.inv.mul continuous_id).subtype_mk _
  have hbcomp : (fun x : B.comap p ↦ p.subgroupComap B x) ∘ b' = b ∘ p :=
    funext fun x ↦ Subtype.ext (hℓp x)
  have hkcomp : (fun x : K.comap p ↦ p.subgroupComap K x) ∘ k' = k ∘ p :=
    funext fun x ↦ Subtype.ext (hkp x)
  refine ⟨b', k', contMDiff_of_comp_localDiffeomorph hpB hb' ?_,
    contMDiff_of_comp_localDiffeomorph hpK hk' ?_, fun x ↦ ?_⟩
  · rw [hbcomp]
    exact hb.comp hp
  · rw [hkcomp]
    exact hk.comp hp
  · exact mul_inv_cancel_left (ℓ x) x

set_option backward.isDefEq.respectTransparency false in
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
  let : ChartedSpace HB' (B.comap C.proj) := ‹ChartedSpace HB' (C.preimage B)›
  let : ChartedSpace HK' (K.comap C.proj) := ‹ChartedSpace HK' (C.preimage K)›
  exact exists_smooth_product_factors_of_lift C.proj B K hp hpB hpK b k hBK hb hk ℓ hℓ hℓp

end Langlands.RealCoveringGroups
