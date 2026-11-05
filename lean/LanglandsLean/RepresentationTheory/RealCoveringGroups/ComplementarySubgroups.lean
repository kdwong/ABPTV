import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Multiplication of complementary Lie subgroups

The home node is `unitary_shimura.smooth_cover_product_factors`, in
`RepresentationTheory.RealCoveringGroups`.
-/

noncomputable section

open Filter
open scoped Pointwise Topology Manifold ContDiff

namespace Langlands.RealCoveringGroups

/-- The product of a closed subgroup and a compact subgroup with trivial
intersection gives unique factors if it contains an identity neighbourhood and
the compact subgroup meets every connected component.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem bijective_subgroup_mul_of_mem_nhds_one_of_meets_components
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S K : Subgroup G)
    (hS : IsClosed (S : Set G)) (hK : IsCompact (K : Set G)) (hd : Disjoint S K)
    (hmeet : ∀ g : G, ∃ k : K, (k : G) ∈ connectedComponent g)
    (hlocal : (S : Set G) * (K : Set G) ∈ 𝓝 (1 : G)) :
    Function.Bijective (fun p : S × K ↦ (p.1 : G) * (p.2 : G)) := by
  constructor
  · rintro ⟨s, k⟩ ⟨t, l⟩ h
    change (s : G) * (k : G) = (t : G) * (l : G) at h
    have he : (t : G)⁻¹ * (s : G) = (l : G) * (k : G)⁻¹ := by
      calc
        _ = (t : G)⁻¹ * ((s : G) * (k : G)) * (k : G)⁻¹ := by group
        _ = _ := by rw [h]; group
    have h1 : (t : G)⁻¹ * (s : G) = 1 :=
      Subgroup.disjoint_def.mp hd (S.mul_mem (S.inv_mem t.property) s.property)
        (he.symm ▸ K.mul_mem l.property (K.inv_mem k.property))
    have hs : (s : G) = (t : G) := by
      simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using
        congrArg (fun x : G ↦ (t : G) * x) h1
    have hk : (k : G) = (l : G) := mul_left_cancel (hs ▸ h)
    exact Prod.ext (Subtype.ext hs) (Subtype.ext hk)
  · have ho : IsOpen ((S : Set G) * (K : Set G)) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨s, hs, k, hk, rfl⟩
      let z : G → G := fun x ↦ s⁻¹ * x * k⁻¹
      have hz : Continuous z := (continuous_const.mul continuous_id).mul continuous_const
      have hz₁ : z (s * k) = 1 := by simp [z, ← mul_assoc]
      have ht : Tendsto z (𝓝 (s * k)) (𝓝 (1 : G)) := hz₁ ▸ hz.continuousAt
      filter_upwards [ht hlocal] with y hy
      obtain ⟨s', hs', k', hk', he⟩ := hy
      change s' * k' = z y at he
      refine ⟨s * s', S.mul_mem hs hs', k' * k, K.mul_mem hk' hk, ?_⟩
      calc
        _ = s * (s' * k') * k := by group
        _ = y := by rw [he]; dsimp only [z]; group
    have hcl := hS.mul_right_of_isCompact hK
    intro g
    obtain ⟨k, hk⟩ := hmeet g
    have hk' : (k : G) ∈ (S : Set G) * (K : Set G) :=
      ⟨1, S.one_mem, k, k.property, one_mul _⟩
    have hg : g ∈ (S : Set G) * (K : Set G) :=
      (IsClopen.connectedComponent_subset ⟨hcl, ho⟩ hk')
        (by rw [← connectedComponent_eq hk]; exact mem_connectedComponent)
    obtain ⟨s, hs, u, hu, he⟩ := hg
    exact ⟨(⟨s, hs⟩, ⟨u, hu⟩), he⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- If multiplication of complementary closed and compact subgroups is a
local diffeomorphism at the identity and the compact subgroup meets every
connected component, it is a global diffeomorphism.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem exists_diffeomorph_subgroup_mul_of_localDiffeomorphAt_of_meets_components
    {G EG HG ES HS EK HK : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
    (S K : Subgroup G) [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IS : ModelWithCorners ℝ ES HS} {IK : ModelWithCorners ℝ EK HK}
    [ChartedSpace HS S] [LieGroup IS ∞ S] [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hs : ContMDiff IS IG ∞ (S.subtype : S → G)) (hk : ContMDiff IK IG ∞ (K.subtype : K → G))
    (hS : IsClosed (S : Set G)) (hK : IsCompact (K : Set G)) (hd : Disjoint S K)
    (hmeet : ∀ g : G, ∃ k : K, (k : G) ∈ connectedComponent g)
    (hlocal : IsLocalDiffeomorphAt (IS.prod IK) IG ∞
      (fun p : S × K ↦ (p.1 : G) * (p.2 : G)) (1, 1)) :
    ∃ e : Diffeomorph (IS.prod IK) IG (S × K) G ∞,
      ∀ p, e p = (p.1 : G) * (p.2 : G) := by
  let f : S × K → G := fun p ↦ (p.1 : G) * (p.2 : G)
  have hf₁ : f (1, 1) = 1 := by simp [f]
  change IsLocalDiffeomorphAt (IS.prod IK) IG ∞ f (1, 1) at hlocal
  let u := hlocal.localInverse
  have hn : (S : Set G) * (K : Set G) ∈ 𝓝 (1 : G) := by
    rw [← hf₁]
    filter_upwards [hlocal.localInverse_eventuallyEq_right] with y hy
    exact ⟨(u y).1, (u y).1.property, (u y).2, (u y).2.property, hy⟩
  let e : (S × K) ≃ G := Equiv.ofBijective f
    (bijective_subgroup_mul_of_mem_nhds_one_of_meets_components S K hS hK hd hmeet hn)
  have h_inv : ContMDiff IG (IS.prod IK) ∞ e.symm := by
    intro g
    let s := (e.symm g).1
    let k := (e.symm g).2
    have hsk : (s : G) * (k : G) = g := e.apply_symm_apply g
    let z : G → G := fun y ↦ (s : G)⁻¹ * y * (k : G)⁻¹
    have hz : ContMDiff IG IG ∞ z := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have hz₁ : z g = f (1, 1) := by rw [hf₁]; dsimp only [z]; rw [← hsk]; group
    have hu := hlocal.localInverse_contMDiffAt.comp_of_eq hz.contMDiffAt hz₁
    let q : G → S × K := fun y ↦ (s * (u (z y)).1, (u (z y)).2 * k)
    have hq : ContMDiffAt IG (IS.prod IK) ∞ q g :=
      (contMDiffAt_const.mul hu.fst).prodMk (hu.snd.mul contMDiffAt_const)
    apply hq.congr_of_eventuallyEq
    have ht : Tendsto z (𝓝 g) (𝓝 (f (1, 1))) := hz₁ ▸ hz.continuous.continuousAt
    filter_upwards [hlocal.localInverse_eventuallyEq_right.comp_tendsto ht] with y hy
    apply e.injective
    change e (e.symm y) = f (q y)
    rw [e.apply_symm_apply]
    symm
    have h₁ : f (u (z y)) = z y := hy
    calc
      f (q y) = (s : G) * f (u (z y)) * (k : G) := by
        simp only [f, q, Subgroup.coe_mul, mul_assoc]
      _ = y := by rw [h₁]; dsimp only [z]; group
  refine ⟨?_, ?_⟩
  · exact {
      toEquiv := e
      contMDiff_toFun := (hs.comp contMDiff_fst).mul (hk.comp contMDiff_snd)
      contMDiff_invFun := h_inv }
  · intro p
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A bijective sum of the two inclusion differentials at the identity
gives a global multiplication diffeomorphism when the compact subgroup
meets every connected component.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem exists_diffeomorph_subgroup_mul_of_tangent_sum_of_meets_components
    {G EG HG ES HS EK HK : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
    (S K : Subgroup G)
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES] [TopologicalSpace HS]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
    {IS : ModelWithCorners ℝ ES HS} {IK : ModelWithCorners ℝ EK HK}
    [ChartedSpace HS S] [LieGroup IS ∞ S] [BoundarylessManifold IS S]
    [ChartedSpace HK K] [LieGroup IK ∞ K] [BoundarylessManifold IK K]
    (hs : ContMDiff IS IG ∞ (S.subtype : S → G)) (hk : ContMDiff IK IG ∞ (K.subtype : K → G))
    (hS : IsClosed (S : Set G)) (hK : IsCompact (K : Set G)) (hd : Disjoint S K)
    (hmeet : ∀ g : G, ∃ k : K, (k : G) ∈ connectedComponent g)
    (hsum : Function.Bijective
      ((mfderiv IS IG (S.subtype : S → G) 1).coprod (mfderiv IK IG (K.subtype : K → G) 1))) :
    ∃ e : Diffeomorph (IS.prod IK) IG (S × K) G ∞,
      ∀ p, e p = (p.1 : G) * (p.2 : G) := by
  apply exists_diffeomorph_subgroup_mul_of_localDiffeomorphAt_of_meets_components S K hs hk hS hK hd hmeet
  let f : S × K → G := fun p ↦ (p.1 : G) * (p.2 : G)
  have hf : ContMDiff (IS.prod IK) IG ∞ f := (hs.comp contMDiff_fst).mul (hk.comp contMDiff_snd)
  let df : ES × EK →L[ℝ] EG := mfderiv (IS.prod IK) IG f (1, 1)
  have hd : Function.Bijective df := by
    have he : (⇑df : ES × EK → EG) =
        ((mfderiv IS IG (S.subtype : S → G) 1).coprod (mfderiv IK IG (K.subtype : K → G) 1)) := by
      funext v
      change @Eq EG (mfderiv (IS.prod IK) IG f (1, 1) v)
        ((mfderiv IS IG (S.subtype : S → G) 1).coprod (mfderiv IK IG (K.subtype : K → G) 1) v)
      rw [mfderiv_prod_eq_add_apply (hf.mdifferentiableAt (by simp))]
      have h₁ : (fun x : S ↦ f (x, 1)) = (S.subtype : S → G) := by funext x; simp [f]
      have h₂ : (fun y : K ↦ f (1, y)) = (K.subtype : K → G) := by funext y; simp [f]
      rw [h₁, h₂]
      rfl
    change Function.Bijective (⇑df : ES × EK → EG)
    rw [he]
    exact hsum
  let e : (ES × EK) ≃L[ℝ] EG := ContinuousLinearEquiv.ofBijective df
    (LinearMap.ker_eq_bot_of_injective (f := df.toLinearMap) hd.1)
    (LinearMap.range_eq_top_of_surjective df.toLinearMap hd.2)
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hf.contMDiffOn isOpen_univ (Set.mem_univ _)
    BoundarylessManifold.isInteriorPoint (by simp) (show e.toContinuousLinearMap = df from rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The product of a closed subgroup and a compact subgroup with trivial
intersection gives unique factors if it contains a neighborhood of the identity.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem bijective_subgroup_mul_of_mem_nhds_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace G] (S K : Subgroup G)
    (hS : IsClosed (S : Set G)) (hK : IsCompact (K : Set G)) (hd : Disjoint S K)
    (hlocal : (S : Set G) * (K : Set G) ∈ 𝓝 (1 : G)) :
    Function.Bijective (fun p : S × K ↦ (p.1 : G) * (p.2 : G)) :=
  bijective_subgroup_mul_of_mem_nhds_one_of_meets_components S K hS hK hd
    (fun g ↦ ⟨1, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩) hlocal

set_option backward.isDefEq.respectTransparency false in
/-- If multiplication of complementary closed and compact subgroups is a
local diffeomorphism at the identity, it is a global diffeomorphism.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem exists_diffeomorph_subgroup_mul_of_localDiffeomorphAt
    {G EG HG ES HS EK HK : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
    (S K : Subgroup G) [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IS : ModelWithCorners ℝ ES HS} {IK : ModelWithCorners ℝ EK HK}
    [ChartedSpace HS S] [LieGroup IS ∞ S] [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hs : ContMDiff IS IG ∞ (S.subtype : S → G)) (hk : ContMDiff IK IG ∞ (K.subtype : K → G))
    (hS : IsClosed (S : Set G)) (hK : IsCompact (K : Set G)) (hd : Disjoint S K)
    (hlocal : IsLocalDiffeomorphAt (IS.prod IK) IG ∞
      (fun p : S × K ↦ (p.1 : G) * (p.2 : G)) (1, 1)) :
    ∃ e : Diffeomorph (IS.prod IK) IG (S × K) G ∞,
      ∀ p, e p = (p.1 : G) * (p.2 : G) :=
  exists_diffeomorph_subgroup_mul_of_localDiffeomorphAt_of_meets_components S K hs hk hS hK hd
    (fun g ↦ ⟨1, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩) hlocal

set_option backward.isDefEq.respectTransparency false in
/-- A bijective sum of the two inclusion differentials at the identity
gives a global multiplication diffeomorphism.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem exists_diffeomorph_subgroup_mul_of_tangent_sum
    {G EG HG ES HS EK HK : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
    (S K : Subgroup G)
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES] [TopologicalSpace HS]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
    {IS : ModelWithCorners ℝ ES HS} {IK : ModelWithCorners ℝ EK HK}
    [ChartedSpace HS S] [LieGroup IS ∞ S] [BoundarylessManifold IS S]
    [ChartedSpace HK K] [LieGroup IK ∞ K] [BoundarylessManifold IK K]
    (hs : ContMDiff IS IG ∞ (S.subtype : S → G)) (hk : ContMDiff IK IG ∞ (K.subtype : K → G))
    (hS : IsClosed (S : Set G)) (hK : IsCompact (K : Set G)) (hd : Disjoint S K)
    (hsum : Function.Bijective
      ((mfderiv IS IG (S.subtype : S → G) 1).coprod (mfderiv IK IG (K.subtype : K → G) 1))) :
    ∃ e : Diffeomorph (IS.prod IK) IG (S × K) G ∞,
      ∀ p, e p = (p.1 : G) * (p.2 : G) :=
  exists_diffeomorph_subgroup_mul_of_tangent_sum_of_meets_components S K hs hk hS hK hd
    (fun g ↦ ⟨1, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩) hsum

end Langlands.RealCoveringGroups
