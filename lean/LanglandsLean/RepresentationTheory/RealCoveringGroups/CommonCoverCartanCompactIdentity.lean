import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdentityImageAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover

/-! # Cartan and compact identity comparisons on a common finite cover -/

noncomputable section

open LieGroups Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance commonCoverCartanCompactIdentityRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section Cartan

variable {G H S E F ES : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES] [FiniteDimensional ℝ ES]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H] [T2Space H]
  [Group S] [TopologicalSpace S] [ChartedSpace ES S] [LieGroup 𝓘(ℝ, ES) ∞ S] [T2Space S]

local notation "IG" => 𝓘(ℝ, E)
local notation "IH" => 𝓘(ℝ, F)
local notation "IS" => 𝓘(ℝ, ES)

private theorem mem_centralizer_exponentialSubgroup_iff
    (a : Submodule ℝ (GroupLieAlgebra IG G)) (g : G) :
    g ∈ Subgroup.centralizer (exponentialSubgroup (M := IG) a : Set G) ↔
      ∀ X ∈ a, lieAdjoint (I := IG) g X = X := by
  rw [exponentialSubgroup, Subgroup.centralizer_closure]
  constructor
  · intro hg X hX
    apply (mem_centralizer_exp_line_iff (I := IG) X g).mp
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    rintro _ ⟨t, rfl⟩
    exact hg _ ⟨t • X, a.smul_mem t hX, rfl⟩
  · intro hg
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨X, hX, rfl⟩
    have hline := (mem_centralizer_exp_line_iff (I := IG) X g).mpr (hg X hX)
    apply Subgroup.mem_centralizer_iff.mp hline
    refine ⟨1, ?_⟩
    change lieGroupExp (I := IG) ((1 : ℝ) • X) = lieGroupExp (I := IG) X
    rw [one_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem mem_comap_centralizer_exponentialSubgroup_iff
    (p : S →* G) (hp : ContMDiff IS IG ∞ p)
    (hd : Function.Bijective (homLieDifferential (I := IS) (J := IG) p))
    (a : Submodule ℝ (GroupLieAlgebra IG G)) (x : S) :
    x ∈ (Subgroup.centralizer (exponentialSubgroup (M := IG) a : Set G)).comap p ↔
      ∀ X ∈ a.comap (homLieDifferential (I := IS) (J := IG) p).toLinearMap,
        lieAdjoint (I := IS) x X = X := by
  let dp := homLieDifferential (I := IS) (J := IG) p
  change p x ∈ Subgroup.centralizer (exponentialSubgroup (M := IG) a : Set G) ↔ _
  rw [mem_centralizer_exponentialSubgroup_iff]
  constructor
  · intro h X hX
    apply hd.injective
    change dp (lieAdjoint (I := IS) x X) = dp X
    rw [homLieDifferential_adjoint p hp]
    exact h (dp X) hX
  · intro h Y hY
    obtain ⟨X, rfl⟩ := hd.surjective Y
    rw [← homLieDifferential_adjoint p hp, h X hY]

/-- Cartan centralizers defined by corresponding exponential subgroups
have the same inverse image under two projections with bijective
differentials.

Blueprint: unitary_shimura.common_cover_cartan_compact_identity
-/
theorem centralizer_exponentialSubgroup_comap_eq_of_bijective_differential
    (p : S →* G) (q : S →* H) (hp : ContMDiff IS IG ∞ p) (hq : ContMDiff IS IH ∞ q)
    (hdp : Function.Bijective (homLieDifferential (I := IS) (J := IG) p))
    (hdq : Function.Bijective (homLieDifferential (I := IS) (J := IH) q))
    (a : Submodule ℝ (GroupLieAlgebra IG G)) (b : Submodule ℝ (GroupLieAlgebra IH H))
    (hab : a.comap (homLieDifferential (I := IS) (J := IG) p).toLinearMap =
      b.comap (homLieDifferential (I := IS) (J := IH) q).toLinearMap) :
    (Subgroup.centralizer (exponentialSubgroup (M := IG) a : Set G)).comap p =
      (Subgroup.centralizer (exponentialSubgroup (M := IH) b : Set H)).comap q := by
  ext x
  rw [mem_comap_centralizer_exponentialSubgroup_iff p hp hdp,
    mem_comap_centralizer_exponentialSubgroup_iff q hq hdq, hab]

end Cartan

section Compact

variable {G H S E F ES V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace F H]
  [LieGroup 𝓘(ℝ, F) ∞ H] [T2Space H]
  [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [ChartedSpace ES S]
  [LieGroup 𝓘(ℝ, ES) ∞ S] [T2Space S]

local notation "IG" => 𝓘(ℝ, E)
local notation "IH" => 𝓘(ℝ, F)
local notation "IS" => 𝓘(ℝ, ES)
local notation "IV" => 𝓘(ℝ, V)
local notation "IW" => 𝓘(ℝ, W)
set_option quotPrecheck false in
local notation "Id[" K "]" => (Subgroup.connectedComponentOfOne ↥K).map (K).subtype
set_option quotPrecheck false in
local notation "d[" src "," dst "," p "]" => (homLieDifferential (I := src) (J := dst) p).toLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem compactIdentityImage_coveringPreimage
    (p : S →* G) (hp : IsCoveringMap p) (hdp : IsLocalDiffeomorph IS IG ∞ p)
    (K : Subgroup G) [ChartedSpace V K] [LieGroup IV ∞ K]
    (hK : ContMDiff IV IG ∞ K.subtype) :
    Id[K.comap p] =
        exponentialSubgroup (M := IS) ((d[IV, IG, K.subtype]).range.comap (d[IS, IG, p])) ∧
      (Id[K.comap p]).map p = Id[K] := by
  let : CompleteSpace ES := FiniteDimensional.complete ℝ ES
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let D := K.comap p
  let q := p.subgroupComap K
  have hq : IsCoveringMap (q : D → K) := hp.restrictPreimage (K : Set G)
  letI := localHomeomorphPullbackChartedSpace (V := V) hq.isLocalHomeomorph
  letI := localHomeomorphPullback_lieGroup (V := V) q hq.isLocalHomeomorph
  have hqd : IsLocalDiffeomorph IV IV ∞ q :=
    localHomeomorphPullback_isLocalDiffeomorph (V := V) hq.isLocalHomeomorph
  obtain ⟨hj, hjr⟩ := coveringPreimage_subtype_smooth_and_differential_range p hp hdp K hK
  constructor
  · rw [map_connectedComponentOfOne_eq_exponentialSubgroup D.subtype hj]
    congr 1
  · have hqr : (homLieHom q hqd.contMDiff).toLinearMap.range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      exact (hqd.mfderivToContinuousLinearEquiv (by simp) 1).surjective
    have hqc : (Subgroup.connectedComponentOfOne D).map q = Subgroup.connectedComponentOfOne K := by
      rw [map_connectedComponentOfOne_eq_exponentialSubgroup q hqd.contMDiff, hqr,
        exponentialSubgroup_top_eq_connectedComponentOfOne]
    change ((Subgroup.connectedComponentOfOne D).map D.subtype).map p = Id[K]
    rw [Subgroup.map_map, show p.comp D.subtype = K.subtype.comp q from rfl,
      ← Subgroup.map_map, hqc]

set_option backward.isDefEq.respectTransparency false in
/-- The images in the common cover of the two compact identity
components of the inverse images coincide when their Lie subspaces
coincide.

Blueprint: unitary_shimura.common_cover_cartan_compact_identity
-/
theorem compactIdentityImage_coveringPreimages_eq
    (p : S →* G) (q : S →* H) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hdp : IsLocalDiffeomorph IS IG ∞ p) (hdq : IsLocalDiffeomorph IS IH ∞ q)
    (K : Subgroup G) (L : Subgroup H)
    [ChartedSpace V K] [LieGroup IV ∞ K] [ChartedSpace W L] [LieGroup IW ∞ L]
    (hK : ContMDiff IV IG ∞ K.subtype) (hL : ContMDiff IW IH ∞ L.subtype)
    (hLie : (d[IV, IG, K.subtype]).range.comap (d[IS, IG, p]) =
      (d[IW, IH, L.subtype]).range.comap (d[IS, IH, q])) :
    Id[K.comap p] = Id[L.comap q] := by
  obtain ⟨h₁, _⟩ := compactIdentityImage_coveringPreimage p hp hdp K hK
  obtain ⟨h₂, _⟩ := compactIdentityImage_coveringPreimage q hq hdq L hL
  rw [h₁, h₂, hLie]

set_option backward.isDefEq.respectTransparency false in
private theorem isLocalDiffeomorph_compact_projection
    {G' S' V' W' : Type*} [Group G'] [Group S']
    [TopologicalSpace G'] [T2Space G'] [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    [ChartedSpace V' S'] [LieGroup 𝓘(ℝ, V') ∞ S'] [ChartedSpace W' G']
    [LieGroup 𝓘(ℝ, W') ∞ G']
    (f : S' →* G') (hf : Continuous f) (hs : Function.Surjective f) [Finite f.ker] :
    IsLocalDiffeomorph 𝓘(ℝ, V') 𝓘(ℝ, W') ∞ f := by
  let : IsTopologicalGroup S' := topologicalGroup_of_lieGroup 𝓘(ℝ, V') ∞
  let : IsTopologicalGroup G' := topologicalGroup_of_lieGroup 𝓘(ℝ, W') ∞
  have hquot : IsQuotientMap f := .of_surjective_continuous hs hf
  have hcov : IsCoveringMap f :=
    (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
      (Set.toFinite _).isDiscrete).isCoveringMap
  exact isLocalDiffeomorph_of_finite_ker f
    (TauCeti.Lie.contMDiff_of_continuous_monoidHom f hf) hcov

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- A common compact identity subgroup on the finite cover maps onto
both compact identity images by local diffeomorphisms.

Blueprint: unitary_shimura.common_cover_cartan_compact_identity
-/
theorem exists_common_compactIdentity_projections
    (p : S →* G) (q : S →* H) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hps : Function.Surjective p) [Finite p.ker] [Finite q.ker]
    (hdp : IsLocalDiffeomorph IS IG ∞ p) (hdq : IsLocalDiffeomorph IS IH ∞ q)
    (K : Subgroup G) (L : Subgroup H)
    [ChartedSpace V K] [LieGroup IV ∞ K] [CompactSpace K]
    [ChartedSpace W L] [LieGroup IW ∞ L]
    [ChartedSpace V ↥(Id[K])] [LieGroup IV ∞ ↥(Id[K])]
    [ChartedSpace W ↥(Id[L])] [LieGroup IW ∞ ↥(Id[L])]
    (hK : ContMDiff IV IG ∞ K.subtype) (hL : ContMDiff IW IH ∞ L.subtype)
    (hLie : (d[IV, IG, K.subtype]).range.comap (d[IS, IG, p]) =
      (d[IW, IH, L.subtype]).range.comap (d[IS, IH, q])) :
    let D := Id[K.comap p]
    D.map p = Id[K] ∧ D.map q = Id[L] ∧
      ∃ (hD : CompactSpace D) (c : ChartedSpace V D)
        (f : D →* Id[K]) (g : D →* Id[L]),
        letI := hD
        letI := c
        ∃ hLieD : LieGroup IV ∞ D,
          letI := hLieD
          IsLocalDiffeomorph IV IV ∞ f ∧ IsLocalDiffeomorph IV IW ∞ g ∧
          (∀ x : D, (f x).val = p x.val) ∧ (∀ x : D, (g x).val = q x.val) ∧
          ContMDiff IV IS ∞ D.subtype := by
  intro D
  let S₁ := K.comap p
  let p₁ := p.subgroupComap K
  have hp₁ : IsCoveringMap (p₁ : S₁ → K) := hp.restrictPreimage (K : Set G)
  letI := localHomeomorphPullbackChartedSpace (V := V) hp₁.isLocalHomeomorph
  letI := localHomeomorphPullback_lieGroup (V := V) p₁ hp₁.isLocalHomeomorph
  letI : CompactSpace S₁ := compactSpace_comap_of_covering_finite_ker p hps hp K
  letI : LocallyConnectedSpace S₁ := ChartedSpace.locallyConnectedSpace V _
  obtain ⟨hle, _, _, _, hD, c, hDlie, hinc, _, _⟩ := exists_compactIdentityImage_atlas (I := IV) S₁
  letI : CompactSpace D := hD
  letI : ChartedSpace V D := c
  letI : LieGroup IV ∞ D := hDlie
  have heq : D = Id[L.comap q] :=
    compactIdentityImage_coveringPreimages_eq p q hp hq hdp hdq K L hK hL hLie
  have hpD : D.map p = Id[K] := (compactIdentityImage_coveringPreimage p hp hdp K hK).2
  have hqD : D.map q = Id[L] :=
    (congrArg (fun M : Subgroup S ↦ M.map q) heq).trans
      (compactIdentityImage_coveringPreimage q hq hdq L hL).2
  let f := (p.comp D.subtype).codRestrict (Id[K]) (fun x ↦ hpD ▸ ⟨x.val, x.property, rfl⟩)
  let g := (q.comp D.subtype).codRestrict (Id[L]) (fun x ↦ hqD ▸ ⟨x.val, x.property, rfl⟩)
  have hfc : Continuous f := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hgc : Continuous g := (hq.continuous.comp continuous_subtype_val).subtype_mk _
  have hfs : Function.Surjective f := by
    intro y
    have hy : y.val ∈ D.map p := hpD.symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hgs : Function.Surjective g := by
    intro y
    have hy : y.val ∈ D.map q := hqD.symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let i (x : f.ker) : p.ker := ⟨x.val.val, congrArg Subtype.val x.property⟩
  let j (x : g.ker) : q.ker := ⟨x.val.val, congrArg Subtype.val x.property⟩
  letI : Finite f.ker := Finite.of_injective i (fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : p.ker ↦ x.val) h)))
  letI : Finite g.ker := Finite.of_injective j (fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : q.ker ↦ x.val) h)))
  have hsub := (coveringPreimage_subtype_smooth_and_differential_range p hp hdp K hK).1
  have hDsub : ContMDiff IV IS ∞ D.subtype := hsub.comp hinc
  exact ⟨hpD, hqD, hD, c, f, g, hDlie,
    isLocalDiffeomorph_compact_projection f hfc hfs,
    isLocalDiffeomorph_compact_projection g hgc hgs, fun _ ↦ rfl, fun _ ↦ rfl, hDsub⟩

set_option backward.isDefEq.respectTransparency false in
/-- Matched ambient values of two compact tangent vectors give a common
tangent vector on the compact cover.

Blueprint: unitary_shimura.common_cover_cartan_compact_identity
-/
theorem exists_common_compact_tangent_of_ambient_comparison
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (f : S →* G) (g : S →* H) (hf : ContMDiff IS IG ∞ f) (hg : ContMDiff IS IH ∞ g)
    (K : Subgroup G) (L : Subgroup H) (D : Subgroup S)
    [ChartedSpace V K] [LieGroup IV ∞ K] [ChartedSpace W L] [LieGroup IW ∞ L]
    [ChartedSpace T D] [LieGroup 𝓘(ℝ, T) ∞ D]
    (hK : ContMDiff IV IG ∞ K.subtype) (hL : ContMDiff IW IH ∞ L.subtype)
    (hD : ContMDiff 𝓘(ℝ, T) IS ∞ D.subtype)
    (p : D →* K) (q : D →* L) (hp : K.subtype.comp p = f.comp D.subtype)
    (hq : L.subtype.comp q = g.comp D.subtype)
    (hpd : IsLocalDiffeomorph 𝓘(ℝ, T) IV ∞ p) (hqs : ContMDiff 𝓘(ℝ, T) IW ∞ q)
    (hLi : Function.Injective (d[IW, IH, L.subtype]))
    (e : GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IH H)
    (he : ∀ X, d[IS, IH, g] X = e (d[IS, IG, f] X))
    (Z : GroupLieAlgebra IV K) (Z' : GroupLieAlgebra IW L)
    (hZ : d[IW, IH, L.subtype] Z' = e (d[IV, IG, K.subtype] Z)) :
    ∃ Y : GroupLieAlgebra 𝓘(ℝ, T) D,
      d[𝓘(ℝ, T), IV, p] Y = Z ∧ d[𝓘(ℝ, T), IW, q] Y = Z' := by
  let IT := 𝓘(ℝ, T)
  obtain ⟨Y, hY⟩ := (hpd.mfderivToContinuousLinearEquiv (by simp) 1).surjective Z
  change d[IT, IV, p] Y = Z at hY
  have hpDiff := congrArg (homLieDifferential (I := IT) (J := IG)) hp
  rw [homLieDifferential_comp p K.subtype hpd.contMDiff hK,
    homLieDifferential_comp D.subtype f hD hf] at hpDiff
  have hqDiff := congrArg (homLieDifferential (I := IT) (J := IH)) hq
  rw [homLieDifferential_comp q L.subtype hqs hL,
    homLieDifferential_comp D.subtype g hD hg] at hqDiff
  have hpY : d[IV, IG, K.subtype] (d[IT, IV, p] Y) =
      d[IS, IG, f] (d[IT, IS, D.subtype] Y) := DFunLike.congr_fun hpDiff Y
  have hqY : d[IW, IH, L.subtype] (d[IT, IW, q] Y) =
      d[IS, IH, g] (d[IT, IS, D.subtype] Y) := DFunLike.congr_fun hqDiff Y
  refine ⟨Y, hY, hLi ?_⟩
  rw [hqY, he, ← hpY, hY, hZ]

end Compact

end Langlands.RealCoveringGroups
