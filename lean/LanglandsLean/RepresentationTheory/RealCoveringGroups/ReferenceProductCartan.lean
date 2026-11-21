import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverCartanCompactIdentity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieGroupImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductFaithfulMatrix
import LieGroups.LieHomomorphismGraph

/-! # The Cartan and the involution of the reference product -/

noncomputable section

open LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance referenceCartanRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The literal compact subgroup product carries the transported
product Lie structure under its canonical coordinate isomorphism.

Blueprint: unitary_shimura.product_spherical_petite_classification
-/
theorem exists_productCompactLieStructure
    {G H E F X Y : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [T2Space G] [T2Space H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
    (I : ModelWithCorners ℝ E X) (J : ModelWithCorners ℝ F Y)
    (K : Subgroup G) (L : Subgroup H)
    [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
    [ChartedSpace Y L] [LieGroup J ∞ L] [CompactSpace L] :
    CompactSpace ↥(K.prod L) ∧
      ∃ c : ChartedSpace (ModelProd X Y) ↥(K.prod L),
        let := c
        LieGroup (I.prod J) ∞ ↥(K.prod L) ∧
          ContMDiff (I.prod J) (I.prod J) ∞ (K.prodEquiv L) ∧
          ContMDiff (I.prod J) (I.prod J) ∞ (K.prodEquiv L).symm := by
  let e := K.prodEquiv L
  have he : Continuous e.symm :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  obtain ⟨c, hLie, hs, hi⟩ :=
    exists_lieGroup_chartedSpace_of_compact_mulEquiv (I := I.prod J) e.symm he
  exact ⟨e.symm.surjective.compactSpace he, c, hLie, hi, hs⟩

section Product

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Iₚ" => ModelWithCorners.prod I J
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔥" => GroupLieAlgebra J H
local notation "𝔭" => GroupLieAlgebra Iₚ (G × H)

/-- The two projection differentials identify the product tangent Lie algebra.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
def groupLieAlgebraProdEquiv : 𝔭 ≃ₗ⁅ℝ⁆ (𝔤 × 𝔥) := by
  let p : 𝔭 →ₗ⁅ℝ⁆ (𝔤 × 𝔥) :=
    (productSourceLieHom («I» := I) («J» := J)).prod (productTargetLieHom («I» := I) («J» := J))
  have hp (v : 𝔭) : p v = (v.1, v.2) :=
    Prod.ext (productSourceLieHom_apply v) (productTargetLieHom_apply v)
  refine LieEquiv.ofBijective p ⟨?_, fun w ↦ ⟨(w.1, w.2), hp _⟩⟩
  intro v w h
  rw [hp v, hp w] at h
  exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

@[simp]
theorem groupLieAlgebraProdEquiv_apply (v : 𝔭) :
    groupLieAlgebraProdEquiv v = (v.1, v.2) := by
  change (productSourceLieHom («I» := I) («J» := J) v,
    productTargetLieHom («I» := I) («J» := J) v) = (v.1, v.2)
  rw [productSourceLieHom_apply, productTargetLieHom_apply]
  rfl

/-- The differential of the product automorphism acts by the two factor
differentials.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem homLieDifferential_prodCongr (θ : MulAut G) (ϑ : MulAut H)
    (hθ : ContMDiff I I ∞ θ) (hϑ : ContMDiff J J ∞ ϑ) (v : 𝔭) :
    groupLieAlgebraProdEquiv (homLieDifferential («I» := Iₚ) («J» := Iₚ)
      (θ.prodCongr ϑ).toMonoidHom v) =
      (homLieDifferential («I» := I) («J» := I) θ.toMonoidHom v.1,
        homLieDifferential («I» := J) («J» := J) ϑ.toMonoidHom v.2) := by
  let ρ := (θ.prodCongr ϑ).toMonoidHom
  have hs : ContMDiff Iₚ Iₚ ∞ ρ :=
    (hθ.comp contMDiff_fst).prodMk (hϑ.comp contMDiff_snd)
  have h₁ : (MonoidHom.fst G H).comp ρ = θ.toMonoidHom.comp (MonoidHom.fst G H) :=
    MonoidHom.ext fun _ ↦ rfl
  have h₂ : (MonoidHom.snd G H).comp ρ = ϑ.toMonoidHom.comp (MonoidHom.snd G H) :=
    MonoidHom.ext fun _ ↦ rfl
  have h₁' := congrArg (fun f ↦ homLieDifferential («I» := Iₚ) («J» := I) f v) h₁
  have h₂' := congrArg (fun f ↦ homLieDifferential («I» := Iₚ) («J» := J) f v) h₂
  rw [homLieDifferential_comp ρ (MonoidHom.fst G H) hs contMDiff_fst,
    homLieDifferential_comp (MonoidHom.fst G H) θ.toMonoidHom contMDiff_fst hθ] at h₁'
  rw [homLieDifferential_comp ρ (MonoidHom.snd G H) hs contMDiff_snd,
    homLieDifferential_comp (MonoidHom.snd G H) ϑ.toMonoidHom contMDiff_snd hϑ] at h₂'
  change productSourceLieHom («I» := I) («J» := J)
    (homLieDifferential («I» := Iₚ) («J» := Iₚ) ρ v) =
      homLieDifferential («I» := I) («J» := I) θ.toMonoidHom
        (productSourceLieHom («I» := I) («J» := J) v) at h₁'
  change productTargetLieHom («I» := I) («J» := J)
    (homLieDifferential («I» := Iₚ) («J» := Iₚ) ρ v) =
      homLieDifferential («I» := J) («J» := J) ϑ.toMonoidHom
        (productTargetLieHom («I» := I) («J» := J) v) at h₂'
  rw [groupLieAlgebraProdEquiv_apply]
  apply Prod.ext
  · rw [productSourceLieHom_apply, productSourceLieHom_apply] at h₁'
    exact h₁'
  · rw [productTargetLieHom_apply, productTargetLieHom_apply] at h₂'
    exact h₂'

/-- The product fixed subgroup is the product of the fixed subgroups.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem cartanFixedSubgroup_prodCongr (θ : MulAut G) (ϑ : MulAut H) :
    cartanFixedSubgroup (θ.prodCongr ϑ) =
      (cartanFixedSubgroup θ).prod (cartanFixedSubgroup ϑ) := by
  ext x
  change (θ x.1, ϑ x.2) = x ↔ θ x.1 = x.1 ∧ ϑ x.2 = x.2
  exact Prod.ext_iff

/-- The actual product fixed subgroup has the product compact Lie
structure, for which its ambient inclusion is smooth.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_referenceProduct_compactLieStructure
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [T2Space G] [T2Space H]
    (θ : MulAut G) (ϑ : MulAut H)
    [ChartedSpace U (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, U) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    [ChartedSpace V (cartanFixedSubgroup ϑ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup ϑ)]
    [CompactSpace (cartanFixedSubgroup ϑ)]
    (hK : ContMDiff 𝓘(ℝ, U) I ∞ (cartanFixedSubgroup θ).subtype)
    (hL : ContMDiff 𝓘(ℝ, V) J ∞ (cartanFixedSubgroup ϑ).subtype) :
    let KL := cartanFixedSubgroup (θ.prodCongr ϑ)
    let C := 𝓘(ℝ, U).prod 𝓘(ℝ, V)
    CompactSpace KL ∧ ∃ s : ChartedSpace (ModelProd U V) KL,
      letI := s
      LieGroup C ∞ KL ∧ ContMDiff C Iₚ ∞ KL.subtype := by
  intro KL C
  change CompactSpace (cartanFixedSubgroup (θ.prodCongr ϑ)) ∧
    ∃ s : ChartedSpace (ModelProd U V) (cartanFixedSubgroup (θ.prodCongr ϑ)),
      letI := s
      LieGroup C ∞ (cartanFixedSubgroup (θ.prodCongr ϑ)) ∧
        ContMDiff C Iₚ ∞ (cartanFixedSubgroup (θ.prodCongr ϑ)).subtype
  rw [cartanFixedSubgroup_prodCongr]
  let K := cartanFixedSubgroup θ
  let L := cartanFixedSubgroup ϑ
  obtain ⟨hc, s, hlie, hs, _⟩ := exists_productCompactLieStructure 𝓘(ℝ, U) 𝓘(ℝ, V) K L
  letI := s
  letI := hlie
  refine ⟨hc, s, hlie, ?_⟩
  exact ((hK.comp contMDiff_fst).prodMk (hL.comp contMDiff_snd)).comp hs

variable [T2Space G] [T2Space H]

private theorem lieGroupExp_prod (v : 𝔭) :
    lieGroupExp («I» := Iₚ) v = (lieGroupExp («I» := I) v.1, lieGroupExp («I» := J) v.2) := by
  apply Prod.ext
  · have h := lieGroupExp_naturality («I» := Iₚ) («J» := I)
      (MonoidHom.fst G H) contMDiff_fst v
    change (lieGroupExp («I» := Iₚ) v).1 =
      lieGroupExp («I» := I) (productSourceLieHom («I» := I) («J» := J) v) at h
    simpa only [productSourceLieHom_apply] using h
  · have h := lieGroupExp_naturality («I» := Iₚ) («J» := J)
      (MonoidHom.snd G H) contMDiff_snd v
    change (lieGroupExp («I» := Iₚ) v).2 =
      lieGroupExp («I» := J) (productTargetLieHom («I» := I) («J» := J) v) at h
    simpa only [productTargetLieHom_apply] using h

/-- Centralizing the product Cartan exponential subgroup is equivalent
to centralizing its factor exponential subgroups.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem centralizer_exponentialSubgroup_prod (a : Submodule ℝ 𝔤) (b : Submodule ℝ 𝔥) :
    let e : 𝔭 ≃ₗ⁅ℝ⁆ (𝔤 × 𝔥) := groupLieAlgebraProdEquiv
    Subgroup.centralizer (exponentialSubgroup (M := Iₚ) ((a.prod b).comap e.toLinearMap) :
      Set (G × H)) =
    (Subgroup.centralizer (exponentialSubgroup (M := I) a : Set G)).prod
      (Subgroup.centralizer (exponentialSubgroup (M := J) b : Set H)) := by
  intro e
  let X := (lieGroupExp («I» := I)) '' (a : Set 𝔤)
  let Y := (lieGroupExp («I» := J)) '' (b : Set 𝔥)
  have he (v : 𝔭) : v ∈ (a.prod b).comap e.toLinearMap ↔ v.1 ∈ a ∧ v.2 ∈ b := by
    change e v ∈ a.prod b ↔ _
    rw [show e v = (v.1, v.2) from groupLieAlgebraProdEquiv_apply v]
    rfl
  have hset : (lieGroupExp («I» := Iₚ)) '' (((a.prod b).comap e.toLinearMap) : Set 𝔭) =
      X ×ˢ Y := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hv₁, hv₂⟩ := (he v).mp hv
      rw [lieGroupExp_prod]
      exact ⟨⟨v.1, hv₁, rfl⟩, ⟨v.2, hv₂, rfl⟩⟩
    · rintro ⟨⟨v, hv, h₁⟩, ⟨w, hw, h₂⟩⟩
      let u : 𝔭 := (v, w)
      refine ⟨u, (he u).mpr ⟨hv, hw⟩, ?_⟩
      rw [lieGroupExp_prod (E := E) (F := F) (G := G) (H := H)]
      exact Prod.ext h₁ h₂
  simp only [exponentialSubgroup, Subgroup.centralizer_closure, hset]
  exact SetLike.coe_injective (Set.centralizer_prod
    (show X.Nonempty from ⟨_, 0, a.zero_mem, rfl⟩)
    (show Y.Nonempty from ⟨_, 0, b.zero_mem, rfl⟩))

end Product

attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup

/-- The Lie bracket of the positive split central vector group vanishes.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem isLieAbelian_splitCenter (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative V)) := by
  let M := 𝓘(ℝ, V)
  constructor
  intro x y
  have h := homLieDifferential_map_lie («I» := M) («J» := M)
    (splitCenterInvolution V).toMonoidHom (contMDiff_splitCenterInvolution V) x y
  let d (z : GroupLieAlgebra M (Multiplicative V)) : GroupLieAlgebra M (Multiplicative V) :=
    mfderiv M M (fun a : Multiplicative V ↦ a⁻¹) 1 z
  change d ⁅x, y⁆ = ⁅d x, d y⁆ at h
  have hd (z : GroupLieAlgebra M (Multiplicative V)) : d z = -z :=
    GroupLieAlgebra.mfderiv_inv_one_apply z
  rw [hd, hd, hd, neg_lie, lie_neg, neg_neg] at h
  have htwo : (2 : ℝ) • ⁅x, y⁆ = 0 := by
    rw [two_smul]
    exact (congrArg (⁅x, y⁆ + ·) h.symm).trans (add_neg_cancel _)
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

end Langlands.RealCoveringGroups
