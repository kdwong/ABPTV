import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import Mathlib.Topology.Covering.Quotient
import LieGroups.HomomorphismUniqueness
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Compact projections with matching Cartan inverse images

Home node: unitary_shimura.spherical_central_quotient.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

open LieGroups

set_option backward.isDefEq.respectTransparency false in
/-- A smooth homomorphism with injective differential out of a connected
finite-dimensional real Lie group has central kernel.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem ker_le_center_of_injective_homLieDifferential
    {E F M N G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace M] [TopologicalSpace N] {I : ModelWithCorners ℝ E M}
    {J : ModelWithCorners ℝ F N}
    [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G] [ConnectedSpace G]
    [Group H] [TopologicalSpace H] [ChartedSpace N H] [LieGroup J ∞ H]
    (f : G →* H) (hf : ContMDiff I J ∞ f)
    (hd : Function.Injective (homLieDifferential (I := I) (J := J) f)) :
    f.ker ≤ Subgroup.center G := by
  intro x hx
  let c := (MulAut.conj x).toMonoidHom
  have hc : ContMDiff I I ∞ c := contMDiff_conjugation x
  have hdiff : homLieDifferential (I := I) (J := I) c =
      homLieDifferential (I := I) (J := I) (MonoidHom.id G) := by
    apply ContinuousLinearMap.ext
    intro X
    have h := homLieDifferential_adjoint f hf x X
    rw [show f x = 1 from hx, lieAdjoint_one, ContinuousLinearMap.id_apply] at h
    have hfix := hd h
    change lieAdjoint (I := I) x X = mfderiv I I (id : G → G) (1 : G) X
    rw [mfderiv_id]
    exact hfix
  have he := hom_eq_of_homLieDifferential_eq c (MonoidHom.id G) hc contMDiff_id hdiff
  rw [Subgroup.mem_center_iff]
  intro y
  have hy := DFunLike.congr_fun he y
  change x * y * x⁻¹ = y at hy
  exact (mul_inv_eq_iff_eq_mul.mp hy).symm

set_option backward.isDefEq.respectTransparency false in
/-- The intersection with a clopen ambient subgroup carries the restricted
compact Lie structure, expressed as a subgroup of that ambient subgroup.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_compactLieStructure_comap_subtype_of_clopen
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K C : Subgroup G) (hC : IsClopen (C : Set G))
    [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K] [CompactSpace K] :
    let K₀ := K.comap C.subtype
    CompactSpace K₀ ∧ ∃ c : ChartedSpace V K₀,
      let := c
      LieGroup 𝓘(ℝ, V) ∞ K₀ := by
  intro K₀
  let L := C.comap K.subtype
  have hL : IsClopen (L : Set K) := hC.preimage continuous_subtype_val
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL.1.isCompact
  let : Fact (IsOpen (L : Set K)) := ⟨hL.2⟩
  let := openSubgroupChartedSpace (H := V) L
  let := openSubgroupLieGroup (𝓘(ℝ, V)) L
  let j : L →* C := (K.subtype.comp L.subtype).codRestrict C fun x ↦ x.property
  have hcomp : IsEmbedding ((C.subtype : C → G) ∘ (j : L → C)) := by
    change IsEmbedding ((K.subtype : K → G) ∘ (L.subtype : L → K))
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp hcomp
  have heq : j.range = K₀ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.val.property
    · intro hx
      exact ⟨⟨⟨x.val, hx⟩, x.property⟩, Subtype.ext rfl⟩
  have hc : CompactSpace j.range := isCompact_iff_compactSpace.mp (isCompact_range hj.continuous)
  rw [← heq]
  exact ⟨hc, embeddedImageChartedSpace j hj, embeddedImage_lieGroup j hj⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite covering of the original group and a continuous matrix-side
homomorphism with the same Cartan inverse image give local diffeomorphisms
on the inverse image of the original compact subgroup and its image.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_compactComparison_lieStructure
    {E G H V W : Type*} [Group E] [Group G] [Group H]
    [TopologicalSpace E] [T2Space E] [IsTopologicalGroup E] [TopologicalSpace G]
    [TopologicalSpace H] [T2Space H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (p : E →* G) (hp : IsCoveringMap p) (hps : Function.Surjective p) [Finite p.ker]
    (F : E →* H) (hF : Continuous F) (A K : Subgroup G) (B : Subgroup H)
    (hAB : A.comap p = B.comap F) [Finite ↥(A ⊓ K)]
    [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K] [CompactSpace K]
    [ChartedSpace W ↥((K.comap p).map F)] [LieGroup 𝓘(ℝ, W) ∞ ↥((K.comap p).map F)] :
    let L := K.comap p
    CompactSpace L ∧ ∃ c : ChartedSpace V L,
      let := c
      LieGroup 𝓘(ℝ, V) ∞ L ∧
        IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (p.subgroupComap K) ∧
        IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ (F.subgroupMap L) := by
  intro L
  let : CompactSpace L := compactSpace_comap_of_covering_finite_ker p hps hp K
  let q₀ := p.subgroupComap K
  have hq₀ : IsCoveringMap q₀ := hp.restrictPreimage (K : Set G)
  let c := localHomeomorphPullbackChartedSpace (V := V) hq₀.isLocalHomeomorph
  let := c
  let : LieGroup 𝓘(ℝ, V) ∞ L := localHomeomorphPullback_lieGroup q₀ hq₀.isLocalHomeomorph
  refine ⟨inferInstance, c, inferInstance, localHomeomorphPullback_isLocalDiffeomorph
    hq₀.isLocalHomeomorph, ?_⟩
  let q := F.subgroupMap L
  have hq : Continuous q := (hF.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective q := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let : Finite ↥((A ⊓ K).comap p) := finite_comap_of_finite_ker p (A ⊓ K)
  let i (x : q.ker) : (A ⊓ K).comap p := ⟨x.val.val, by
    have hx : F x.val.val = 1 := congrArg Subtype.val (show q x.val = 1 from x.property)
    have hxA : x.val.val ∈ A.comap p := by
      rw [hAB, Subgroup.mem_comap, hx]
      exact B.one_mem
    exact ⟨hxA, x.val.property⟩⟩
  let : Finite q.ker := Finite.of_injective i fun x y he ↦ by
    have hv := congrArg (fun z : (A ⊓ K).comap p ↦ z.val) he
    exact Subtype.ext (Subtype.ext hv)
  have hquot : IsQuotientMap q := .of_surjective_continuous hsurj hq
  have hcov : IsCoveringMap q :=
    (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom (Set.toFinite _).isDiscrete).isCoveringMap
  exact isLocalDiffeomorph_of_finite_ker q
    (TauCeti.Lie.contMDiff_of_continuous_monoidHom q hq) hcov

/-- The charted compact comparison with the matrix image supplied as
a subgroup, together with its induced homomorphism.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_compactComparison_lieStructure_of_image_eq
    {E G H V W : Type*} [Group E] [Group G] [Group H]
    [TopologicalSpace E] [T2Space E] [IsTopologicalGroup E] [TopologicalSpace G]
    [TopologicalSpace H] [T2Space H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (p : E →* G) (hp : IsCoveringMap p) (hps : Function.Surjective p) [Finite p.ker]
    (F : E →* H) (hF : Continuous F) (A K : Subgroup G) (B M : Subgroup H)
    (hAB : A.comap p = B.comap F) (hM : (K.comap p).map F = M) [Finite ↥(A ⊓ K)]
    [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K] [CompactSpace K]
    [ChartedSpace W M] [LieGroup 𝓘(ℝ, W) ∞ M]
    (q : K.comap p →* M) (hq : ∀ x, (q x).val = F x.val) :
    let L := K.comap p
    CompactSpace L ∧ ∃ c : ChartedSpace V L,
      let := c
      LieGroup 𝓘(ℝ, V) ∞ L ∧
        IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (p.subgroupComap K) ∧
        IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ q := by
  subst M
  have he : q = F.subgroupMap (K.comap p) := MonoidHom.ext fun x ↦ Subtype.ext (hq x)
  subst q
  exact exists_compactComparison_lieStructure p hp hps F hF A K B hAB

end Langlands.RealCoveringGroups
