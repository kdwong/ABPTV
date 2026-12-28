import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactLieGroupImage

/-! # Spherical petite multiplicities after adjoining a split central factor -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false in
local notation "N[" A "," K "]" => ((K ⊓ Subgroup.normalizer (A : Set _)) : Subgroup _)
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])

set_option maxHeartbeats 3400000 in
private def SplitCenterPetiteComparison
    {Z G E X ι R U V : Type*} [CommGroup Z] [Group G]
    [TopologicalSpace Z] [T2Space Z] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
    [Fintype R] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V]
    (P : RootPairing R ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (A K : Subgroup G) [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
    (γ : ι → ℝ → K) (hγ₀ : ∀ i, γ i 0 = 1) (v : ι → N[A, K]) : Prop :=
    let A₁ := A.comap (MonoidHom.snd Z G)
    let K₁ := (⊥ : Subgroup Z).prod K
    let N₀ : Subgroup G := N[A, K]
    let N₁ : Subgroup (Z × G) := N[A₁, K₁]
    let γ₁ : ι → ℝ → K₁ := fun i t ↦ ⟨(1, (γ i t).val), Subgroup.one_mem _, (γ i t).property⟩
    let hγ₁ : ∀ i, γ₁ i (0 : ℝ) = (1 : K₁) := by
      intro i
      exact Subtype.ext (Prod.ext rfl (congrArg (fun k : K ↦ (k : G)) (hγ₀ i)))
    ∃ (hK₁ : CompactSpace K₁) (c : ChartedSpace X K₁),
      let := hK₁
      let := c
      ∃ hLie : LieGroup I ∞ K₁,
        let := hLie
        ∃ p : K₁ ≃* K,
          (∀ x, (p x).val = x.val.2) ∧ ContMDiff I I ∞ p ∧ ContMDiff I I ∞ p.symm ∧
          (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ₁ i)) ∧
          ∃ (q : (N₁ ⧸ A₁.subgroupOf N₁) ≃* (N₀ ⧸ A.subgroupOf N₀)) (v₁ : ι → N₁),
          (∀ i : ι, (v₁ i).val = (γ₁ i (Real.pi / 2)).val) ∧
          (∀ i : ι, q (QuotientGroup.mk' (A₁.subgroupOf N₁) (v₁ i)) =
            QuotientGroup.mk' (A.subgroupOf N₀) (v i)) ∧
          ∀ w : W[A, K] ≃* P.weylGroup,
            SphericalPetiteClassification (I := I) P b A₁ K₁
                (fun i ↦ rootCompactGenerator (I := I) (γ₁ i) (hγ₁ i)) (q.trans w) ↔
              SphericalPetiteClassification (I := I) P b A K
                (fun i ↦ rootCompactGenerator (I := I) (γ i) (hγ₀ i)) w

set_option maxHeartbeats 3400000 in
/-- Adjoining an abelian factor with its whole Cartan and trivial
compact subgroup preserves both spherical assertions and the
normalizer classes of the prescribed rotations.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_splitCenter_sphericalPetiteComparison
    {Z G E X ι R U V : Type*} [CommGroup Z] [Group G]
    [TopologicalSpace Z] [T2Space Z] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
    [Fintype R] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V]
    (P : RootPairing R ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (A K : Subgroup G) [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
    (γ : ι → ℝ → K) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hγ₀ : ∀ i, γ i 0 = 1)
    (v : ι → N[A, K]) (hv : ∀ i, (v i).val = (γ i (Real.pi / 2)).val) :
    SplitCenterPetiteComparison (Z := Z) (I := I) P b A K γ hγ₀ v := by
  unfold SplitCenterPetiteComparison
  intro A₁ K₁ N₀ N₁ γ₁ hγ₁
  let f := MonoidHom.snd Z G
  have hA : A ≤ f.range := fun x _ ↦ ⟨(1, x), rfl⟩
  have hz : f.ker ≤ Subgroup.center (Z × G) := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have h : x.2 = 1 := hx
    exact Prod.ext (mul_comm _ _) (by simp [h])
  let e : K ≃* K₁ :=
    { toFun := fun x ↦ ⟨(1, x.val), Subgroup.one_mem _, x.property⟩
      invFun := fun x ↦ ⟨x.val.2, x.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Prod.ext ((Subgroup.mem_bot.mp x.property.1).symm) rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
  have he : Continuous e := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  let hK₁ : CompactSpace K₁ := e.surjective.compactSpace he
  obtain ⟨c, hLie, hes, hei⟩ := exists_lieGroup_chartedSpace_of_compact_mulEquiv (I := I) e he
  let := hK₁
  let := c
  let := hLie
  let p := e.symm.toMonoidHom
  let de : K₁ ≃ₘ⟮I, I⟯ K := { e.symm.toEquiv with contMDiff_toFun := hei, contMDiff_invFun := hes }
  have hloc : IsLocalDiffeomorph I I ∞ p := de.isLocalDiffeomorph
  have hp (x : K₁) : (p x).val = f x.val := rfl
  have hm : K₁.map f = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy.2
    · intro hx
      exact ⟨(1, x), ⟨Subgroup.one_mem _, hx⟩, rfl⟩
  have hsm (i : ι) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ₁ i) := hes.comp (hγ i)
  let Z₁ i := rootCompactGenerator (I := I) (γ₁ i) (hγ₁ i)
  let Z₀ i := rootCompactGenerator (I := I) (γ i) (hγ₀ i)
  have hZ : (fun i ↦ LieGroups.homLieDifferential (I := I) (J := I) p (Z₁ i)) = Z₀ := by
    funext i
    exact (rootCompactGenerator_comp_monoidHom p hei (γ₁ i) (hsm i) (hγ₁ i)).symm
  obtain ⟨q, hq, hc⟩ := exists_sphericalPetiteClassification_iff_of_central_image_eq
    P b f A K₁ K hA hz hm p hp hloc Z₁
  have hn : Subgroup.normalizer (A₁ : Set (Z × G)) =
      (Subgroup.normalizer (A : Set G)).comap f :=
    (Subgroup.comap_normalizer_eq_of_le_range hA).symm
  let v₁ (i : ι) : N₁ :=
    ⟨(1, (v i).val), ⟨Subgroup.one_mem _, (v i).property.1⟩,
      hn.symm ▸ (show (1, (v i).val) ∈ (Subgroup.normalizer (A : Set G)).comap f from (v i).property.2)⟩
  refine ⟨hK₁, c, hLie, e.symm, fun _ ↦ rfl, hei, hes, hsm, q, v₁,
    fun i ↦ Prod.ext rfl (hv i), fun i ↦ hq (v₁ i) (v i) rfl, ?_⟩
  intro w
  have hh : q.symm.trans (q.trans w) = w := MulEquiv.ext fun x ↦ congrArg w (q.apply_symm_apply x)
  simpa only [hZ, hh] using hc (q.trans w)

end Langlands.RealCoveringGroups
