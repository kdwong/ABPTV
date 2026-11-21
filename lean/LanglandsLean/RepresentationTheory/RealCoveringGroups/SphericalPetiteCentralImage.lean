import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotientImage

/-! # Spherical petite types for compact images under central homomorphisms -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {G G' E H E' H' ι Rts X Y : Type*} [Group G] [Group G']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [Fintype Rts] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing Rts ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A central homomorphism whose compact restriction is a local
diffeomorphism preserves the spherical petite classification for the
inverse image of the target Cartan. Its quotient isomorphism sends
each normalizer class to the class of its image.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_sphericalPetiteClassification_iff_of_central_image
    (f : G →* G') (A : Subgroup G') (L : Subgroup G) (hA : A ≤ f.range)
    (hc : f.ker ≤ Subgroup.center G)
    [TopologicalSpace L] [ChartedSpace H L] [LieGroup I ∞ L] [CompactSpace L]
    [TopologicalSpace ↥(L.map f)] [ChartedSpace H' ↥(L.map f)]
    [LieGroup J ∞ ↥(L.map f)] [CompactSpace ↥(L.map f)]
    (hd : IsLocalDiffeomorph I J ∞ (f.subgroupMap L))
    (Z : ι → GroupLieAlgebra I L) :
    let B := A.comap f
    let K := L.map f
    let N := L ⊓ Subgroup.normalizer (B : Set G)
    let N' := K ⊓ Subgroup.normalizer (A : Set G')
    let Z' := fun a ↦ LieGroups.homLieDifferential (I := I) (J := J) (f.subgroupMap L) (Z a)
    ∃ q : (↥N ⧸ B.subgroupOf N) ≃* (↥N' ⧸ A.subgroupOf N'),
      (∀ (x : N) (y : N'), f x.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
      ∀ w : (↥N ⧸ B.subgroupOf N) ≃* P.weylGroup,
        SphericalPetiteClassification P b B L Z w ↔
          SphericalPetiteClassification P b A K Z' (q.symm.trans w) := by
  intro B K N N' Z'
  let p := f.subgroupMap L
  have hp : Function.Surjective p := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have h1 (x : L) (hx : x ∈ p.ker) : f x.val = 1 :=
    congrArg (fun y : K ↦ y.val) (show p x = 1 from hx)
  have hcentral : p.ker ≤ Subgroup.center L := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext ((Subgroup.mem_center_iff.mp (hc (h1 x hx))) y.val)
  have hker : p.ker ≤ (Subgroup.inclusion (inf_le_right : B ⊓ L ≤ L)).range := by
    intro x hx
    have hxB : x.val ∈ B := by
      change f x.val ∈ A
      rw [h1 x hx]
      exact A.one_mem
    exact ⟨⟨x.val, hxB, x.property⟩, rfl⟩
  have hn : Subgroup.normalizer (B : Set G) = (Subgroup.normalizer (A : Set G')).comap f :=
    (Subgroup.comap_normalizer_eq_of_le_range hA).symm
  obtain ⟨q, hq⟩ := exists_normalizerQuotientEquiv_map_of_comap f A L hn
  let n : N →* N' := (f.comp N.subtype).codRestrict N' (fun x ↦
    ⟨⟨x.val, x.property.1, rfl⟩, show x.val ∈ (Subgroup.normalizer (A : Set G')).comap f from
      hn ▸ x.property.2⟩)
  let m : ↥(B ⊓ L) →* ↥(A ⊓ K) := (f.comp (B ⊓ L).subtype).codRestrict (A ⊓ K)
    (fun x ↦ ⟨x.property.1, x.val, x.property.2, rfl⟩)
  have hm : Function.Surjective m := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.property.2
    have hxB : x ∈ B := by
      change f x ∈ A
      rw [hxy]
      exact y.property.1
    exact ⟨⟨x, hxB, hx⟩, Subtype.ext hxy⟩
  refine ⟨q, hq, fun w ↦ ?_⟩
  exact sphericalPetiteClassification_iff_of_central_localDiffeomorph P b B L A K p hp hd
    hcentral hker m hm (fun _ ↦ rfl) n q (fun _ ↦ rfl) (fun x ↦ hq x (n x) rfl) Z w

/-- The comparison along a central image for a specified target subgroup. -/
theorem exists_sphericalPetiteClassification_iff_of_central_image_eq
    (f : G →* G') (A : Subgroup G') (L : Subgroup G) (K : Subgroup G')
    (hA : A ≤ f.range) (hc : f.ker ≤ Subgroup.center G) (hK : L.map f = K)
    [TopologicalSpace L] [ChartedSpace H L] [LieGroup I ∞ L] [CompactSpace L]
    [TopologicalSpace K] [ChartedSpace H' K] [LieGroup J ∞ K] [CompactSpace K]
    (p : L →* K) (hp : ∀ x : L, (p x).val = f x.val)
    (hd : IsLocalDiffeomorph I J ∞ p) (Z : ι → GroupLieAlgebra I L) :
    let B := A.comap f
    let N := L ⊓ Subgroup.normalizer (B : Set G)
    let N' := K ⊓ Subgroup.normalizer (A : Set G')
    let Z' := fun a ↦ LieGroups.homLieDifferential (I := I) (J := J) p (Z a)
    ∃ q : (↥N ⧸ B.subgroupOf N) ≃* (↥N' ⧸ A.subgroupOf N'),
      (∀ (x : N) (y : N'), f x.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
      ∀ w : (↥N ⧸ B.subgroupOf N) ≃* P.weylGroup,
        SphericalPetiteClassification P b B L Z w ↔
          SphericalPetiteClassification P b A K Z' (q.symm.trans w) := by
  subst K
  have he : p = f.subgroupMap L := MonoidHom.ext fun x ↦ Subtype.ext (hp x)
  subst p
  exact exists_sphericalPetiteClassification_iff_of_central_image P b f A L hA hc hd Z

set_option backward.isDefEq.respectTransparency false in
/-- Two central images of the same compact subgroup have equivalent
spherical petite classifications when the Cartan inverse images coincide
and both compact projections are local diffeomorphisms. The comparison
identifies the two image classes of each common normalizer representative.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_sphericalPetiteClassification_iff_of_common_central_cover
    {G'' E'' H'' : Type*} [Group G''] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''}
    (f : G →* G') (g : G →* G'') (A : Subgroup G') (A' : Subgroup G'')
    (hA : A ≤ f.range) (hA' : A' ≤ g.range) (hB : A.comap f = A'.comap g)
    (hf : f.ker ≤ Subgroup.center G) (hg : g.ker ≤ Subgroup.center G)
    (L : Subgroup G) (K : Subgroup G') (K' : Subgroup G'')
    (hK : L.map f = K) (hK' : L.map g = K')
    [TopologicalSpace L] [ChartedSpace H L] [LieGroup I ∞ L] [CompactSpace L]
    [TopologicalSpace K] [ChartedSpace H' K] [LieGroup J ∞ K] [CompactSpace K]
    [TopologicalSpace K'] [ChartedSpace H'' K'] [LieGroup J' ∞ K'] [CompactSpace K']
    (p : L →* K) (hp : ∀ x : L, (p x).val = f x.val) (hd : IsLocalDiffeomorph I J ∞ p)
    (p' : L →* K') (hp' : ∀ x : L, (p' x).val = g x.val) (hd' : IsLocalDiffeomorph I J' ∞ p')
    (Z : ι → GroupLieAlgebra I L) :
    let B := A.comap f
    let N := L ⊓ Subgroup.normalizer (B : Set G)
    let N₁ := K ⊓ Subgroup.normalizer (A : Set G')
    let N₂ := K' ⊓ Subgroup.normalizer (A' : Set G'')
    let Z₁ := fun a ↦ LieGroups.homLieDifferential (I := I) (J := J) p (Z a)
    let Z₂ := fun a ↦ LieGroups.homLieDifferential (I := I) (J := J') p' (Z a)
    ∃ q : (↥N₁ ⧸ A.subgroupOf N₁) ≃* (↥N₂ ⧸ A'.subgroupOf N₂),
      (∀ (z : N) (x : N₁) (y : N₂), f z.val = x.val → g z.val = y.val →
        q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
      ∀ w : (↥N₂ ⧸ A'.subgroupOf N₂) ≃* P.weylGroup,
        SphericalPetiteClassification P b A K Z₁ (q.trans w) ↔
          SphericalPetiteClassification P b A' K' Z₂ w := by
  intro B N N₁ N₂ Z₁ Z₂
  obtain ⟨q₁, hq₁, h₁⟩ :=
    exists_sphericalPetiteClassification_iff_of_central_image_eq P b f A L K hA hf hK p hp hd Z
  have hright :=
    exists_sphericalPetiteClassification_iff_of_central_image_eq P b g A' L K' hA' hg hK' p' hp' hd' Z
  dsimp only at hright
  rw [← hB] at hright
  obtain ⟨q₂, hq₂, h₂⟩ := hright
  refine ⟨q₁.symm.trans q₂, ?_, fun w ↦ ?_⟩
  · intro z x y hx hy
    rw [MulEquiv.trans_apply, ← hq₁ z x hx, q₁.symm_apply_apply]
    exact hq₂ z y hy
  · have he : q₂.symm.trans (q₂.trans w) = w :=
      MulEquiv.ext fun y ↦ congrArg w (q₂.apply_symm_apply y)
    have hleft : (q₁.symm.trans q₂).trans w = q₁.symm.trans (q₂.trans w) := rfl
    have hright := h₂ (q₂.trans w)
    rw [he] at hright
    rw [hleft]
    exact (h₁ (q₂.trans w)).symm.trans hright

end Langlands.RealCoveringGroups
