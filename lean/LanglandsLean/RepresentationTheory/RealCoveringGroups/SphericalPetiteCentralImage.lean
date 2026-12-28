import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerQuotientImage

/-! # Spherical petite types for compact images under central homomorphisms -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

section

open Representation

attribute [local instance 25] complexModuleReal complexModuleScalarTower

variable {G G' E H E' H' ι Rts X Y : Type*} [Group G] [Group G']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [Fintype Rts] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing Rts ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K : Subgroup G) (A' K' : Subgroup G')
  [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace K'] [ChartedSpace H' K'] [LieGroup J ∞ K'] [CompactSpace K']

local notation "M[" A "," K "]" => (A ⊓ K)
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _))
local notation "D[" A "," K "]" => Subgroup.subgroupOf A (N[A, K])
set_option quotPrecheck false in
local notation "W[" A "," K "]" => (↥(N[A, K]) ⧸ D[A, K])
local notation "iM[" A "," K "]" => Subgroup.inclusion (inf_le_right : M[A, K] ≤ K)
local notation "iN[" A "," K "]" => Subgroup.inclusion (inf_le_left : N[A, K] ≤ K)
local notation "tr[" A "," K "]" => Representation.trivial ℂ ↥(M[A, K]) ℂ
local notation "sph[" A "," K "," ρ "]" =>
  compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A surjective central local diffeomorphism with kernel in the Cartan
intersection preserves and reflects both spherical petite assertions.
The two Weyl identifications are related by the induced quotient isomorphism.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem sphericalPetiteClassification_iff_of_central_localDiffeomorph
    (p : K →* K') (hp : Function.Surjective p) (hd : IsLocalDiffeomorph I J ∞ p)
    (hc : p.ker ≤ Subgroup.center ↥K) (hk : p.ker ≤ (iM[A, K]).range)
    (m : ↥(M[A, K]) →* ↥(M[A', K'])) (hm : Function.Surjective m)
    (hM : ∀ x, p (iM[A, K] x) = iM[A', K'] (m x))
    (n : ↥(N[A, K]) →* ↥(N[A', K'])) (q : W[A, K] ≃* W[A', K'])
    (hN : ∀ x, p (iN[A, K] x) = iN[A', K'] (n x))
    (hW : ∀ x : ↥(N[A, K]), q (QuotientGroup.mk x) = QuotientGroup.mk (n x))
    (Z : ι → GroupLieAlgebra I K) (w : W[A, K] ≃* P.weylGroup) :
    let Z' := fun a ↦ LieGroups.homLieDifferential (I := I) (J := J) p (Z a)
    SphericalPetiteClassification P b A K Z w ↔
      SphericalPetiteClassification P b A' K' Z' (q.symm.trans w) := by
  intro Z'
  have pullback (τ : FDRep ℂ K') (ht : IsSmoothFiniteRepresentation (I := J) inferInstance τ.ρ)
      (hti : IsIrreducible τ.ρ) (hpet : compactTypeMk τ ht hti ∈ petiteCompactTypes A' K' Z' tr[A', K']) :
      ∃ (υ : FDRep ℂ K) (hu : IsSmoothFiniteRepresentation (I := I) inferInstance υ.ρ)
        (hui : IsIrreducible υ.ρ), compactTypeMk υ hu hui ∈ petiteCompactTypes A K Z tr[A, K] ∧
        Nonempty (Representation.Equiv ((sph[A', K', τ.ρ]).comp q.toMonoidHom) sph[A, K, υ.ρ]) := by
    let υ : FDRep ℂ K := FDRep.of (τ.ρ.comp p)
    have hu : IsSmoothFiniteRepresentation (I := I) inferInstance υ.ρ := ht.comp p hd.contMDiff
    have hui : IsIrreducible υ.ρ := (irreducible_comp_surjective_iff p hp τ.ρ).mpr hti
    have hmult := sphericalCompactMultiplicityEquiv_of_surjectiveCartan A K A' K'
      p m hm hM n q.toMonoidHom hN hW τ.ρ
    refine ⟨υ, hu, hui, ?_, ⟨hmult.symm⟩⟩
    obtain ⟨hlevel, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A' K' Z' tr[A', K']
      τ ht hti).mp hpet
    have hlevel' := (hasCompactTypeLevelAtMost_mk Z' 2 τ ht hti).mp hlevel
    obtain ⟨_, hlevelEq⟩ := exists_smooth_descend_level_iff_of_localDiffeomorph p hp hd
      (inferInstance : Module.Finite ℂ τ) τ.ρ hu Z 2
    let j' : IntertwiningMap tr[A, K] (υ.ρ.comp iM[A, K]) :=
      ⟨j.toLinearMap, fun x ↦ by
        change j.toLinearMap.comp 1 = (τ.ρ (p (iM[A, K] x))).comp j.toLinearMap
        rw [hM x]
        exact j.isIntertwining' (m x)⟩
    exact (compactTypeMk_mem_petiteCompactTypes_iff A K Z tr[A, K] υ hu hui).mpr
      ⟨(hasCompactTypeLevelAtMost_mk Z 2 υ hu hui).mpr (hlevelEq.mpr hlevel'), j', hj⟩
  have descend (υ : FDRep ℂ K) (hu : IsSmoothFiniteRepresentation (I := I) inferInstance υ.ρ)
      (hui : IsIrreducible υ.ρ) (hpet : compactTypeMk υ hu hui ∈ petiteCompactTypes A K Z tr[A, K]) :
      ∃ (τ : FDRep ℂ K') (ht : IsSmoothFiniteRepresentation (I := J) inferInstance τ.ρ)
        (hti : IsIrreducible τ.ρ), compactTypeMk τ ht hti ∈ petiteCompactTypes A' K' Z' tr[A', K'] ∧
        Nonempty (Representation.Equiv ((sph[A', K', τ.ρ]).comp q.toMonoidHom) sph[A, K, υ.ρ]) := by
    let : IsIrreducible υ.ρ := hui
    obtain ⟨hlevel, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z tr[A, K] υ hu hui).mp hpet
    have hlevel' := (hasCompactTypeLevelAtMost_mk Z 2 υ hu hui).mp hlevel
    have hv : j 1 ≠ 0 := fun hz ↦ one_ne_zero (hj (hz.trans (map_zero j).symm))
    have hfix (x : ↥(M[A, K])) : υ.ρ (iM[A, K] x) (j 1) = j 1 :=
      (j.isIntertwining _ _ x (1 : ℂ)).symm
    obtain ⟨σ, ht, hti, he, _, hlevelσ, ⟨hmult⟩⟩ :=
      exists_sphericalCompact_descend_of_central_localDiffeomorph A K A' K' p hp hd hc hk
        m hm hM n q hN hW (inferInstance : Module.Finite ℂ υ) υ.ρ hu Z 2 hlevel' (j 1) hv hfix
    let τ : FDRep ℂ K' := FDRep.of σ
    let j' : IntertwiningMap tr[A', K'] (σ.comp iM[A', K']) :=
      ⟨j.toLinearMap, fun y ↦ by
        obtain ⟨x, rfl⟩ := hm y
        change j.toLinearMap.comp 1 = (σ (iM[A', K'] (m x))).comp j.toLinearMap
        rw [← hM x, show σ (p (iM[A, K] x)) = υ.ρ (iM[A, K] x) from
          DFunLike.congr_fun he (iM[A, K] x)]
        exact j.isIntertwining' x⟩
    exact ⟨τ, ht, hti, (compactTypeMk_mem_petiteCompactTypes_iff A' K' Z' tr[A', K'] τ ht hti).mpr
      ⟨(hasCompactTypeLevelAtMost_mk Z' 2 τ ht hti).mpr hlevelσ, j', hj⟩, ⟨hmult.symm⟩⟩
  have reverseEquiv (τ : FDRep ℂ K') (υ : FDRep ℂ K)
      (e : Representation.Equiv ((sph[A', K', τ.ρ]).comp q.toMonoidHom) sph[A, K, υ.ρ]) :
      Representation.Equiv ((sph[A, K, υ.ρ]).comp q.symm.toMonoidHom) sph[A', K', τ.ρ] := by
    refine Representation.Equiv.mk e.symm.toLinearEquiv (fun x ↦ ?_)
    have hx := e.symm.isIntertwining' (q.symm x)
    change _ = ((sph[A', K', τ.ρ]) (q (q.symm x))).comp e.symm.toLinearEquiv.toLinearMap at hx
    rwa [q.apply_symm_apply] at hx
  constructor
  · intro h
    exact sphericalPetite_iff_and_individual_of_multiplicityEquivalences P b A' K' A K Z' Z
      q w h pullback descend
  · intro h
    have hq : q.symm.symm.trans (q.symm.trans w) = w :=
      MulEquiv.ext fun x ↦ congrArg w (q.symm_apply_apply x)
    rw [← hq]
    refine sphericalPetite_iff_and_individual_of_multiplicityEquivalences P b A K A' K' Z Z'
      q.symm (q.symm.trans w) h ?_ ?_
    · intro υ hu hui hpet
      obtain ⟨τ, ht, hti, hp, ⟨e⟩⟩ := descend υ hu hui hpet
      exact ⟨τ, ht, hti, hp, ⟨reverseEquiv τ υ e⟩⟩
    · intro τ ht hti hpet
      obtain ⟨υ, hu, hui, hp, ⟨e⟩⟩ := pullback τ ht hti hpet
      exact ⟨υ, hu, hui, hp, ⟨reverseEquiv τ υ e⟩⟩

end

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
