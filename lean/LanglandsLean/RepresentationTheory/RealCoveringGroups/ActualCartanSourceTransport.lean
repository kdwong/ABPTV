import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Transport from torus coordinates to the actual source Cartan

An injective actual torus inclusion identifies its real points with its ambient
range. Both full and compact images are unchanged by this identification.
Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
-/
noncomputable section
namespace Langlands.RealCoveringGroups

/-- Realize a torus map on the actual embedded Cartan, not an abstract copy. -/
def actualCartanSourceMap {H G K : Type*} [Group H] [Group G] [Group K]
    (j : H →* G) (hj : Function.Injective j) (f : H →* K) : j.range →* K :=
  f.comp (MonoidHom.ofInjective hj).symm.toMonoidHom

/-- Passing to the embedded source Cartan preserves the full image. -/
theorem actualCartanSourceMap_range {H G K : Type*} [Group H] [Group G] [Group K]
    (j : H →* G) (hj : Function.Injective j) (f : H →* K) :
    (actualCartanSourceMap j hj f).range = f.range := by
  let e := MonoidHom.ofInjective hj
  ext z
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e.symm x, hx⟩
  · rintro ⟨x, rfl⟩
    refine ⟨e x, ?_⟩
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]

/-- The actual compact subgroup inside the embedded Cartan has the same image
as its torus-coordinate subgroup. -/
theorem actualCartanSourceMap_compact_image
    {H G K : Type*} [Group H] [Group G] [Group K]
    (j : H →* G) (hj : Function.Injective j) (f : H →* K) (N : Subgroup H) :
    ((N.map j).subgroupOf j.range).map (actualCartanSourceMap j hj f) = N.map f := by
  let e := MonoidHom.ofInjective hj
  have hN : (N.map j).subgroupOf j.range = N.map e.toMonoidHom := by
    ext x
    constructor
    · intro hx
      change (x : G) ∈ N.map j at hx
      obtain ⟨y, hy, he⟩ := hx
      exact ⟨y, hy, Subtype.ext he⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [hN, Subgroup.map_map]
  congr 1
  ext x
  change f (e.symm (e x)) = f x
  rw [e.symm_apply_apply]

/-- The image equalities for a torus homomorphism hold inside the embedded
target Cartan after identifying each torus with its image. -/
theorem actualCartanSourceMap_images
    {H G H' G' : Type*} [Group H] [Group G] [Group H'] [Group G']
    (j : H →* G) (hj : Function.Injective j) (i : H' →* G') (f : H →* H')
    (N : Subgroup H) (ZA ZM : Subgroup G')
    (hA : (i.comp f).range = ZA) (hM : N.map (i.comp f) = ZM) :
    let Ψ := actualCartanSourceMap j hj (i.rangeRestrict.comp f)
    Ψ.range = ZA.subgroupOf i.range ∧
      ((N.map j).subgroupOf j.range).map Ψ = ZM.subgroupOf i.range := by
  let F := i.rangeRestrict.comp f
  have hF : i.range.subtype.comp F = i.comp f := rfl
  have hZA : ZA ≤ i.range := by
    rw [← hA]
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  have hZM : ZM ≤ i.range := by
    rw [← hM]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨f x, rfl⟩
  constructor
  · rw [actualCartanSourceMap_range j hj F]
    apply Subgroup.map_injective i.range.subtype_injective
    rw [MonoidHom.map_range, hF, hA, Subgroup.map_subgroupOf_eq_of_le hZA]
  · rw [actualCartanSourceMap_compact_image j hj F N]
    apply Subgroup.map_injective i.range.subtype_injective
    rw [Subgroup.map_map, hF, hM, Subgroup.map_subgroupOf_eq_of_le hZM]

end Langlands.RealCoveringGroups
