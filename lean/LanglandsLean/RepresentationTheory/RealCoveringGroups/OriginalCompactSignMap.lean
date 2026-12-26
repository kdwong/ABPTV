import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusCompactCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootCommutatorNormalizedForm

/-!
# The original compact sign map from endpoint generation

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
The image of the actual lattice sign map is identified with the original
compact Cartan by generation of the prescribed lifted endpoints. No
square-one characterization or assumed compact-torus equivalence is used.
`Multiplicative` writes addition of the existing coroot lattice multiplicatively.
-/

noncomputable section
namespace Langlands.RealCoveringGroups

/-- A lattice map whose generating values project a generating family in the
covering compact Cartan has exactly the original compact Cartan as its image. -/
theorem range_latticeSignMap_eq_of_endpoint_generation
    {L G E I : Type*} [AddCommGroup L] [Group G] [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (M : Subgroup G)
    (q : Multiplicative L →* G) (l : I → L)
    (hl : AddSubgroup.closure (Set.range l) = ⊤)
    (m : I → C.preimage M) (hm : Subgroup.closure (Set.range m) = ⊤)
    (hproj : ∀ i, q (Multiplicative.ofAdd (l i)) = C.proj (m i : E)) :
    q.range = M := by
  apply le_antisymm
  · let A : AddSubgroup L := M.toAddSubgroup.comap q.toAdditiveRight
    have hle : AddSubgroup.closure (Set.range l) ≤ A := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      change q (Multiplicative.ofAdd (l i)) ∈ M
      rw [hproj]
      exact (m i).property
    rw [hl] at hle
    rintro y ⟨x, rfl⟩
    exact hle (show x.toAdd ∈ (⊤ : AddSubgroup L) from trivial)
  · let p : C.preimage M →* G := C.proj.comp (C.preimage M).subtype
    have hle : Subgroup.closure (Set.range m) ≤ q.range.comap p := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨Multiplicative.ofAdd (l i), hproj i⟩
    rw [hm] at hle
    intro y hy
    obtain ⟨z, hz⟩ := C.surjective y
    let z' : C.preimage M := ⟨z, by change C.proj z ∈ M; rw [hz]; exact hy⟩
    have h := hle (show z' ∈ (⊤ : Subgroup (C.preimage M)) from trivial)
    change C.proj z ∈ q.range at h
    rwa [hz] at h

/-- Codomain restriction of the actual lattice map to the compact Cartan is
surjective as a consequence of endpoint generation. -/
theorem exists_surjective_latticeSignMap_of_endpoint_generation
    {L G E I : Type*} [AddCommGroup L] [Group G] [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (M : Subgroup G)
    (q : Multiplicative L →* G) (l : I → L)
    (hl : AddSubgroup.closure (Set.range l) = ⊤)
    (m : I → C.preimage M) (hm : Subgroup.closure (Set.range m) = ⊤)
    (hproj : ∀ i, q (Multiplicative.ofAdd (l i)) = C.proj (m i : E)) :
    ∃ qM : Multiplicative L →* M,
      (∀ x, (qM x : G) = q x) ∧ Function.Surjective qM := by
  have hr := range_latticeSignMap_eq_of_endpoint_generation C M q l hl m hm hproj
  let qM := q.codRestrict M (fun x ↦ hr ▸ (show q x ∈ q.range from ⟨x, rfl⟩))
  refine ⟨qM, fun _ ↦ rfl, ?_⟩
  intro y
  have hy : (y : G) ∈ q.range := hr.symm ▸ y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

end Langlands.RealCoveringGroups
