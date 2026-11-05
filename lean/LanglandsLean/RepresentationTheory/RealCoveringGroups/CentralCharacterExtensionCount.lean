import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Number of extensions of a central character

The home node is `unitary_shimura.central_character_extension_count`.
The fiber is formed using the ordinary restriction of characters.
-/

namespace Langlands.RealCoveringGroups

/-- A character trivial on a prescribed subgroup takes the value minus one
at an involution if and only if the subgroup omits that involution.

Blueprint: unitary_shimura.central_character_extension_count
-/
theorem exists_genuine_character_trivial_on_iff {Z : Type*} [CommGroup Z] [Finite Z]
    (L : Subgroup Z) (z : Z) (hz : z ^ 2 = 1) :
    (∃ ψ : Z →* ℂˣ, (ψ z : ℂ) = -1 ∧ ∀ l ∈ L, ψ l = 1) ↔ z ∉ L := by
  constructor
  · rintro ⟨ψ, hψ, hL⟩ hzL
    have h : (-1 : ℂ) = 1 := hψ.symm.trans (congrArg Units.val (hL z hzL))
    norm_num at h
  · intro hzL
    let p := QuotientGroup.mk' L
    have hp : p z ≠ 1 := fun h ↦ hzL ((QuotientGroup.eq_one_iff z).mp h)
    let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Z ⧸ L)) :=
      HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Z ⧸ L) ℂ hp
    let ψ := χ.comp p
    have hsq : (ψ z : ℂ) ^ 2 = 1 := by
      exact congrArg Units.val (show ψ z ^ 2 = 1 by rw [← map_pow, hz, map_one])
    have hne : (ψ z : ℂ) ≠ 1 := fun h ↦ hχ (Units.ext h)
    refine ⟨ψ, (sq_eq_one_iff.mp hsq).resolve_left hne, ?_⟩
    intro l hl
    change χ (p l) = 1
    rw [show p l = 1 from (QuotientGroup.eq_one_iff l).mpr hl, map_one]

/-- Every character of a subgroup of a finite abelian group has as many
extensions as the index of the subgroup.

Blueprint: unitary_shimura.central_character_extension_count
-/
theorem natCard_character_extensions {Z : Type*} [CommGroup Z] [Finite Z]
    (H : Subgroup Z) (χ : H →* ℂˣ) :
    Nat.card {ψ : Z →* ℂˣ // ψ.comp H.subtype = χ} = Nat.card (Z ⧸ H) := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent Z) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  have hsurj := MonoidHom.domRestrict_surjective (M := ℂ) H
  exact (Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hsurj χ)).trans
    (CommGroup.card_domRestrictHom_ker (M := ℂ) H)


open scoped IsMulCommutative in
/-- A prescribed genuine restriction of the central character determines
as many irreducible representation classes as the index of the subgroup
on which the restriction is prescribed.

Blueprint: unitary_shimura.central_character_extension_count
-/
theorem natCard_irreducible_classes_of_central_character_restriction
    {A D : Type*} [CommGroup A] [Group D] [Fintype D]
    (C : RealCoveringGroup.AlgebraicDoubleCover A D)
    (H : Subgroup (Subgroup.center D))
    (hz : (⟨C.z, z_mem_center C⟩ : Subgroup.center D) ∈ H)
    (χ : H →* ℂˣ) (hχ : (χ ⟨⟨C.z, z_mem_center C⟩, hz⟩ : ℂ) = -1)
    (P : CategoryTheory.ObjectProperty (FDRep ℂ D))
    (hP : ∀ π, P π ↔ Representation.IsIrreducible π.ρ ∧
      ∃ ψ : {ψ : Subgroup.center D →* ℂˣ // ψ.comp H.subtype = χ},
        HasCentralCharacter π.ρ ψ.1) :
    Nat.card (Quotient (CategoryTheory.isIsomorphicSetoid P.FullSubcategory)) =
      Nat.card ((Subgroup.center D) ⧸ H) := by
  have hS (ψ : Subgroup.center D →* ℂˣ) (hψ : ψ.comp H.subtype = χ) :
      (ψ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 := by
    have h := congrArg (fun η : H →* ℂˣ ↦ (η ⟨⟨C.z, z_mem_center C⟩, hz⟩ : ℂ)) hψ
    exact h.trans hχ
  let S : Set (Subgroup.center D →* ℂˣ) := {ψ | ψ.comp H.subtype = χ}
  have he : Nat.card (Quotient (CategoryTheory.isIsomorphicSetoid P.FullSubcategory)) =
      Nat.card S := Nat.card_congr (centralCharacterEquiv C P S hS hP)
  have hc : Nat.card S = Nat.card ((Subgroup.center D) ⧸ H) :=
    natCard_character_extensions (Z := Subgroup.center D) H χ
  exact he.trans hc


/-- Passing to the image of the center in the base preserves the index of any
subgroup containing the distinguished kernel element.

Blueprint: unitary_shimura.central_character_extension_count
-/
theorem index_map_center_projection {A D : Type*} [Group A] [Group D]
    (C : RealCoveringGroup.AlgebraicDoubleCover A D)
    (H : Subgroup (Subgroup.center D))
    (hz : (⟨C.z, z_mem_center C⟩ : Subgroup.center D) ∈ H) :
    (H.map (C.proj.subgroupMap (Subgroup.center D))).index = H.index := by
  apply H.index_map_eq (C.proj.subgroupMap_surjective (Subgroup.center D))
  intro x hx
  have hx' : C.proj (x : D) = 1 := congrArg Subtype.val hx
  rcases (C.kernel_iff (x : D)).mp hx' with h | h
  · have he : x = 1 := Subtype.ext h
    exact he ▸ H.one_mem
  · have he : x = ⟨C.z, z_mem_center C⟩ := Subtype.ext h
    exact he ▸ hz

end Langlands.RealCoveringGroups
