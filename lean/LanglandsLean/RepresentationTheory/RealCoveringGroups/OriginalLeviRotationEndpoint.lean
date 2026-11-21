import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction

/-! # The compact Borel intersection and restricted root rotations -/

namespace Langlands.RealCoveringGroups

/-- The half-turn belongs to the Levi Borel, and each element of the Levi
compact Borel intersection conjugates the restricted rotation by the same
sign as its image in the ambient group.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem imaginaryLevi_rotation_endpoint_and_conjugation
    {G : Type*} [Group G] (B J K : Subgroup G)
    (r : ℝ → K) (rJ : ℝ → K.comap J.subtype)
    (hrJ : ∀ t, (((rJ t : J) : G)) = (r t : G))
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t))) :
    rJ Real.pi ∈ (B.comap J.subtype).comap (K.comap J.subtype).subtype ∧
    ∀ x : (B.comap J.subtype).comap (K.comap J.subtype).subtype,
      (∀ t : ℝ, rJ t * (x : K.comap J.subtype) = (x : K.comap J.subtype) * rJ t) ∨
      (∀ t : ℝ, rJ t * (x : K.comap J.subtype) = (x : K.comap J.subtype) * rJ (-t)) := by
  constructor
  · change ((rJ Real.pi : J) : G) ∈ B
    rw [hrJ]
    exact hpi
  · intro x
    let y : B.comap K.subtype :=
      ⟨⟨(((x : K.comap J.subtype) : J) : G), (x : K.comap J.subtype).property⟩, x.property⟩
    rcases hconj y with h | h
    · left
      intro t
      apply Subtype.ext
      apply Subtype.ext
      change ((rJ t : J) : G) * (((x : K.comap J.subtype) : J) : G) =
        (((x : K.comap J.subtype) : J) : G) * ((rJ t : J) : G)
      rw [hrJ]
      exact congrArg Subtype.val (h t)
    · right
      intro t
      apply Subtype.ext
      apply Subtype.ext
      change ((rJ t : J) : G) * (((x : K.comap J.subtype) : J) : G) =
        (((x : K.comap J.subtype) : J) : G) * ((rJ (-t) : J) : G)
      rw [hrJ, hrJ]
      exact congrArg Subtype.val (h t)

end Langlands.RealCoveringGroups
