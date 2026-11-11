import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionComparison

/-!
# The trivial type under a surjective group homomorphism

The same original complex linear maps give the trivial-type intertwining
spaces before and after surjective restriction. For a fixed acting algebra,
the original submodules and quotients are unchanged. Their multiplicity-one
distinguished spherical property is therefore equivalent in both directions.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {Khat K W : Type*} [Group Khat] [Group K]
  [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- Surjective restriction identifies trivial-type intertwining spaces
through the same underlying original complex linear maps.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_linearEquiv_trivial_intertwiningMap_comp_of_surjective
    (π : Representation ℂ K W) (q : Khat →* K) (hq : Function.Surjective q) :
    ∃ e : (Representation.trivial ℂ K ℂ).IntertwiningMap π ≃ₗ[ℂ]
        (Representation.trivial ℂ Khat ℂ).IntertwiningMap (π.comp q),
      ∀ f z, e f z = f z := by
  let e : (Representation.trivial ℂ K ℂ).IntertwiningMap π ≃ₗ[ℂ]
      (Representation.trivial ℂ Khat ℂ).IntertwiningMap (π.comp q) := {
    toFun := fun f ↦ ⟨f.toLinearMap, fun k ↦ by
      apply LinearMap.ext
      intro z
      exact f.isIntertwining _ _ (q k) z⟩
    invFun := fun f ↦ ⟨f.toLinearMap, fun k ↦ by
      apply LinearMap.ext
      intro z
      obtain ⟨khat, rfl⟩ := hq k
      exact f.isIntertwining _ _ khat z⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact ⟨e, fun _ _ ↦ rfl⟩

section Distinguished

variable {A V : Type*} [Ring A] [Algebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]

local instance sphericalTypeSubmoduleAddCommGroup (P : Submodule A V) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) P

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- For the same original algebra and its original subquotients,
surjective restriction preserves the distinguished trivial-type property.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedTypeSubquotient_trivial_comp_iff_of_surjective
    (κ : K →* A) (q : Khat →* K) (hq : Function.Surjective q) :
    HasDistinguishedTypeSubquotient (V := V) κ (Representation.trivial ℂ K ℂ) ↔
      HasDistinguishedTypeSubquotient (V := V) (κ.comp q)
        (Representation.trivial ℂ Khat ℂ) := by
  constructor
  · rintro ⟨P, N, hP, hmult, huniq⟩
    obtain ⟨E, _⟩ := exists_linearEquiv_trivial_intertwiningMap_comp_of_surjective
      (algebraActionRepresentation κ (P ⧸ N)) q hq
    refine ⟨P, N, hP, E.finrank_eq.symm.trans hmult, ?_⟩
    intro S T hS f hf
    obtain ⟨E', _⟩ := exists_linearEquiv_trivial_intertwiningMap_comp_of_surjective
      (algebraActionRepresentation κ (S ⧸ T)) q hq
    have hf' : E'.symm f ≠ 0 := by
      intro hz
      apply hf
      calc
        f = E' (E'.symm f) := (E'.apply_symm_apply f).symm
        _ = E' 0 := congrArg E' hz
        _ = 0 := E'.map_zero
    exact huniq S T hS (E'.symm f) hf'
  · rintro ⟨P, N, hP, hmult, huniq⟩
    obtain ⟨E, _⟩ := exists_linearEquiv_trivial_intertwiningMap_comp_of_surjective
      (algebraActionRepresentation κ (P ⧸ N)) q hq
    refine ⟨P, N, hP, E.finrank_eq.trans hmult, ?_⟩
    intro S T hS f hf
    obtain ⟨E', _⟩ := exists_linearEquiv_trivial_intertwiningMap_comp_of_surjective
      (algebraActionRepresentation κ (S ⧸ T)) q hq
    have hf' : E' f ≠ 0 := by
      intro hz
      apply hf
      exact E'.injective (hz.trans E'.map_zero.symm)
    exact huniq S T hS (E' f) hf'

end Distinguished

end Langlands.RealCoveringGroups
