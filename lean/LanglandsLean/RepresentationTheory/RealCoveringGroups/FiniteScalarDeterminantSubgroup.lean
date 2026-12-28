import Mathlib.LinearAlgebra.Determinant
import Mathlib.RepresentationTheory.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.CentralCharacterExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCharacter

/-!
# Finiteness of scalar actions with determinant one

A jointly faithful finite family identifies the original subgroup with
a subset of a finite product of roots of unity. No assertion about the
size of the entire ambient centre is used.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A subgroup with jointly faithful scalar determinant-one actions on
a finite family of nonzero finite-dimensional complex spaces is finite.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_subgroup_of_scalar_actions_and_det_eq_one
    {G ι : Type*} [Group G] [Finite ι]
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)] [∀ i, Nontrivial (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) (S : Subgroup G)
    (hfaith : Function.Injective (fun x : S ↦ fun i ↦ ρ i (x : G)))
    (hscalar : ∀ (x : S) i, ∃ z : ℂ, ρ i (x : G) = z • (1 : Module.End ℂ (W i)))
    (hdet : ∀ (x : S) i, LinearMap.det (ρ i (x : G)) = 1) : Finite S := by
  classical
  let n (i : ι) := Module.finrank ℂ (W i)
  have hn (i : ι) : 0 < n i := Module.finrank_pos
  let z (x : S) (i : ι) := Classical.choose (hscalar x i)
  have hz (x : S) (i : ι) : ρ i (x : G) = z x i • (1 : Module.End ℂ (W i)) :=
    Classical.choose_spec (hscalar x i)
  have hpow (x : S) (i : ι) : z x i ^ n i = 1 := by
    have hd := hdet x i
    rw [hz, LinearMap.det_smul] at hd
    simpa only [map_one, mul_one] using hd
  have hne (x : S) (i : ι) : z x i ≠ 0 := by
    intro hzero
    have hp := hpow x i
    rw [hzero, zero_pow (Nat.ne_of_gt (hn i))] at hp
    exact zero_ne_one hp
  let (i : ι) : NeZero (n i) := ⟨Nat.ne_of_gt (hn i)⟩
  let f (x : S) : ∀ i, rootsOfUnity (n i) ℂ := fun i ↦
    ⟨Units.mk0 (z x i) (hne x i), (mem_rootsOfUnity' _ _).mpr (hpow x i)⟩
  apply Finite.of_injective f
  intro x y hxy
  apply hfaith
  funext i
  have hzi : z x i = z y i :=
    congrArg (fun u : rootsOfUnity (n i) ℂ ↦ ((u : ℂˣ) : ℂ)) (congrFun hxy i)
  change ρ i (x : G) = ρ i (y : G)
  rw [hz x i, hz y i, hzi]

/-- On the original irreducible summands, centrality gives the scalar
actions by the existing central-character theorem. Determinant one and
joint faithfulness therefore imply finiteness of the central subgroup.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_central_subgroup_of_irreducible_det_eq_one
    {G ι : Type*} [Group G] [Finite ι]
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)] [∀ i, Nontrivial (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, Representation.IsIrreducible (ρ i)]
    (S : Subgroup G) (hS : S ≤ Subgroup.center G)
    (hfaith : Function.Injective (fun x : S ↦ fun i ↦ ρ i (x : G)))
    (hdet : ∀ (x : S) i, LinearMap.det (ρ i (x : G)) = 1) : Finite S := by
  apply finite_subgroup_of_scalar_actions_and_det_eq_one W ρ S hfaith _ hdet
  intro x i
  obtain ⟨χ, hχ⟩ := exists_has_central_character_of_irreducible (ρ i)
  let z : Subgroup.center G := ⟨(x : G), hS x.property⟩
  refine ⟨(χ z : ℂ), ?_⟩
  ext v
  simpa only [LinearMap.smul_apply, Module.End.one_apply] using hχ z v

end Langlands.RealCoveringGroups
