import RealCoveringGroup.Representations.Genuine
import Mathlib.RepresentationTheory.Character

/-!
# Characters of genuine representations

For a double cover of an abelian group, the character of a finite-dimensional
genuine complex representation vanishes outside the center.

## Knowledge base

The home node is `unitary_shimura.genuine_character_support`, in the topic
`RepresentationTheory.RealCoveringGroups`. Genuineness is Ma's existing
`RealCoveringGroup.AlgebraicDoubleCover.IsGenuine`.
-/

namespace Langlands.RealCoveringGroups

variable {G E V : Type*} [CommGroup G] [Group E]
variable (C : RealCoveringGroup.AlgebraicDoubleCover G E)
variable [AddCommGroup V] [Module ℂ V]

/-- A noncentral element is conjugate to its product with the nontrivial kernel element. -/
theorem exists_conjugate_eq_z_mul {g : E} (hg : g ∉ Subgroup.center E) :
    ∃ h : E, h * g * h⁻¹ = C.z * g := by
  simp only [Subgroup.mem_center_iff] at hg
  push Not at hg
  obtain ⟨h, hh⟩ := hg
  have hp : C.proj (h * g * h⁻¹) = C.proj g := by
    simp [mul_comm]
  rcases (C.same_fibre_iff (h * g * h⁻¹) g).mp hp with he | he
  · have hc := congrArg (fun x : E ↦ x * h) he
    simp only [mul_assoc, inv_mul_cancel, mul_one] at hc
    exact (hh hc).elim
  · exact ⟨h, he⟩

/-- The character of a genuine representation vanishes outside the center.
No finiteness assumption on the group and no irreducibility assumption are needed.

Blueprint: unitary_shimura.genuine_character_support
-/
theorem character_eq_zero_of_not_mem_center (ρ : Representation ℂ E V)
    [FiniteDimensional ℂ V]
    (hρ : C.IsGenuine ρ) {g : E} (hg : g ∉ Subgroup.center E) :
    ρ.character g = 0 := by
  obtain ⟨h, hh⟩ := exists_conjugate_eq_z_mul C hg
  have hz : ρ C.z = -1 := by
    ext v
    exact hρ v
  have hneg : ρ.character (C.z * g) = -ρ.character g := by
    simp [Representation.character, map_mul, hz]
  have hc := ρ.char_conj g h
  rw [hh, hneg] at hc
  linear_combination -(1 / 2 : ℂ) * hc

end Langlands.RealCoveringGroups
