import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.GroupCentralCharacter
import RealCoveringGroup.Representations.Genuine

/-! # Central characters and the kernel of a double cover -/

namespace Langlands.RealCoveringGroups

variable {E V : Type*} [Group E] [AddCommGroup V] [Module ℂ V]

/-- The distinguished kernel element of a double cover belongs to the center. -/
theorem z_mem_center {G : Type*} [Group G]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) : C.z ∈ Subgroup.center E :=
  Subgroup.mem_center_iff.mpr fun g ↦ (C.z_central g).symm

/-- A central character taking the value `-1` on the distinguished kernel
element makes the representation genuine, in Ma's existing sense. -/
theorem is_genuine_of_has_central_character {G : Type*} [Group G]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) {ρ : Representation ℂ E V}
    {χ : Subgroup.center E →* ℂˣ} (hχ : HasCentralCharacter ρ χ)
    (hχz : (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1) : C.IsGenuine ρ := by
  intro v
  simpa [hχz] using hχ ⟨C.z, z_mem_center C⟩ v

end Langlands.RealCoveringGroups
