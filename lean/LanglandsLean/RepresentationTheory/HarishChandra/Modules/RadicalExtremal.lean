import LanglandsLean.RepresentationTheory.HarishChandra.Modules.RadicalSocle

/-! # The extremal submodules in the case of a simple head or socle -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.GK

universe u
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{u} P)

/-- A greatest proper submodule equals the radical.

Blueprint: harish_chandra.radical_extremal
-/
theorem radical_eq (B : Subrepresentation X.obj.ρ)
    (h : IsGreatest {C : Subrepresentation X.obj.ρ | C ≠ ⊤} B) : X.radical = B := by
  have hb : IsCoatom B := ⟨h.1,fun C hc ↦
    by_contradiction fun he ↦ hc.not_ge (h.2 (show C ≠ ⊤ from he))⟩
  apply Subrepresentation.toSubmodule_injective
  change (⨅ C : {C : Subrepresentation X.obj.ρ // IsCoatom C}, C.val.toSubmodule) =
    B.toSubmodule
  refine le_antisymm (iInf_le
    (fun C : {C : Subrepresentation X.obj.ρ // IsCoatom C} ↦ C.val.toSubmodule) ⟨B,hb⟩) (le_iInf fun C ↦ ?_)
  have he : C.val = B := (h.2 C.property.1).eq_or_lt.resolve_right fun hl ↦
    h.1 (C.property.2 _ hl)
  rw [he]

/-- A least nonzero submodule equals the socle.

Blueprint: harish_chandra.radical_extremal
-/
theorem socle_eq (B : Subrepresentation X.obj.ρ)
    (h : IsLeast {C : Subrepresentation X.obj.ρ | C ≠ ⊥} B) : X.socle = B := by
  have hb : IsAtom B := ⟨h.1,fun C hc ↦
    by_contradiction fun he ↦ hc.not_ge (h.2 (show C ≠ ⊥ from he))⟩
  apply Subrepresentation.toSubmodule_injective
  change (⨆ C : {C : Subrepresentation X.obj.ρ // IsAtom C}, C.val.toSubmodule) =
    B.toSubmodule
  refine le_antisymm (iSup_le fun C ↦ ?_) (le_iSup
    (fun C : {C : Subrepresentation X.obj.ρ // IsAtom C} ↦ C.val.toSubmodule) ⟨B,hb⟩)
  have he : B = C.val := (h.2 C.property.1).eq_or_lt.resolve_right fun hl ↦
    h.1 (C.property.2 _ hl)
  rw [he]

end Langlands.HarishChandra.GK
