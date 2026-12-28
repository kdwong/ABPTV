import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import Mathlib.Order.Atoms

/-! # Radical, head and socle in the algebraic pair category -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.GK

universe u
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{u} P)

/-- The intersection of all maximal proper simultaneous submodules.

Blueprint: harish_chandra.radical_socle
-/
def radical : Subrepresentation X.obj.ρ where
  toSubmodule := ⨅ C : {C : Subrepresentation X.obj.ρ // IsCoatom C}, C.val.toSubmodule
  apply_mem_toSubmodule d _ hv := (Submodule.mem_iInf _).mpr fun C ↦
    C.val.apply_mem_toSubmodule d ((Submodule.mem_iInf _).mp hv C)

/-- The quotient by the radical with its two algebraic actions.

Blueprint: harish_chandra.radical_socle
-/
def head : GK.{u} P := quotient (X := X) X.radical

/-- The sum of all minimal nonzero simultaneous submodules.

Blueprint: harish_chandra.radical_socle
-/
def socle : Subrepresentation X.obj.ρ := by
  let V (C : {C : Subrepresentation X.obj.ρ // IsAtom C}) := C.val.toSubmodule
  refine ⟨⨆ C, V C,fun d ↦ ?_⟩
  have h : (⨆ C, V C) ≤ (⨆ C, V C).comap (X.obj.ρ d) :=
    iSup_le fun C _ hv ↦ (le_iSup V C) (C.val.apply_mem_toSubmodule d hv)
  exact fun _ hv ↦ h hv

end Langlands.HarishChandra.GK
