import LanglandsLean.RepresentationTheory.HarishChandra.Modules.RadicalExtremal
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MaximalSubmodule

/-! # The head and the image of a nonzero long intertwiner -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.GK

universe u
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{u} P)

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The head of a Harish-Chandra module is Harish-Chandra.

Blueprint: harish_chandra.head_range
-/
theorem harish_chandra_head (hx : harishChandra P X) : harishChandra P X.head := by
  let q := projection (X := X) X.radical
  have he : Epi q := (underlying P).epi_of_epi_map
    ((ModuleCat.epi_iff_surjective _).mpr X.radical.toSubmodule.mkQ_surjective)
  exact (harishChandra P).prop_of_epi q hx

variable (Y : GK P) (T : IntertwiningMap X.obj.ρ Y.obj.ρ)
  (hk : IsGreatest {C : Subrepresentation X.obj.ρ | C ≠ ⊤} (T.ker _ _))

include hk

set_option maxHeartbeats 1400000 in
/-- The image of the operator is canonically the irreducible head.

Blueprint: harish_chandra.head_range
-/
theorem head_range :
    X.head.obj.ρ.IsIrreducible ∧
      ∃! α : Representation.Equiv X.head.obj.ρ (T.range _ _).toRepresentation,
        ∀ v, (α ((projection (X := X) X.radical).hom.hom v)).val = T v := by
  let q : IntertwiningMap X.obj.ρ X.head.obj.ρ := (projection (X := X) X.radical).hom.hom
  have hq : Function.Surjective q := X.radical.toSubmodule.mkQ_surjective
  have he : q.ker _ _ = T.ker _ _ := by
    refine Eq.trans ?_ (X.radical_eq _ hk)
    ext v
    exact Submodule.Quotient.mk_eq_zero X.radical.toSubmodule
  have hc : IsCoatom (q.ker _ _) := by
    rw [he]
    exact ⟨hk.1,fun C hC ↦ by_contradiction fun hn ↦ hC.not_ge (hk.2 (show C ≠ ⊤ from hn))⟩
  have h := irreducible_of_coatom q hq hc
  exact ⟨h,equiv_range_of_simple_quotient T hk q hq⟩

/-- When the range is least nonzero the same operator identifies the head and socle.

Blueprint: harish_chandra.head_range
-/
theorem head_socle
    (hi : IsLeast {C : Subrepresentation Y.obj.ρ | C ≠ ⊥} (T.range _ _)) :
    X.head.obj.ρ.IsIrreducible ∧ Y.socle.toRepresentation.IsIrreducible ∧
      ∃! α : Representation.Equiv X.head.obj.ρ Y.socle.toRepresentation,
        ∀ v, (α ((projection (X := X) X.radical).hom.hom v)).val = T v := by
  rw [Y.socle_eq _ hi]
  obtain ⟨h,h'⟩ := X.head_range Y T hk
  exact ⟨h,irreducible_range T hk,h'⟩

end Langlands.HarishChandra.GK
