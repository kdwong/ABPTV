import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HeadRange
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.MonoformLong

/-! # Canonical head and socle for every nonzero long operator -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.GK

universe u
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{u} P)

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The inherited pair module is Harish-Chandra.

Blueprint: harish_chandra.intrinsic_image
-/
theorem harish_chandra_submodule (hx : harishChandra P X) (C : Subrepresentation X.obj.ρ) :
    harishChandra P (submodule (X := X) C) := by
  let j := inclusion (X := X) C
  have he : Mono j := (underlying P).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).mpr C.toSubmodule.subtype_injective)
  exact (harishChandra P).prop_of_mono j hx

set_option maxHeartbeats 2400000 in
/-- Every nonzero map identifies the intrinsic simple head with the opposite socle.

Blueprint: harish_chandra.intrinsic_image
-/
theorem intrinsic_image (Y : GK P) (hy : harishChandra P Y) (hm : IsMonoform Y.obj.ρ)
    (hv : ∀ C : Subrepresentation X.obj.ρ, C ≠ ⊤ →
      ∀ f : IntertwiningMap C.toRepresentation Y.obj.ρ, f = 0)
    (T : IntertwiningMap X.obj.ρ Y.obj.ρ) (ht : T ≠ 0) :
    T.ker _ _ = X.radical ∧ T.range _ _ = Y.socle ∧
    X.head.obj.ρ.IsIrreducible ∧ Y.socle.toRepresentation.IsIrreducible ∧
    (∃! α : Representation.Equiv X.head.obj.ρ Y.socle.toRepresentation,
      ∀ v, (α ((projection (X := X) X.radical).hom.hom v)).val = T v) ∧
      ∀ f : IntertwiningMap X.obj.ρ Y.obj.ρ, ∃! c : ℂ, f = c • T := by
  obtain ⟨hk,hi,hz⟩ := kernel_of_proper_vanishing hv T ht
  have hs := hm.least (T.range _ _)
  obtain ⟨hh,hj,hq⟩ := X.head_socle Y T hk hs
  refine ⟨(X.radical_eq _ hk).symm,(Y.socle_eq _ hs).symm,hh,hj,hq,?_⟩
  exact scalar_of_head_multiplicity T hs hz hk (scalar_automorphism (P := P)
    (T.range _ _).toRepresentation (Y.harish_chandra_submodule hy _))

end Langlands.HarishChandra.GK
