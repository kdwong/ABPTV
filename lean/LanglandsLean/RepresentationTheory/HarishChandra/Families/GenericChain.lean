import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong
import Mathlib.Logic.Relation

/-! # Generic equivalence along chains -/

noncomputable section

open Relation

namespace Langlands.HarishChandra

variable {Ω J M V : Type*} [AddCommGroup Ω] [Module ℂ Ω] [Monoid M]
  [AddCommGroup V] [Module ℂ V] {w : Ω} {R : J → J → Prop} {i j : J}

/-- The generic equivalences compose without choosing any normalizations.

Blueprint: harish_chandra.generic_chain
-/
theorem generic_chain (π : J → Ω → Representation ℂ M V)
    (h : ∀ a b, R a b →
      IsGenericAlong w {z | Nonempty (Representation.Equiv (π a z) (π b z))})
    (p : ReflTransGen R i j) :
    IsGenericAlong w {z | Nonempty (Representation.Equiv (π i z) (π j z))} := by
  induction p with
  | refl =>
    intro y
    exact Set.countable_empty.mono fun t ht ↦ (ht ⟨Representation.Equiv.refl _⟩).elim
  | tail _ hp ih =>
    refine (ih.inter (h _ _ hp)).mono fun z hz ↦ ?_
    obtain ⟨⟨a⟩,⟨b⟩⟩ := hz
    exact ⟨a.trans b⟩

end Langlands.HarishChandra
