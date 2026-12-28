import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HeadRange
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransferLine

/-! # The Langlands quotient in isomorphic realizations of the standard modules -/

noncomputable section

open Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.GK

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}
  {V O : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup O] [Module ℂ O]
  {π : Representation ℂ (FreeMonoid (K ⊕ g)) V}
  {ρ : Representation ℂ (FreeMonoid (K ⊕ g)) O}

set_option maxHeartbeats 1600000 in
/-- In any two realizations, every nonzero long map identifies the
simple head with the simple opposite socle and is universal for simple quotients.

Blueprint: harish_chandra.transport_long
-/
theorem transport_long (X Y : GK P) (a : π.Equiv X.obj.ρ) (b : ρ.Equiv Y.obj.ρ)
    (D : π.IntertwiningMap ρ)
    (hk : IsGreatest {S : Subrepresentation π | S ≠ ⊤} (D.ker _ _))
    (hi : IsLeast {S : Subrepresentation ρ | S ≠ ⊥} (D.range _ _))
    (hl : ∀ F : π.IntertwiningMap ρ, ∃! c : ℂ, F = c • D)
    (T : IntertwiningMap X.obj.ρ Y.obj.ρ) (hn : T ≠ 0) :
    T.ker _ _ = X.radical ∧ T.range _ _ = Y.socle ∧
    X.head.obj.ρ.IsIrreducible ∧ Y.socle.toRepresentation.IsIrreducible ∧
    (∃! α : Representation.Equiv X.head.obj.ρ Y.socle.toRepresentation,
      ∀ v, (α ((projection (X := X) X.radical).hom.hom v)).val = T v) ∧
    (∀ F : IntertwiningMap X.obj.ρ Y.obj.ρ, ∃! c : ℂ, F = c • T) ∧
    ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
      (σ : Representation ℂ (FreeMonoid (K ⊕ g)) Z), σ.IsIrreducible →
      ∀ q : IntertwiningMap X.obj.ρ σ, Function.Surjective q →
        ∃! α : Representation.Equiv σ (T.range _ _).toRepresentation,
          ∀ v, (α (q v)).val = T v := by
  obtain ⟨hk',hi',_,hu⟩ := transfer_line a b D hk hi hl T hn
  obtain ⟨h₁,h₂,h₃⟩ := X.head_socle Y T hk' hi'
  refine ⟨(X.radical_eq _ hk').symm,(Y.socle_eq _ hi').symm,h₁,h₂,h₃,hu,?_⟩
  intro Z _ _ σ hσ q hq
  exact equiv_range_of_simple_quotient T hk' q hq

end Langlands.HarishChandra.GK
