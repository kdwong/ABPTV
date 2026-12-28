import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.OperatorIdeal

/-! # A finite test for local units in a representation of finite length -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {k V M : Type*} [Field k] [AddCommGroup V] [Module k V] [Monoid M]
  (π : Representation k M V)

/-- One finite set of vectors suffices for all operator spaces satisfying
the ideal conditions, and for every finite-dimensional subspace.

Blueprint: harish_chandra.finite_local_units
-/
theorem finite_local_units
    (ha : WellFounded ((· > ·) : Subrepresentation π → _ → Prop))
    (hd : WellFounded ((· < ·) : Subrepresentation π → _ → Prop)) :
    ∃ S : Finset V, ∀ I : Submodule k (End k V), IsOperatorIdeal π I →
      (∀ v ∈ S, ∃ T ∈ I, T v = v) →
      ∀ U : Submodule k V, Module.Finite k U → ∃ T ∈ I, ∀ v ∈ U, T v = v := by
  classical
  have hh (C : Subrepresentation π) : ∃ S : Finset V,
      ∀ I : Submodule k (End k V), IsOperatorIdeal π I →
        (∀ v ∈ S, ∃ T ∈ I, T v = v) → ∀ v ∈ C, ∃ T ∈ I, T v = v := by
    induction C using hd.induction with
    | h C ih =>
      by_cases hc : C = ⊥
      · subst C
        refine ⟨∅,fun I _ _ v hv ↦ ⟨0,I.zero_mem,?_⟩⟩
        exact (show v = 0 from hv).symm
      obtain ⟨B,hb,hmax⟩ := ha.has_min {B | B < C} ⟨⊥,bot_lt_iff_ne_bot.mpr hc⟩
      have hbc : B < C := hb
      have hm (D) (h : B < D) (h' : D ≤ C) : D = C := by
        exact h'.eq_or_lt.resolve_right (fun hD ↦ hmax D hD h)
      obtain ⟨w,hw,hn⟩ : ∃ w ∈ C, w ∉ B := by
        by_contra! h
        exact hbc.not_ge (fun x hx ↦ h x hx)
      obtain ⟨S,hS⟩ := ih B hbc
      refine ⟨insert w S,fun I hi ht ↦ hi.step hbc hm (hS I hi ?_) hw hn
        (ht w (Finset.mem_insert_self _ _))⟩
      exact fun v hv ↦ ht v (Finset.mem_insert_of_mem hv)
  obtain ⟨S,hS⟩ := hh ⊤
  refine ⟨S,fun I hi ht U _ ↦ hi.common (fun v ↦ hS I hi ht v Submodule.mem_top) U⟩

end Langlands.HarishChandra
