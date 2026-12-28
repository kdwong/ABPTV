import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MonoformSocle
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperMaps

/-! # Multiplicity one in the source and the target of a long operator -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

variable {k D V W : Type*} [Field k] [Monoid D]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {π : Representation k D V} {τ : Representation k D W}

set_option maxHeartbeats 1500000 in
/-- The only subquotients isomorphic to the image are the head and the socle,
respectively. The assertion holds without a finite length hypothesis.

Blueprint: harish_chandra.long_occurrences
-/
theorem long_occurrences (T : π.IntertwiningMap τ) (ht : T ≠ 0)
    (hv : ∀ C : Subrepresentation π, C ≠ ⊤ →
      ∀ f : C.toRepresentation.IntertwiningMap τ, f = 0)
    (hm : IsMonoform τ) :
    let J := T.range _ _
    J.toRepresentation.IsIrreducible ∧
    (∀ C : Subrepresentation π, ∀ q : C.toRepresentation.IntertwiningMap J.toRepresentation,
      q ≠ 0 → C = ⊤ ∧ ∀ x, q x = 0 ↔ T x.val = 0) ∧
    ∀ C : Subrepresentation τ, ∀ q : C.toRepresentation.IntertwiningMap J.toRepresentation,
      q ≠ 0 → C = J ∧ Function.Injective q := by
  intro J
  obtain ⟨hk,hir,hz⟩ := kernel_of_proper_vanishing hv T ht
  refine ⟨hir,?_,?_⟩
  · intro C q hq
    have hc : C = ⊤ := by_contra fun h ↦ hq (hz C h q)
    let i : π.IntertwiningMap C.toRepresentation :=
      ⟨(LinearMap.id : V →ₗ[k] V).codRestrict C.toSubmodule (fun _ ↦ hc.symm ▸ Submodule.mem_top),
        fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl⟩
    have hf : Function.Surjective (q.comp i) := by
      intro y
      obtain ⟨x,rfl⟩ := (IsIrreducible.surjective_or_eq_zero q).resolve_right hq y
      exact ⟨x.val,rfl⟩
    have he := ker_eq_of_simple_quotient T hk (q.comp i) hf
    refine ⟨hc,fun x ↦ ?_⟩
    change x.val ∈ LinearMap.ker (q.comp i).toLinearMap ↔ x.val ∈ LinearMap.ker T.toLinearMap
    rw [he]
  intro C q hq
  let j : J.toRepresentation.IntertwiningMap τ := ⟨J.toSubmodule.subtype,fun _ ↦ rfl⟩
  have hi : Function.Injective q := by
    have hi' := hm.2 C (j.comp q) (fun h ↦ hq (DFunLike.ext _ _ fun v ↦
      Subtype.ext (DFunLike.congr_fun h v)))
    exact fun _ _ he ↦ hi' (congrArg j he)
  have hc : C ≠ ⊥ := by
    intro he
    apply hq
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hv₀ : v = 0 := Subtype.ext (show v.val ∈ (⊥ : Subrepresentation τ)
      from he ▸ v.property)
    rw [hv₀,map_zero,map_zero]
  have hl : J ≤ C := (hm.least J).2 hc
  let i : J.toRepresentation.IntertwiningMap C.toRepresentation :=
    ⟨J.toSubmodule.subtype.codRestrict C.toSubmodule (fun v ↦ hl v.property),fun _ ↦ rfl⟩
  have hn : q.comp i ≠ 0 := by
    intro he
    apply (hm.least J).1
    refine bot_unique fun x hx ↦ ?_
    have hz₀ : i ⟨x,hx⟩ = 0 := hi ((DFunLike.congr_fun he ⟨x,hx⟩).trans (map_zero q).symm)
    exact congrArg Subtype.val hz₀
  refine ⟨le_antisymm ?_ hl,hi⟩
  intro x hx
  obtain ⟨y,hy⟩ := (IsIrreducible.surjective_or_eq_zero (q.comp i)).resolve_right hn
    (q ⟨x,hx⟩)
  have he : y.val = x := congrArg Subtype.val (hi hy)
  exact he ▸ y.property

end Langlands.HarishChandra
