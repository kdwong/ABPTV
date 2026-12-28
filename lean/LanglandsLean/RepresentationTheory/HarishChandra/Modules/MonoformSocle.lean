import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Monoform

/-! # An irreducible submodule of a monoform module is its socle -/

noncomputable section

open Representation

namespace Langlands.HarishChandra.IsMonoform

variable {Γ M k D : Type*} [Monoid Γ] [Monoid M] [Field k]
  [AddCommGroup D] [Module k D] {π : Representation k Γ D} (h : IsMonoform π)

include h

/-- Transport by a surjection changes neither invariant subspaces nor
the graph criterion.

Blueprint: harish_chandra.monoform_socle
-/
theorem comp_surjective (c : M →* Γ) (hc : Function.Surjective c) :
    IsMonoform (π.comp c) := by
  obtain ⟨hn,hg⟩ := monoform_iff_graph.mp h
  refine monoform_iff_graph.mpr ⟨hn,fun R hr ↦ hg R ?_⟩
  intro d
  obtain ⟨t,rfl⟩ := hc d
  exact hr t

/-- Every nonzero submodule contains any given simple submodule.

Blueprint: harish_chandra.monoform_socle
-/
theorem least (S : Subrepresentation π) [S.toRepresentation.IsIrreducible] :
    IsLeast {B : Subrepresentation π | B ≠ ⊥} S := by
  have hn : S ≠ ⊥ := by
    intro he
    apply (bot_ne_top : (⊥ : Subrepresentation S.toRepresentation) ≠ ⊤)
    refine top_unique fun v _ ↦ ?_
    exact (show v = 0 from Subtype.ext (show v.val ∈ (⊥ : Subrepresentation π) from
      he ▸ v.property))
  refine ⟨hn,fun B hB ↦ ?_⟩
  let U : Subrepresentation S.toRepresentation :=
    ⟨B.toSubmodule.comap S.toSubmodule.subtype,
      fun d v hv ↦ B.apply_mem_toSubmodule d (show v.val ∈ B from hv)⟩
  rcases eq_bot_or_eq_top U with hu|hu
  · exfalso
    obtain ⟨v,hv,hv'⟩ : ∃ v ∈ B, v ≠ (0 : D) := by
      by_contra! h'
      exact hB (bot_unique fun v hv ↦ h' v hv)
    let R : Submodule k (D × D) :=
      S.toSubmodule.comap (LinearMap.snd k D D) ⊓
        B.toSubmodule.comap (LinearMap.fst k D D - LinearMap.snd k D D)
    have hr (d x y) (hxy : (x,y) ∈ R) : (π d x,π d y) ∈ R := by
      refine ⟨S.apply_mem_toSubmodule d hxy.1, ?_⟩
      change π d x - π d y ∈ B
      rw [← map_sub]
      exact B.apply_mem_toSubmodule d hxy.2
    have hi (y) (hy : (0,y) ∈ R) : y = 0 := by
      have he : y ∈ B := by
        have ht : 0-y ∈ B.toSubmodule := hy.2
        rw [zero_sub, Submodule.neg_mem_iff] at ht
        exact ht
      let z : S.toSubmodule := ⟨y,hy.1⟩
      have hz : z ∈ U := he
      rw [hu] at hz
      exact congrArg Subtype.val (show z = 0 from hz)
    have hv0 : (v,0) ∈ R := ⟨S.toSubmodule.zero_mem, show v-0 ∈ B from by rwa [sub_zero]⟩
    apply hn
    refine bot_unique fun x hx ↦ (monoform_iff_graph.mp h).2 R hr hi v hv' hv0 x x ⟨hx,?_⟩
    change x-x ∈ B
    rw [sub_self]
    exact B.toSubmodule.zero_mem
  exact fun x hx ↦ (show (⟨x,hx⟩ : S.toSubmodule) ∈ U from hu.symm ▸ Submodule.mem_top)

end Langlands.HarishChandra.IsMonoform
