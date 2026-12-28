import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleImage

/-! # Multiplicity one and comparison of intertwining maps -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

variable {k D V W : Type*} [Field k] [Monoid D]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {π : Representation k D V} {τ : Representation k D W}
  (T : π.IntertwiningMap τ)
  (hs : IsLeast {S : Subrepresentation τ | S ≠ ⊥} (T.range _ _))
  (hm : ∀ C : Subrepresentation π, C ≠ ⊤ →
    ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0)

include hs hm

/-- Pulling the simple socle back along a second map forces its
image to lie in the socle.

Blueprint: harish_chandra.socle_comparison
-/
theorem range_le_of_head_multiplicity (U : π.IntertwiningMap τ) :
    U.range _ _ ≤ T.range _ _ := by
  by_cases h : U.range _ _ = ⊥
  · rw [h]
    exact bot_le
  let J := T.range _ _
  let C : Subrepresentation π :=
    ⟨J.toSubmodule.comap U.toLinearMap, fun d x hx ↦ by
      change U (π d x) ∈ J
      rw [U.isIntertwining]
      exact J.apply_mem_toSubmodule d hx⟩
  let b : C.toRepresentation.IntertwiningMap J.toRepresentation :=
    ⟨(U.toLinearMap.comp C.toSubmodule.subtype).codRestrict J.toSubmodule
      (fun v ↦ v.property), fun d ↦ LinearMap.ext fun x ↦
        Subtype.ext (U.isIntertwining _ _ d x.val)⟩
  have ht : C = ⊤ := by
    by_contra hc
    have h0 := hm C hc b
    apply hs.1
    refine bot_unique fun w hw ↦ ?_
    obtain ⟨v, hv⟩ := hs.2 h hw
    have hv' : U v = w := hv
    have hvC : v ∈ C := (show U v ∈ J from hv'.symm ▸ hw)
    have he : (b (⟨v, hvC⟩ : C.toSubmodule)).val = 0 :=
      congrArg Subtype.val (DFunLike.congr_fun h0 (⟨v, hvC⟩ : C.toSubmodule))
    exact hv'.symm.trans he
  rintro _ ⟨v, rfl⟩
  exact (show v ∈ C from ht.symm ▸ Submodule.mem_top)

/-- If automorphisms of the image are scalar then all maps between
the two modules are unique up to a scalar, including at reducibility.

Blueprint: harish_chandra.socle_comparison
-/
theorem scalar_of_head_multiplicity
    (hk : IsGreatest {C : Subrepresentation π | C ≠ ⊤} (T.ker _ _))
    (hS : ∀ a : Representation.Equiv (T.range _ _).toRepresentation
      (T.range _ _).toRepresentation, ∃ c : k, ∀ x, a x = c • x)
    (U : π.IntertwiningMap τ) : ∃! c : k, U = c • T := by
  have hn : T ≠ 0 := by
    intro he
    apply hk.1
    exact top_unique fun v _ ↦ DFunLike.congr_fun he v
  have hex : ∃ c : k, U = c • T := by
    let J := T.range _ _
    have hle := range_le_of_head_multiplicity T hs hm U
    let q : π.IntertwiningMap J.toRepresentation :=
      ⟨U.toLinearMap.codRestrict J.toSubmodule (fun v ↦ hle ⟨v, rfl⟩),
        fun d ↦ LinearMap.ext fun v ↦ Subtype.ext (U.isIntertwining _ _ d v)⟩
    have := irreducible_range T hk
    rcases IsIrreducible.surjective_or_eq_zero q with hq | hq
    · obtain ⟨a, ha, _⟩ := equiv_range_of_simple_quotient T hk q hq
      obtain ⟨c, hc⟩ := hS a.symm
      refine ⟨c, DFunLike.ext _ _ fun v ↦ ?_⟩
      have he : q v = c • a (q v) := (a.symm_apply_apply _).symm.trans (hc _)
      exact (congrArg Subtype.val he).trans (congrArg (c • ·) (ha v))
    · exact ⟨0, by
        rw [zero_smul]
        exact DFunLike.ext _ _ fun v ↦ congrArg Subtype.val (DFunLike.congr_fun hq v)⟩
  obtain ⟨c, hc⟩ := hex
  exact ⟨c, hc, fun b hb ↦ smul_left_injective k hn (hb.symm.trans hc)⟩

end Langlands.HarishChandra
