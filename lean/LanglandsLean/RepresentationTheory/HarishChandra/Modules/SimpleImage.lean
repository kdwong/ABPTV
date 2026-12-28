import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The image associated to the greatest proper submodule -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

variable {k D V W Z : Type*} [Field k] [Monoid D]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]
  {π : Representation k D V} {τ : Representation k D W} {σ : Representation k D Z}
  (T : π.IntertwiningMap τ)
  (hT : IsGreatest {S : Subrepresentation π | S ≠ ⊤} (T.ker _ _))

include hT in
/-- A homomorphism whose kernel is the greatest proper submodule has simple image.

Blueprint: harish_chandra.simple_image
-/
theorem irreducible_range : (T.range _ _).toRepresentation.IsIrreducible := by
  let U := T.range _ _
  let q : π.IntertwiningMap U.toRepresentation :=
    ⟨T.toLinearMap.rangeRestrict, fun d ↦ LinearMap.ext fun x ↦
      Subtype.ext (T.isIntertwining _ _ d x)⟩
  have hq : Function.Surjective q := T.toLinearMap.surjective_rangeRestrict
  have hn : (T.ker _ _) ≠ ⊤ := hT.1
  have : Nontrivial (Subrepresentation U.toRepresentation) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro he
    apply hn
    refine top_unique fun x _ ↦ ?_
    have hx : q x ∈ (⊥ : Subrepresentation U.toRepresentation) := he.symm ▸
      (show q x ∈ (⊤ : Subrepresentation U.toRepresentation) from Submodule.mem_top)
    exact congrArg Subtype.val (show q x = 0 from hx)
  constructor
  intro S
  · let A : Subrepresentation π := ⟨S.toSubmodule.comap q.toLinearMap, fun d x hx ↦ by
      change q (π d x) ∈ S
      rw [q.isIntertwining]
      exact S.apply_mem_toSubmodule d hx⟩
    by_cases ha : A = ⊤
    · right
      refine top_unique fun y _ ↦ ?_
      obtain ⟨x, rfl⟩ := hq y
      exact (show x ∈ A from ha.symm ▸ Submodule.mem_top)
    left
    refine bot_unique fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := hq y
    change q x = 0
    exact Subtype.ext (show T x = 0 from hT.2 (show A ≠ ⊤ from ha) (show x ∈ A from hy))

include hT in
/-- The kernel agrees with the kernel of every surjection onto a simple module.

Blueprint: harish_chandra.simple_image
-/
theorem ker_eq_of_simple_quotient (q : π.IntertwiningMap σ) (hq : Function.Surjective q)
    [σ.IsIrreducible] : LinearMap.ker q.toLinearMap = LinearMap.ker T.toLinearMap := by
  have hq' : q.ker _ _ ≠ ⊤ := by
    intro he
    apply (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
    refine top_unique fun z _ ↦ ?_
    obtain ⟨v, rfl⟩ := hq z
    change q v = 0
    exact
      (show v ∈ q.ker _ _ from he.symm ▸ Submodule.mem_top)
  have hle : q.ker _ _ ≤ T.ker _ _ := hT.2 hq'
  let S := T.ker _ _
  let j : S.toRepresentation.IntertwiningMap π := ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  refine le_antisymm hle ?_
  rcases eq_bot_or_eq_top ((q.comp j).range _ _) with h | h
  · intro v hv
    have hz : q v ∈ (q.comp j).range _ _ := ⟨⟨v, hv⟩, rfl⟩
    rw [h] at hz
    exact (show q v = 0 from hz)
  · exfalso
    apply (show S ≠ ⊤ from hT.1)
    refine top_unique fun v _ ↦ ?_
    obtain ⟨w, hw⟩ := (show q v ∈ (q.comp j).range _ _ from h.symm ▸ Submodule.mem_top)
    have hm : v - w.val ∈ q.ker _ _ := by
      change q (v - w.val) = 0
      rw [map_sub, show q w.val = q v from hw, sub_self]
    exact (S.toSubmodule.sub_mem_iff_left w.property).mp (hle hm)

include hT in
/-- Each simple quotient is uniquely isomorphic to the image over the source.

Blueprint: harish_chandra.simple_image
-/
theorem equiv_range_of_simple_quotient (q : π.IntertwiningMap σ) (hq : Function.Surjective q)
    [σ.IsIrreducible] :
    ∃! e : Representation.Equiv σ (T.range _ _).toRepresentation, ∀ v, (e (q v)).val = T v := by
  have hk := ker_eq_of_simple_quotient T hT q hq
  let e := (q.toLinearMap.quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans T.toLinearMap.quotKerEquivRange)
  have he (v : V) : (e (q v)).val = T v := by
    change (e (q.toLinearMap v)).val = T v
    unfold e
    rw [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]
    rfl
  let a : σ.IntertwiningMap (T.range _ _).toRepresentation :=
    ⟨e.toLinearMap, fun d ↦ LinearMap.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := hq z
      apply Subtype.ext
      change (e (σ d (q x))).val = τ d (e (q x)).val
      rw [← q.isIntertwining, he, he, T.isIntertwining]⟩
  refine ⟨a.ofBijective e.bijective, he, ?_⟩
  intro f hf
  ext z
  obtain ⟨v, rfl⟩ := hq z
  exact (hf v).trans (he v).symm

end Langlands.HarishChandra
