import LanglandsLean.RepresentationTheory.HarishChandra.Duality.Contragredient
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraSubquotients

/-! # Annihilators in the algebraic contragredient -/

noncomputable section

open Langlands.RealCoveringGroups Representation
open scoped MonoidAlgebra

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {P : HarishChandraPair K g}

/-- Any invariant subspace of a semisimple representation splits.

Blueprint: harish_chandra.dual_separation
-/
theorem equivariant_retraction (hs : IsSemisimpleRepresentation ρ) (S : Subrepresentation ρ) :
    ∃ p : ρ.IntertwiningMap S.toRepresentation, ∀ v : S.toSubmodule, p v.val = v := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hs
  let i : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  let j := IntertwiningMap.equivLinearMapAsModule _ _ i
  have hj : Function.Injective j := Subtype.val_injective
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property j hj LinearMap.id
  exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm p, fun v ↦ LinearMap.congr_fun hp v⟩

/-- The finite contragredient separates any vector outside a submodule from that submodule.

Blueprint: harish_chandra.dual_separation
-/
theorem exists_dual_annihilator (h : IsGKModule P ρ σ) (S : Subrepresentation (joint ρ σ))
    {x : V} (hx : x ∉ S) :
    ∃ f : (finitePart ρ.dual).toSubmodule, f.val x ≠ 0 ∧ ∀ v ∈ S, f.val v = 0 := by
  let B : Subrepresentation ρ :=
    ⟨S.toSubmodule, fun k ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inl k))⟩
  have hs := h.1.semisimple P.reductive
  obtain ⟨p, hp⟩ := equivariant_retraction hs B
  let i : B.toRepresentation.IntertwiningMap ρ := ⟨B.toSubmodule.subtype, fun _ ↦ rfl⟩
  let r := IntertwiningMap.id ρ - i.comp p
  have hr : r x ≠ 0 := by
    change x - (p x).val ≠ 0
    exact sub_ne_zero.mpr (fun he ↦ hx (he.symm ▸ (p x).property : x ∈ B))
  obtain ⟨U, hu, hU⟩ := h.1.1 (r x)
  obtain ⟨q, hq⟩ := equivariant_retraction hs U
  let a := q.comp r
  have ha : a x ≠ 0 := by
    change q (r x) ≠ 0
    rw [show q (r x) = ⟨r x, hu⟩ from hq ⟨_, hu⟩]
    exact fun he ↦ hr (congrArg Subtype.val he)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ ha
  let t : U.toRepresentation.dual.IntertwiningMap ρ.dual :=
    ⟨a.toLinearMap.dualMap, fun k ↦ LinearMap.ext fun b ↦ LinearMap.ext fun v ↦ by
      change b (U.toRepresentation k⁻¹ (a v)) = b (a (ρ k⁻¹ v))
      rw [a.isIntertwining]⟩
  refine ⟨⟨t l, t.range _ _, ⟨l, rfl⟩, Module.Finite.range t.toLinearMap⟩, hl, ?_⟩
  intro v hv
  change l (q (v - (p v).val)) = 0
  rw [show (p v).val = v from congrArg Subtype.val (hp ⟨v, hv⟩), sub_self, map_zero, map_zero]

/-- Every simultaneous translate of a functional annihilating a submodule
annihilates the same submodule.

Blueprint: harish_chandra.dual_separation
-/
theorem dual_annihilator_stable (h : IsGKModule P ρ σ) (S : Subrepresentation (joint ρ σ))
    (f : (finitePart ρ.dual).toSubmodule) (hf : ∀ v ∈ S, f.val v = 0)
    (a : FreeMonoid (K ⊕ g)) :
    ∀ v ∈ S, (joint (dual ρ) (dualLie h) a f).val v = 0 := by
  induction a using FreeMonoid.inductionOn generalizing f with
  | one => rwa [map_one, Module.End.one_apply]
  | of b =>
    intro v hv
    cases b with
    | inl k => exact hf _ (S.apply_mem_toSubmodule (FreeMonoid.of (.inl k⁻¹)) hv)
    | inr X =>
      change -f.val (σ X v) = 0
      exact neg_eq_zero.mpr (hf _ (S.apply_mem_toSubmodule (FreeMonoid.of (.inr X)) hv))
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb f hf)

end Langlands.HarishChandra
