import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Monoform
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CompactLift

/-! # Proper submodules cannot share a quotient with the whole module -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  {π : Representation ℂ (FreeMonoid (K ⊕ g)) W}

set_option quotPrecheck false
local notation "X" => joint ρ σ
local notation "D" => (finitePart ρ.dual).toSubmodule
local notation "Y" => joint (dual ρ) (dualLie h)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem lift_quotient (hs : IsSemisimpleRepresentation ρ)
    (q : IntertwiningMap X π) (hq : Function.Surjective q)
    (C : Subrepresentation X) (b : C.toRepresentation.IntertwiningMap π) :
    ∃ a : ρ.IntertwiningMap ρ, ∀ v : C.toSubmodule, q (a v.val) = b v := by
  let τ : Representation ℂ K W :=
    { toFun := fun k ↦ π (FreeMonoid.of (.inl k))
      map_one' := by
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨x,rfl⟩ := hq y
        rw [← q.isIntertwining]
        change q (ρ 1 x) = q x
        rw [map_one, Module.End.one_apply]
      map_mul' := by
        intro k j
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨x,rfl⟩ := hq y
        rw [Module.End.mul_apply, ← q.isIntertwining, ← q.isIntertwining, ← q.isIntertwining]
        change q (ρ (k*j) x) = q (ρ k (ρ j x))
        rw [map_mul, Module.End.mul_apply] }
  let S : Subrepresentation ρ :=
    ⟨C.toSubmodule, fun k ↦ C.apply_mem_toSubmodule (FreeMonoid.of (.inl k))⟩
  let p : ρ.IntertwiningMap τ :=
    ⟨q.toLinearMap, fun k ↦ q.isIntertwining' (FreeMonoid.of (.inl k))⟩
  let u : S.toRepresentation.IntertwiningMap τ :=
    ⟨b.toLinearMap, fun k ↦ b.isIntertwining' (FreeMonoid.of (.inl k))⟩
  obtain ⟨r,hr⟩ := equivariant_retraction hs S
  obtain ⟨a,ha⟩ := exists_intertwining_lift_of_semisimple hs p hq (u.comp r)
  refine ⟨a,fun v ↦ (ha v.val).trans ?_⟩
  change u (r v.val) = b v
  rw [hr v]
  rfl

set_option maxHeartbeats 850000 in
/-- If the finite dual is monoform, no proper submodule can map onto
a nonzero quotient of the original module.

Blueprint: harish_chandra.dual_quotients
-/
theorem no_common_quotient (hm : IsMonoform Y)
    (q : IntertwiningMap X π) (hq : Function.Surjective q) (hn : q ≠ 0)
    (C : Subrepresentation X) (hc : C ≠ ⊤)
    (b : C.toRepresentation.IntertwiningMap π) : ¬ Function.Surjective b := by
  intro hb
  let R : Submodule ℂ (D × D) :=
    { carrier := {p | ∀ v : C.toSubmodule, ∀ w : V, b v = q w → p.1.val v.val = p.2.val w}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hf hg v w e ↦ congrArg₂ (· + ·) (hf v w e) (hg v w e)
      smul_mem' := fun c _ hf v w e ↦ congrArg (c • ·) (hf v w e) }
  have hr (d) (f g : D) (he : (f,g) ∈ R) : (Y d f,Y d g) ∈ R := by
    induction d using FreeMonoid.inductionOn generalizing f g with
    | one => rwa [map_one, Module.End.one_apply, Module.End.one_apply]
    | mul a b ha hb => rw [map_mul]; exact ha _ _ (hb f g he)
    | of a =>
      intro v w hvw
      have he' (d) := he (C.toRepresentation d v) (X d w)
        (by rw [b.isIntertwining, q.isIntertwining, hvw])
      cases a with
      | inl k => exact he' (FreeMonoid.of (.inl k⁻¹))
      | inr Z => exact congrArg Neg.neg (he' (FreeMonoid.of (.inr Z)))
  have hi (g) (hg : (0,g) ∈ R) : g = 0 := by
    refine Subtype.ext (LinearMap.ext fun w ↦ ?_)
    obtain ⟨v,hv⟩ := hb (q w)
    exact (hg v w hv).symm
  obtain ⟨v,hv⟩ : ∃ v, v ∉ C := by
    by_contra! hh
    exact hc (top_unique fun v _ ↦ hh v)
  obtain ⟨f,hf,hf'⟩ := exists_dual_annihilator h C hv
  have hne : f ≠ 0 := fun he ↦ hf (by rw [he]; rfl)
  obtain ⟨w,hw⟩ : ∃ w, q w ≠ 0 := by
    by_contra! hh
    exact hn (DFunLike.ext _ _ hh)
  obtain ⟨g,hg,hg'⟩ := exists_dual_annihilator h (q.ker _ _) hw
  obtain ⟨a,ha⟩ := lift_quotient (h.1.semisimple P.reductive) q hq C b
  obtain ⟨l,hl⟩ := finite_pullback a g
  have e : g = 0 := by
    refine (monoform_iff_graph.mp hm).2 R hr hi f hne (fun x _ _ ↦ hf' x.val x.property)
      l g (fun x y hxy ↦ ?_)
    change l.val x.val = g.val y
    rw [hl, ← sub_eq_zero, ← map_sub]
    exact hg' _ (show q (a x.val - y) = 0 from by rw [map_sub, ha x, hxy, sub_self])
  exact hg (by rw [e]; rfl)

end Langlands.HarishChandra
