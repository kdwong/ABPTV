import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.PairInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleImage

/-! # The image theorem for the long intertwiner

The only coefficient implication needed is vanishing of the leading term
when all algebraic matrix coefficients of the given pair of vectors vanish.
Neither the inducing module nor the ambient modules need be finite dimensional.
-/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W E B : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Monoid B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)

set_option quotPrecheck false
local notation "D" => FreeMonoid (K ⊕ g)
local notation "X" => joint ρ σ
local notation "Xdual" => joint (dual ρ) (dualLie h)
local notation "F" => (finitePart ρ.dual).toSubmodule

/-- If all matrix coefficients vanish, a leading coefficient pairing the two
evaluations vanishes as well. This implication suffices to identify the kernel.

Blueprint: harish_chandra.long_operator
-/
theorem ker_isGreatest_of_coefficients
    {Y : Representation ℂ D W} (j : B →* FreeMonoid (K ⊕ g)) {τ : Representation ℂ B E}
    [τ.IsIrreducible] (T : IntertwiningMap X Y) (hT : T ≠ 0)
    (p : IntertwiningMap (Y.comp j) τ)
    (hp : ∀ w, (∀ d, p (Y d w) = 0) → w = 0)
    (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (he : ∀ f : F, (∀ d, e (Xdual d f) = 0) → f = 0)
    (hc : ∀ (v : V) (f : F), (∀ d, f.val (X d v) = 0) → e f (p (T v)) = 0) :
    IsGreatest {S : Subrepresentation X | S ≠ ⊤} (T.ker _ _) := by
  constructor
  · intro ht
    apply hT
    exact DFunLike.ext _ _ fun v ↦ (show v ∈ T.ker _ _ from ht.symm ▸ Submodule.mem_top)
  intro S hS
  have hx : ∃ x : V, x ∉ S := by
    by_contra! hn
    exact hS (top_unique fun v _ ↦ hn v)
  obtain ⟨x, hx⟩ := hx
  obtain ⟨f, hf, ha⟩ := exists_dual_annihilator h S hx
  have hne : ∃ a, e (Xdual a f) ≠ 0 := by
    by_contra! hn
    exact hf (by rw [he f hn]; rfl)
  obtain ⟨a, hne⟩ := hne
  let q : IntertwiningMap (S.toRepresentation.comp j) τ :=
    ⟨p.toLinearMap.comp (T.toLinearMap.comp S.toSubmodule.subtype), fun b ↦
      LinearMap.ext fun v ↦ by
        change p (T (X (j b) v.val)) = τ b (p (T v.val))
        rw [T.isIntertwining]
        exact p.isIntertwining _ _ b _⟩
  have hq : q = 0 := by
    rcases IsIrreducible.surjective_or_eq_zero q with hs | hz
    · exfalso
      apply hne
      apply LinearMap.ext
      intro y
      obtain ⟨v, rfl⟩ := hs y
      exact hc v.val _ fun d ↦ dual_annihilator_stable h S f ha a _
        (S.apply_mem_toSubmodule d v.property)
    exact hz
  intro v hv
  change T v = 0
  apply hp
  intro d
  rw [← T.isIntertwining]
  exact DFunLike.congr_fun hq ⟨_, S.apply_mem_toSubmodule d hv⟩

namespace PairInduction

attribute [local instance] additive

variable {C E' : Type*} [Monoid C] [AddCommGroup E'] [Module ℂ E']
  (j : B →* FreeMonoid (K ⊕ g)) (τ : Representation ℂ B E) [τ.IsIrreducible]
  (j' : C →* FreeMonoid (K ⊕ g)) (τ' : Representation ℂ C E')

local notation "Ydual" => (space P j' τ').toRepresentation

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For an irreducible inducing module the Frobenius lift of the nonzero
opposite parabolic functional has simple image and greatest proper kernel.
The duality isomorphism identifies the actual finite contragredient with
induction from the dual data. The pairing need only separate the second space.

Blueprint: harish_chandra.long_operator
-/
theorem long_operator (δ : Representation.Equiv Xdual Ydual)
    (b : E' →ₗ[ℂ] Module.Dual ℂ E) (hb : Function.Injective b)
    (β : IntertwiningMap ((X).comp j) τ) (hβ : β ≠ 0)
    (hc : ∀ (v : V) (f : F), (∀ d, f.val (X d v) = 0) →
      b (evaluation P j' τ' (δ f)) (β v) = 0) :
    let T := lift P j τ (relations_joint h) β
    IsGreatest {S : Subrepresentation X | S ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (π : Representation ℂ D Z),
        π.IsIrreducible → ∀ q : IntertwiningMap X π, Function.Surjective q →
        ∃! a : Representation.Equiv π (T.range _ _).toRepresentation,
          ∀ v, (a (q v)).val = T v := by
  let T := lift P j τ (relations_joint h) β
  have ht : T ≠ 0 := by
    intro hz
    apply hβ
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hv : evaluation P j τ (T v) = β v := evaluation_lift _ _ _ _ _ v
    rw [hz] at hv
    exact hv.symm.trans (map_zero _)
  let e := b.comp ((evaluation P j' τ').toLinearMap.comp δ.toLinearEquiv.toLinearMap)
  have hs (f : F) (hf : ∀ d, e (Xdual d f) = 0) : f = 0 := by
    apply δ.injective
    rw [map_zero]
    apply eq_zero_of_evaluation
    intro d
    apply hb
    change b (evaluation P j' τ' (Ydual d (δ f))) = b 0
    rw [map_zero, ← show δ (Xdual d f) = Ydual d (δ f) from
      δ.toIntertwiningMap.isIntertwining _ _ d f]
    exact hf d
  have hk := ker_isGreatest_of_coefficients h j T ht (evaluation P j τ)
    (eq_zero_of_evaluation P j τ) e hs fun v f hzero ↦ by
      rw [show evaluation P j τ (T v) = β v from evaluation_lift _ _ _ _ _ v]
      exact hc v f hzero
  exact ⟨hk, irreducible_range T hk, fun _ _ q hq ↦ equiv_range_of_simple_quotient T hk q hq⟩

end PairInduction

end Langlands.HarishChandra
