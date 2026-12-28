import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions

/-! # Compact restriction of algebraic induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- For a parabolic satisfying the infinitesimal Iwasawa decomposition,
separation by group and Lie translates reduces to compact translates alone.

Blueprint: harish_chandra.compact_restriction
-/
theorem compact_separation (h : IsGKModule P ρ σ)
    (j : p →ₗ⁅ℂ⁆ g) (hs : ∀ Y, ∃ X Z, Y = j X + P.embedding Z)
    (q : V →ₗ[ℂ] E) (hp : ∀ X v, q v = 0 → q (σ (j X) v) = 0)
    (he : ∀ v, (∀ w, q (joint ρ σ w v) = 0) → v = 0)
    (v : V) (hv : ∀ k, q (ρ k v) = 0) : v = 0 := by
  let S := fun x ↦ ∀ k, q (ρ k x) = 0
  have hK (k : K) (x : V) (hx : S x) : S (ρ k x) := by
    intro a
    rw [← Module.End.mul_apply, ← map_mul]
    exact hx _
  have hd (Z : P.group.Lie) (x : V) (hx : S x) : q (σ (P.embedding Z) x) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
    obtain ⟨a, ha, ht⟩ := h.2.2 Z x (f.comp q)
    have hz : a = 0 := P.group.separates fun k ↦ by
      rw [ha, LinearMap.comp_apply, hx, map_zero, map_zero]
    exact ht.symm.trans (hz ▸ map_zero _)
  have hL (Y : g) (x : V) (hx : S x) : S (σ Y x) := by
    intro k
    obtain ⟨X, Z, heq⟩ := hs (P.adjoint k Y)
    rw [h.2.1, heq, map_add, LinearMap.add_apply, map_add, hp X _ (hx k),
      hd Z _ (hK k x hx), add_zero]
  have hw (w : FreeMonoid (K ⊕ g)) (x : V) (hx : S x) : S (joint ρ σ w x) := by
    induction w using FreeMonoid.inductionOn generalizing x with
    | one => rwa [map_one, Module.End.one_apply]
    | of a =>
      cases a with
      | inl k => exact hK k _ hx
      | inr Y => exact hL Y _ hx
    | mul a b ha hb => rw [map_mul, Module.End.mul_apply]; exact ha _ (hb _ hx)
  apply he v
  intro w
  simpa only [map_one, Module.End.one_apply] using hw w v hv 1

/-- An admissible target of evaluation gives finite multiplicities
as soon as compact translates of evaluation separate vectors.

Blueprint: harish_chandra.compact_restriction
-/
theorem admissible_of_evaluation {L : ComplexAffineGroup K}
    (i : H →* K) {G : ComplexAffineGroup H} (hi : ∀ f, L.Regular f → G.Regular (f ∘ i))
    {τ : Representation ℂ H E} (hG : G.IsReductive) (ha : G.FiniteMultiplicities τ)
    (ev : V →ₗ[ℂ] E) (hk : ∀ k v, ev (ρ (i k) v) = τ k (ev v))
    (hsep : ∀ x, (∀ k, ev (ρ k x) = 0) → x = 0) : L.FiniteMultiplicities ρ := by
  intro U _ _ _ π hr _
  have hr' : G.IsRational (π.comp i) :=
    ⟨fun v ↦ ⟨⊤, trivial, inferInstance⟩, fun v f ↦ hi _ (hr.2 v f)⟩
  have := finite_intertwining hG ha hr'
  let a : π.IntertwiningMap ρ →ₗ[ℂ] IntertwiningMap (π.comp i) τ :=
    { toFun f := ⟨ev.comp f.toLinearMap, fun k ↦ LinearMap.ext fun x ↦ by
        change ev (f (π (i k) x)) = τ k (ev (f x))
        rw [f.isIntertwining, hk]⟩
      map_add' f g := DFunLike.ext _ _ fun x ↦ map_add ev (f x) (g x)
      map_smul' z f := DFunLike.ext _ _ fun x ↦ map_smul ev z (f x) }
  refine Module.Finite.of_injective a (LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_))
  intro f hf
  have hz : a f = 0 := hf
  refine DFunLike.ext _ _ fun x ↦ hsep (f x) fun k ↦ ?_
  rw [← f.isIntertwining]
  exact DFunLike.congr_fun hz (π k x)

namespace Parabolic

open PairInduction
attribute [local instance] PairInduction.additive

variable (P : HarishChandraPair K g) (i : H →* K) (j : p →ₗ⁅ℂ⁆ g)
  (r : p →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l)
  (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)

set_option quotPrecheck false
local notation "I" => (induction r ν τ d P i j)
local notation "M" => (joint τ (action r ν d))
local notation "J" => (inclusion i j)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Each compact multiplicity space injects by evaluation into the
corresponding intertwining space over the compact Levi subgroup.

Blueprint: harish_chandra.compact_restriction
-/
theorem finite_multiplicities (hs : ∀ Y, ∃ X Z, Y = j X + P.embedding Z)
    {G : ComplexAffineGroup H} (hi : ∀ f, P.group.Regular f → G.Regular (f ∘ i))
    (hG : G.IsReductive) (ha : G.FiniteMultiplicities τ) :
    P.group.FiniteMultiplicities (I).compact := by
  let ev : (I).obj →ₗ[ℂ] E := (evaluation P J M).toLinearMap
  have hk (k : H) (v : (I).obj) : ev ((I).compact (i k) v) = τ k (ev v) :=
    (evaluation P J M).isIntertwining _ _ (FreeMonoid.of (.inl k)) v
  have hp (Y : p) (v : (I).obj) (hv : ev v = 0) : ev ((I).differential (j Y) v) = 0 := by
    have he : ev ((I).differential (j Y) v) = action r ν d Y (ev v) :=
      (evaluation P J M).isIntertwining _ _ (FreeMonoid.of (.inr Y)) v
    rw [he, hv, map_zero]
  have he (v : (I).obj) (hv : ∀ w, ev (joint (I).compact (I).differential w v) = 0) :
      v = 0 := by
    rw [GK.joint_eq] at hv
    exact eq_zero_of_evaluation P J M v hv
  exact admissible_of_evaluation i hi hG ha ev hk
    (compact_separation (I).compatible j hs ev hp he)

end Parabolic

end Langlands.HarishChandra
