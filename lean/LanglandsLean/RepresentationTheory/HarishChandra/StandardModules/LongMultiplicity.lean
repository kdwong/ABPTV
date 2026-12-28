import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HeadMultiplicity

/-! # The leading coefficient of the irreducible quotient -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  {Y : Representation ℂ (FreeMonoid (K ⊕ g)) W}

set_option quotPrecheck false
local notation "X" => joint ρ σ
local notation "F" => (finitePart ρ.dual).toSubmodule

local notation "Xdual" => joint (dual ρ) (dualLie h)

variable {E B : Type*} [AddCommGroup E] [Module ℂ E] [Monoid B]

include h

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The leading term is nonzero on a coefficient of the simple
quotient. This excludes a second occurrence in a proper submodule.

Blueprint: harish_chandra.long_multiplicity
-/
theorem long_multiplicity
    (hY : ∃ (η : Representation ℂ K W) (δ : g →ₗ⁅ℂ⁆ Module.End ℂ W), Y = joint η δ)
    (j : B →* FreeMonoid (K ⊕ g)) {τ : Representation ℂ B E} [τ.IsIrreducible]
    (T : IntertwiningMap X Y) (hk : IsGreatest {S : Subrepresentation X | S ≠ ⊤} (T.ker _ _))
    (p : IntertwiningMap (Y.comp j) τ)
    (hp : ∀ w, (∀ d, p (Y d w) = 0) → w = 0)
    (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (he : ∀ f : F, (∀ d, e (Xdual d f) = 0) → f = 0)
    (hc : ∀ v w (f g : F), (∀ d, f.val (X d v) = g.val (X d w)) →
      e f (p (T v)) = e g (p (T w)))
    (C : Subrepresentation X) (hC : C ≠ ⊤)
    (b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation) : b = 0 := by
  obtain ⟨η, δ, rfl⟩ := hY
  have hv : ∃ v, v ∉ T.ker _ _ := by
    by_contra! he
    exact hk.1 (top_unique fun v _ ↦ he v)
  obtain ⟨v, hv⟩ := hv
  let q : IntertwiningMap ((X).comp j) τ := ⟨p.toLinearMap.comp T.toLinearMap,
    fun a ↦ LinearMap.ext fun x ↦ by
      change p (T (X (j a) x)) = τ a (p (T x))
      rw [T.isIntertwining]
      exact p.isIntertwining _ _ a _⟩
  have hs : Function.Surjective q := by
    apply (IsIrreducible.surjective_or_eq_zero q).resolve_right
    intro hz
    refine hv (hp (T v) fun d ↦ ?_)
    rw [← T.isIntertwining]
    exact DFunLike.congr_fun hz _
  refine head_multiplicity h T hk (fun x f ↦ e f (p (T x))) hc
    (fun w g hw ↦ by rw [hw, map_zero, map_zero]) ?_ C hC b
  obtain ⟨f, hf, ha⟩ := exists_dual_annihilator h (T.ker _ _) hv
  have hn : ∃ d, e (Xdual d f) ≠ 0 := by
    by_contra! hz
    exact hf (by rw [he f hz]; rfl)
  obtain ⟨d, hd⟩ := hn
  have hx : ∃ x, e (Xdual d f) (p (T x)) ≠ 0 := by
    by_contra! hz
    apply hd
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hs y
    exact hz x
  obtain ⟨x, hx⟩ := hx
  exact ⟨x, _, dual_annihilator_stable h (T.ker _ _) f ha d, hx⟩

end Langlands.HarishChandra
