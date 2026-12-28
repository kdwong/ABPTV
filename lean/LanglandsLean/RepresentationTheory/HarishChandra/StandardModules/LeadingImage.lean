import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.LeadingForm
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongOperator
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LongMultiplicity

/-! # The irreducible image attached to an algebraic leading form -/

noncomputable section

open Langlands.RealCoveringGroups Representation LieAlgebra

namespace Langlands.HarishChandra.Parabolic

open PairInduction
attribute [local instance] PairInduction.additive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  (i : H →* K) (j : p →ₗ⁅ℂ⁆ g)
  (r : p →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (ν : LieCharacter ℂ l)
  (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)
  [(joint τ d).IsIrreducible]

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "D" => action r ν d
local notation "M" => (joint τ (action r ν d))
local notation "X" => (joint ρ σ)
local notation "J" => (inclusion i j)


set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Frobenius reciprocity and an algebraic leading form give the
image theorem and exclude the simple quotient from every proper submodule.

Blueprint: harish_chandra.leading_image
-/
theorem leading_image (ht : ∀ Z, r (t Z) = Z)
    (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (he : ∀ f : F, (∀ w, e ((joint (dual ρ) (dualLie h)) w f) = 0) → f = 0)
    (L : V →ₗ[ℂ] Module.Dual ℂ F) (hne : ∃ v f, L v f ≠ 0)
    (hl : ∀ v w (f g : F), (∀ d, f.val (X d v) = g.val (X d w)) → L v f = L w g)
    (hβ' : ∃! β : IntertwiningMap ((X).comp J) M, β ≠ 0 ∧ ∀ v f, e f (β v) = L v f) :
    ∃ T : IntertwiningMap X (space P J M).toRepresentation,
      (∀ v f, e f (evaluation P J M (T v)) = L v f) ∧
      (∀ T' : IntertwiningMap X (space P J M).toRepresentation,
        (∀ v f, e f (evaluation P J M (T' v)) = L v f) → T' = T) ∧
      IsGreatest {S : Subrepresentation X | S ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ C : Subrepresentation X, C ≠ ⊤ →
        ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ q : IntertwiningMap X π, Function.Surjective q →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (q v)).val = T v := by
  obtain ⟨β, ⟨hβ,hval⟩, huniq⟩ := hβ'
  let T := lift P J M (relations_joint h) β
  have hT (v : V) : evaluation P J M (T v) = β v := evaluation_lift _ _ _ _ _ v
  have hn : T ≠ 0 := by
    intro hz'
    apply hβ
    refine DFunLike.ext _ _ fun v ↦ ?_
    rw [← hT, hz']
    exact map_zero _
  have hI : (joint τ (action r ν d)).IsIrreducible :=
    Parabolic.irreducible r ν τ d (fun Z ↦ ⟨t Z, ht Z⟩)
  have hc (v : V) (f : F) (hf : ∀ w, f.val (X w v) = 0) :
      e f (evaluation P J M (T v)) = 0 := by
    rw [hT, hval, hl v 0 f f (fun d ↦ by rw [map_zero, map_zero, hf]), map_zero]
    rfl
  have hker := ker_isGreatest_of_coefficients h J T hn (evaluation P J M)
    (eq_zero_of_evaluation P J M) e he hc
  have hmul := long_multiplicity h (Y := (space P J M).toRepresentation) (by
    obtain ⟨η, d', _, hd'⟩ := (induced P J M).property
    exact ⟨η, d', hd'⟩) J T hker (evaluation P J M) (eq_zero_of_evaluation P J M)
    e he (fun v w f g hfg ↦ by
      rw [hT, hT, hval, hval]
      exact hl _ _ _ _ hfg)
  refine ⟨T, fun v f ↦ by rw [hT, hval], ?_, hker, irreducible_range T hker, hmul,
    fun _ _ q hq ↦ equiv_range_of_simple_quotient T hker q hq⟩
  intro T' ht'
  let R := frobenius P J M (relations_joint h)
  have hb : R T' = β := by
    refine huniq _ ⟨fun h0 ↦ ?_, ht'⟩
    obtain ⟨v, f, hne⟩ := hne
    apply hne
    rw [← ht' v f]
    change e f (R T' v) = 0
    rw [h0]
    exact map_zero _
  exact (R.eq_symm_apply.mpr hb)

end Langlands.HarishChandra.Parabolic
