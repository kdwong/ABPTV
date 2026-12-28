import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RayHead
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeadingQuotient

/-! # The simple quotient from ordinary eigenforms -/

noncomputable section

open Langlands.RealCoveringGroups Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ)

set_option quotPrecheck false
local notation "D" => (joint (dual ρ) (dualLie h))

/-- Factorization through a fixed quotient persists on every lower subray.

Blueprint: harish_chandra.leading_head
-/
theorem IsLeadingQuotient.lower {A : End ℂ V} {N : Set (End ℂ V)} {U : Submodule ℂ V}
    {χ : ℂ} (hb : IsLeadingQuotient A N χ U) {t : ℝ} (ht : 0 ≤ t) :
    IsLeadingQuotient A N (χ - t) U := by
  intro s hs f hf ha
  rw [sub_sub, ← Complex.ofReal_add] at ha
  exact hb (t+s) (add_nonneg ht hs) f hf ha

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The opposite exponent cannot occur on any proper submodule.

Blueprint: harish_chandra.leading_head
-/
theorem OppositeExponents.vanish_leading {B E : Type*} [Monoid B] [AddCommGroup E] [Module ℂ E]
    {i : B →* FreeMonoid (K ⊕ g)} {τ : Representation ℂ B E} [τ.IsIrreducible]
    {M N : Set g} {a : g} {χ : ℂ}
    (he : OppositeExponents h M N a χ)
    (q : IntertwiningMap ((D).comp i) τ)
    (hs : ∀ f, (∀ w, q (D w f) = 0) → f = 0)
    (hb : IsLeadingQuotient (dualLie h a) (dualLie h '' N) χ (LinearMap.ker q.toLinearMap))
    (C : Subrepresentation (joint ρ σ)) (hc : C ≠ ⊤) :
    eigenforms C.toRepresentation ((fun X ↦ FreeMonoid.of (.inr X)) '' M)
      (FreeMonoid.of (.inr (-a))) χ = ⊥ := by
  by_contra hn
  obtain ⟨t,ht,f,hf,hu,hn',ha⟩ := he C hn
  apply hf
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨w,hw',hw⟩ := annihilator_evaluation h q hs C hc (q v)
  have hv := hb t ht f hn' ha (v-w)
    (LinearMap.mem_ker.mpr (show q (v-w) = 0 from by rw [map_sub,hw,sub_self]))
  rwa [map_sub,hu w hw',sub_zero] at hv

/-- Occurrence of a lower exponent and opposite comparison give the
greatest proper submodule before one constructs any intertwiner.

Blueprint: harish_chandra.leading_head
-/
theorem head_of_leading {B E : Type*} [Monoid B] [AddCommGroup E] [Module ℂ E]
    {i : B →* FreeMonoid (K ⊕ g)} {τ : Representation ℂ B E} [τ.IsIrreducible]
    {M N : Set g} {a : g} {χ : ℂ}
    (q : IntertwiningMap ((D).comp i) τ)
    (hs : ∀ f, (∀ w, q (D w f) = 0) → f = 0)
    (hb : IsLeadingQuotient (dualLie h a) (dualLie h '' N) χ (LinearMap.ker q.toLinearMap))
    (hc : ∀ t : ℝ, 0 ≤ t → OppositeExponents h M N a (χ - t))
    (he : ∃ t : ℝ, 0 ≤ t ∧ ∃ f : Dual ℂ V, f ≠ 0 ∧ (∀ v ∈ power (σ '' M) 1, f v = 0) ∧
      ∀ v, f (σ (-a) v) = (χ - t) • f v) :
    (∃ U : Subrepresentation (joint ρ σ), IsGreatest {C | C ≠ ⊤} U) ∧
    IsFinitelyGeneratedLieAction σ := by
  obtain ⟨t,ht,f,hf,hn,ha⟩ := he
  have hw : eigenforms (joint ρ σ) ((fun X ↦ FreeMonoid.of (.inr X)) '' M)
      (FreeMonoid.of (.inr (-a))) (χ-t) ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨f,mem_eigenforms.mpr ⟨?_,ha⟩,hf⟩
    rintro _ ⟨X,hX,rfl⟩ v
    exact hn _ (apply_mem (Set.mem_image_of_mem σ hX) (n := 0) (v := v)
      (by rw [power]; exact Submodule.mem_top))
  obtain ⟨U,hu⟩ := eigenform_head hw (OppositeExponents.vanish_leading h (hc _ ht) q hs (hb.lower ht))
  exact ⟨⟨U,hu⟩,finite_generation_of_greatest h U hu⟩

end Langlands.HarishChandra.Jacquet
