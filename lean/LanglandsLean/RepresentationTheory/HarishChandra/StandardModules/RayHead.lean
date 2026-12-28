import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperExponents
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.EigenformHead
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness

/-! # The simple quotient from opposite ordinary exponents -/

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

/-- A lower subray of an excluded ray is excluded.

Blueprint: harish_chandra.ray_head
-/
theorem ExcludesRay.lower {A : End ℂ V} {N : Set (End ℂ V)} {U : Submodule ℂ V}
    {χ : ℂ} (hb : ExcludesRay A N χ U) {t : ℝ} (ht : 0 ≤ t) :
    ExcludesRay A N (χ - t) U := by
  obtain ⟨p,hp,hk⟩ := hb
  refine ⟨p,fun s hs ↦ ?_,hk⟩
  rw [sub_sub,← Complex.ofReal_add]
  exact hp _ (add_nonneg ht hs)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Occurrence of a lower exponent and opposite comparison give the
greatest proper submodule before one constructs any intertwiner.

Blueprint: harish_chandra.ray_head
-/
theorem head_of_ordinary {B E : Type*} [Monoid B] [AddCommGroup E] [Module ℂ E]
    {i : B →* FreeMonoid (K ⊕ g)} {τ : Representation ℂ B E} [τ.IsIrreducible]
    {M N : Set g} {a : g} {χ : ℂ}
    (q : IntertwiningMap ((D).comp i) τ)
    (hs : ∀ f, (∀ w, q (D w f) = 0) → f = 0)
    (hb : ExcludesRay (dualLie h a) (dualLie h '' N) χ (LinearMap.ker q.toLinearMap))
    (hc : ∀ z, OppositeExponents h M N a z)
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
  obtain ⟨U,hu⟩ := eigenform_head hw (OppositeExponents.vanish h (hc _) q hs (hb.lower ht))
  exact ⟨⟨U,hu⟩,finite_generation_of_greatest h U hu⟩

end Langlands.HarishChandra.Jacquet
