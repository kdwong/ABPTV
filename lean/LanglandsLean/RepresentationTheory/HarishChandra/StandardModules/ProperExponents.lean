import LanglandsLean.RepresentationTheory.HarishChandra.Duality.AnnihilatorEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OppositeExponents

/-! # Absence of an ordinary exponent on proper submodules -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ)

set_option quotPrecheck false
local notation "D" => (joint (dual ρ) (dualLie h))

/-- The opposite exponent cannot occur on any proper submodule.

Blueprint: harish_chandra.proper_exponents
-/
theorem OppositeExponents.vanish {B E : Type*} [Monoid B] [AddCommGroup E] [Module ℂ E]
    {i : B →* FreeMonoid (K ⊕ g)} {τ : Representation ℂ B E} [τ.IsIrreducible]
    {M N : Set g} {a : g} {χ : ℂ}
    (he : OppositeExponents h M N a χ)
    (q : IntertwiningMap ((D).comp i) τ)
    (hs : ∀ f, (∀ w, q (D w f) = 0) → f = 0)
    (hb : ExcludesRay (dualLie h a) (dualLie h '' N) χ (LinearMap.ker q.toLinearMap))
    (C : Subrepresentation (joint ρ σ)) (hc : C ≠ ⊤) :
    eigenforms C.toRepresentation ((fun X ↦ FreeMonoid.of (.inr X)) '' M)
      (FreeMonoid.of (.inr (-a))) χ = ⊥ := by
  by_contra hn
  obtain ⟨t,ht,f,hf,hu,hn',ha⟩ := he C hn
  apply hf
  refine no_quotient_exponent hb ht f (fun x ↦ ?_) hn' ha
  obtain ⟨v,hv,hx⟩ := annihilator_evaluation h q hs C hc x
  exact ⟨v,hu v hv,hx⟩

end Langlands.HarishChandra.Jacquet
