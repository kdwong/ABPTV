import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorValue
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAtPoint
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularMinors

/-! # Cancellation after specialization of a nonzero composite -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

variable {Ω K V W E : Type*} [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {κ : Representation ℂ K E}

  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
  {A : Ω → ρ.IntertwiningMap τ} {T : ρ.IntertwiningMap τ}
  {B : Ω → τ.IntertwiningMap κ} {U : τ.IntertwiningMap κ}
  {C : Ω → ρ.IntertwiningMap κ} {Y : ρ.IntertwiningMap κ}

set_option maxHeartbeats 960000 in
/-- If the specialized composite is nonzero, its normalization
determines the regular value of the remaining factor.

Blueprint: harish_chandra.operator_cancellation
-/
theorem HasOperatorValue.cancel_composite
    (hA : HasOperatorValue R S x A T) (hB : HasOperatorValue R S x B U)
    (hC : HasOperatorValue R S x C Y) (hn : Y ≠ 0) (he : U.comp T = Y)
    {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : G.IsRational ρ)
    (ht : G.IsRational τ) (ha : G.FiniteMultiplicities τ)
    (σ : Ω → g →ₗ⁅ℂ⁆ End ℂ W) (δ : Ω → g →ₗ⁅ℂ⁆ End ℂ E)
    (hs : ∀ z ∈ S, (joint τ (σ z)).IsIrreducible)
    (hs' : ∀ z ∈ S, (joint κ (δ z)).IsIrreducible)
    (hb : ∀ z ∈ S, ∀ X w, B z (σ z X w) = δ z X (B z w))
    (D : Ω → τ.IntertwiningMap κ) (hd : ∀ z ∈ S, ∀ X w, D z (σ z X w) = δ z X (D z w))
    (hc : ∀ z ∈ S, ∀ v, D z (A z v) = C z v) :
    HasOperatorValue R S x D U := by
  obtain ⟨v,f,hf⟩ : ∃ v, ∃ f : Dual ℂ E, f (Y v) ≠ 0 := by
    by_contra! h
    exact hn (DFunLike.ext _ _ fun w ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (h w))
  have hse := hB.comp hA hG hr ha
  rw [he] at hse
  intro w l
  refine (hse v f).cancel ((hC v f).mul (hB w l)) hf ?_ rfl
  intro z hz
  have := hs z hz
  have := hs' z hz
  change f (B z (A z v)) * l (D z w) = f (C z v) * l (B z w)
  rw [← hc z hz]
  exact simple_minor (τ := κ) (σ := σ z) (δ := δ z) hG ht ha
    (mkHom (B z).toLinearMap ((B z).isIntertwining _ _) (hb z hz))
    (mkHom (D z).toLinearMap ((D z).isIntertwining _ _) (hd z hz)) (A z v) w f l

end Langlands.HarishChandra
