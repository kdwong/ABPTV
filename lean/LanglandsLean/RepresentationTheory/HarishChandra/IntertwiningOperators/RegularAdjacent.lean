import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.InducedSpecialization
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.EigenformTransport
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionExact

/-! # An adjacent morphism in the compact realization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω H K p l g V W E F : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {η : Representation ℂ H E} {π : Representation ℂ H F}
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}

open Jacquet
attribute [local instance] PairInduction.additive

set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The induced operator in a regular family, detected on ordinary
eigenforms of the canonical induction.

Blueprint: harish_chandra.regular_adjacent
-/
theorem regular_adjacent {i : H →* K} (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l)
    (ν : Ω → LieCharacter ℂ l)
    (d : Ω → l →ₗ⁅ℂ⁆ End ℂ E) (b : Ω → l →ₗ⁅ℂ⁆ End ℂ F)
    (σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V) (δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W)
    (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (hV : ∀ z, IsGKModule P ρ (σ z)) (hW : ∀ z, IsGKModule P τ (δ z))
    (ha : P.group.FiniteMultiplicities τ)
    (e : IntertwiningMap (ρ.comp i) η) (q : IntertwiningMap (τ.comp i) π)
    (he : ∀ z Y v, e (σ z (j Y) v) = action r (ν z) (d z) Y (e v))
    (hq : ∀ z Y v, q (δ z (j Y) v) = action r (ν z) (b z) Y (q v))
    (hi : ∀ v, (∀ k, q (τ k v) = 0) → v = 0)
    (hf : ∀ f, IsCompactSection P.group i π f → ∃ v, ∀ k, q (τ k v) = f k)
    (U : Hom η (d x) π (b x)) (hu : IsRegularSpecialization R S x d b U)
    (hi' : ∀ v, (∀ k, e (ρ k v) = 0) → v = 0)
    (hf' : ∀ f, IsCompactSection P.group i η f → ∃ v, ∀ k, e (ρ k v) = f k)
    {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}
    (hin : Set.InjOn (inducedHom P i j r (ν x) U).toLinearMap.dualMap
      (eigenforms (induction r (ν x) π (b x) P i j).obj.ρ N u χ : Set _)) :
    ∃ T : Hom ρ (σ x) τ (δ x), IsRegularSpecialization R S x σ δ T ∧
      Set.InjOn T.toLinearMap.dualMap (eigenforms (joint τ (δ x)) N u χ : Set _) ∧
      ∀ v, q (T v) = U (e v) := by
  obtain ⟨α,hα⟩ := equivalence_of_compact j r (ν x) (d x) hs (hV x) e (he x) hi' hf'
  obtain ⟨β,hβ⟩ := equivalence_of_compact j r (ν x) (b x) hs (hW x) q (hq x) hi hf
  let A := inducedHom P i j r (ν x) U
  let D := transport α.symm β.symm 1 A
  obtain ⟨T,hT,ht,ht'⟩ :=
    induced_specialization j r ν d b σ δ hs hV hW ha e q he hq hi hf U hu
  have hD : D = T := by
    apply ht'
    intro v
    have h : D v = β.symm (A (α v)) := one_smul ℂ _
    rw [h,← hβ,β.apply_symm_apply]
    exact (inducedHom_apply P i j r (ν x) U (α v)).trans (congrArg U (hα v))
  refine ⟨T,ht,?_,hT⟩
  rw [← hD]
  exact pullback_transport A α.symm β.symm one_ne_zero hin

end Langlands.HarishChandra.Parabolic
