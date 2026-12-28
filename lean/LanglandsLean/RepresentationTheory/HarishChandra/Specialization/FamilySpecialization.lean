import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.GenericSpecialization

/-! # Specialization in the common compact realization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra.Parabolic.IsCompactFamily

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g V E : Type*} [Group K] [Group H]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {q : IntertwiningMap (ρ.comp e.i) τ} {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {σ δ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (h' : IsCompactFamily P B.j B.r ν (fun _ ↦ d) δ q)
  (ha : Q.group.FiniteMultiplicities τ)
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
  {S : Set ℂ} (hS : S.Infinite) {x : ℂ} (hx : x ∉ S)
  (hgen : IsFinitelyGeneratedLieAction (σ x))
  (hsim : ∀ z ∈ S, (joint ρ (σ z)).IsIrreducible)
  (hex : ∀ z ∈ S, ∃ T : Hom ρ (σ z) ρ (δ z), T ≠ 0)

include h h' ha hν hS hx hgen hsim hex

/-- Existence after scalar normalization of the generic morphisms.

Blueprint: harish_chandra.family_specialization
-/
theorem specialize :
    let R := Algebra.adjoin ℂ (Set.range (fun a : Module.Dual ℂ ℂ ↦ (a : ℂ → ℂ)))
    ∃ T : Hom ρ (σ x) ρ (δ x), T ≠ 0 ∧ IsRegularSpecialization R S x σ δ T :=
  generic_specialization e.i (regular_restriction e.i e.pull e.point) Q.reductive ha
    q.toLinearMap (q.isIntertwining _ _) h.separates ν hν d
    A.j A.r A.sum σ h.compatible h.parabolic B.j B.r B.sum δ h'.compatible h'.parabolic
    S hS x hx hgen hsim hex

/-- If the morphisms at the special parameter form a line, any generator occurs.

Blueprint: harish_chandra.family_specialization
-/
theorem regular_of_line (T : Hom ρ (σ x) ρ (δ x))
    (ht : ∀ U : Hom ρ (σ x) ρ (δ x), ∃! c : ℂ, U = c • T) :
    let R := Algebra.adjoin ℂ (Set.range (fun a : Module.Dual ℂ ℂ ↦ (a : ℂ → ℂ)))
    IsRegularSpecialization R S x σ δ T := by
  obtain ⟨U,hn,hu⟩ := specialize h h' ha hν hS hx hgen hsim hex
  obtain ⟨c,rfl,_⟩ := ht U
  have hc : c ≠ 0 := fun h ↦ hn (by rw [h,zero_smul])
  simpa only [inv_smul_smul₀ hc] using hu.smul c⁻¹

end Langlands.HarishChandra.Parabolic.IsCompactFamily
