import LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalMultipliers
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetPrecomposition
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalPairing

/-! # Affine action on the jets of the compact realization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l} {η : Dual ℂ g}

  {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hη : IsRegularDirection A B ν η)

set_option quotPrecheck false
local notation "M" => ((σ 1).toLinearMap - (σ 0).toLinearMap)

local notation "D₀" => ((σ 0).comp B.radicalMap)
local notation "D₁" => ((σ 1).comp B.radicalMap)
local notation "S" => ((Jet.precomposition E).comp (D₀).toLinearMap)
local notation "T" => ((Jet.precomposition E).comp ((D₁).toLinearMap - (D₀).toLinearMap))
local notation "R" => (Jet.multipliers (σ 0) P.embedding q.toLinearMap)

include h hη

/-- The invariant space of scalar multipliers for a regular direction.

Blueprint: harish_chandra.radical_action
-/
theorem IsCompactFamily.jet_space :
    (∀ X, ((D₁).toLinearMap - (D₀).toLinearMap) X ∈ R) ∧
    (∀ U ∈ R, ∃ c : ℂ, ∀ v, q (U v) = c • q v) ∧
    ∀ U ∈ R, ∀ X, ⁅D₀ X,U⁆ ∈ R := by
  refine ⟨fun X ↦ h.linear_jet hη (B.radicalMap X),fun _ hu ↦ Jet.scalar hu,?_⟩
  intro U hu X
  apply Jet.commute hu _ (B.radicalMap X)
  intro Y
  obtain ⟨W,Z,hw⟩ := A.sum Y
  exact ⟨A.j W,Z,hw,action A.r (ν 0) d W,h.parabolic 0 W⟩

/-- The nilradical acts on the space of derivatives with the given
first derivative form.

Blueprint: harish_chandra.radical_action
-/
theorem IsCompactFamily.radical_action {C : B.r.ker →ₗ[ℂ] Dual ℂ B.r.ker}
    (hc : ∀ Y X : B.r.ker, ∀ U Z, B.radicalMap Y = A.j U + P.embedding Z →
      C Y X = η ⁅P.embedding Z,B.radicalMap X⁆) :
    Jet.IsAffineAction S T q.toLinearMap C := by
  obtain ⟨ht,hr,hd⟩ := h.jet_space hη
  refine Jet.precomposition_action (D := D₀) (D' := D₁) R ht hr hd
    (fun X Y ↦ h.linear_commute hη (B.radicalMap X) (B.radicalMap Y)) ?_ ?_
  · intro X v
    change q (M (B.radicalMap X) v) = 0
    rw [h.linear_evaluation hη,hη.radical,zero_smul]
  · intro X Y v
    obtain ⟨U,Z,he⟩ := A.sum (B.radicalMap Y)
    rw [hc Y X U Z he]
    exact h.linear_slope hη Y X U Z he v

end Langlands.HarishChandra.Parabolic
