import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.StagedWeights
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedPullback
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CokernelInduction

/-! # The extremal ordinary exponent under an adjacent morphism -/

noncomputable section

open RootPairing TauCeti LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {J R : Set ι} [Fintype J] [Fintype R] {ξ : X} {x : X →ₗ[ℝ] ℝ}
  (hξ : IsParabolicallyPositive P₀ b J (P₀.toLinearMap ξ))
  (hx : ∀ i, b.IsPos i → 0 ≤ x (P₀.root i))
  (hx' : ∀ i ∈ b.support, i ∉ J → 0 < x (P₀.root i))
  {χ : ℂ} (Δ : P₀.weylGroup → ℝ)

variable {H₀ H K p r m l g E V Z : Type*} [Group H₀] [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing r] [LieAlgebra ℂ r]
  [LieRing m] [LieAlgebra ℂ m] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {M : HarishChandraPair H₀ m}
  {e : PairEmbedding Q P} {e' : PairEmbedding M Q}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e p) (B : Splitting e' r)
  (ν : LieCharacter ℂ l) (μ : LieCharacter ℂ m)
  {τ : Representation ℂ H₀ E} {d : m →ₗ⁅ℂ⁆ Module.End ℂ E} [(joint τ d).IsIrreducible]
  {σ : Representation ℂ H V} {ρ : l →ₗ⁅ℂ⁆ Module.End ℂ V}
  {π : Representation ℂ H Z} {δ : l →ₗ⁅ℂ⁆ Module.End ℂ Z}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction B.r μ τ d Q e'.i B.j)
local notation "ε" => (compact_evaluation Q e'.i B.j B.r μ τ d)
local notation "O" => (Parabolic.induction A.r ν π δ P e.i A.j)
local notation "T" => (Parabolic.induction A.r ν (I).compact (I).differential P e.i A.j)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hξ hx hx'

set_option maxHeartbeats 2150000 in
/-- Induce a nonzero map into the inner induction. The two Bruhat
filtrations imply injectivity on the outer ordinary eigenforms.

Blueprint: unitary_shimura.adjacent_pullback
-/
theorem adjacent_pullback (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z)
    (hν₀ : ∀ U, ν (Q.embedding U) = 0) (h : IsGKModule Q σ ρ)
    (f : Hom σ ρ (I).compact (I).differential) (hf : f ≠ 0)
    (q : Hom (I).compact (I).differential π δ) (hex : Function.Exact f q)
    (hq : Function.Surjective q)
    (a : P₀.weylGroup → r) (L : Set l) {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)}
    (hi : ∀ w, (∀ i ∈ R, b.IsPos (P₀.weylGroupToPerm w i)) →
      HasWeightFiltration ((I).differential (B.j (a w))) ((I).differential '' L)
        (LinearMap.ker (ε).toLinearMap) (innerWeights P₀ b J R ξ x χ Δ w))
    (ho : HasWeightFiltration ((O).obj.ρ u) ((O).obj.ρ '' N) ⊤
      (outerWeights P₀ b R Δ fun w ↦ exponents (δ (B.j (a w))) (δ '' L))) :
    Set.InjOn (inducedHom P e.i A.j A.r ν f).toLinearMap.dualMap
      (eigenforms (T).obj.ρ N u χ : Set _) := by
  apply A.induced_pullback ν hν hν₀ h (I).compatible f q hex hq ho
  apply outer_strict
  intro w hw η hη
  exact B.quotient_exponent μ f hf q hq hex.apply_apply_eq_zero (hi w hw)
    (hξ.inner_strict hx hx' hw) hη

end Langlands.RealCoveringGroups.StandardIntegral
