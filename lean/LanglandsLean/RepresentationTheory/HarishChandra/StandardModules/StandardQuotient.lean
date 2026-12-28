import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CanonicalDual
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeTraces
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LongParabolic

/-! # The simple quotient with canonical contragredient -/

open scoped TensorProduct

noncomputable section

open MeasureTheory LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic HarishChandra.PairInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p q l g E N : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  [MeasurableSpace N] [TopologicalSpace N] [One N]
  (P : HarishChandraPair K g) {Q : HarishChandraPair H l}
  (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) (j' : q →ₗ⁅ℂ⁆ g)
  (r : p →ₗ⁅ℂ⁆ l) (r' : q →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (t' : l →ₗ⁅ℂ⁆ q)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]

set_option quotPrecheck false
local notation "I" => (Parabolic.induction r' ν τ d P i j')
local notation "O" => (Parabolic.induction r ν τ d P i j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "M" => (joint τ (action r ν d))
local notation "J" => (inclusion i j)
local notation "F" => (finitePart (I).compact.dual).toSubmodule
local notation "Xdual" => (joint (dual (I).compact) (dualLie (I).compatible))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
local notation "D₋" => (Parabolic.induction r' (dualCharacter ν) (dual τ) (dualLie hτ) P i j')
local notation "q₀" => (compact_evaluation P i j' r' ν τ d)
local notation "q₁" => (compact_evaluation P i j' r' (dualCharacter ν) (dual τ) (dualLie hτ))

/-- Algebraic duality and the simple quotient theorem with the open
cell estimates stated separately. Neither the intertwining operator
nor an identification of the finite contragredient is assumed.

Blueprint: unitary_shimura.standard_quotient
-/
theorem standard_quotient (hadm : Q.group.FiniteMultiplicities τ)
    (φ : P.group.Coord →ₐ[ℂ] Q.group.Coord)
    (hi : ∀ k a, Q.group.point k (φ a) = P.group.point (i k) a)
    (u : g →ₗ[ℂ] q) (s : g →ₗ[ℂ] P.group.Lie) (ht' : ∀ Z, r' (t' Z) = Z)
    (hs : ∀ X, X = j' (u X) + P.embedding (s X)) (hu : ∀ A, u (j' A) = A)
    (hc : ∀ X Z, s (P.embedding Z) = 0 → s (P.embedding ⁅s X,Z⁆) = ⁅s X,Z⁆)
    (hg : ∀ X, LinearMap.trace ℂ g (ad ℂ g X) = 0)
    (hk : ∀ Z, LinearMap.trace ℂ P.group.Lie (ad ℂ P.group.Lie Z) = 0)
    (hl : ∀ Z, LinearMap.trace ℂ l (ad ℂ l Z) = 0)
    (hx : ∀ Y Z, j' Y = P.embedding Z → ∃ A, r' Y = Q.embedding A ∧
      ν (r' Y) = 0 ∧ halfTrace r' Y = 0 ∧ ∀ f, Q.group.tangent A (φ f) = P.group.tangent Z f)
    (hy : ∀ k Y, ∃ W, j' W = P.adjoint (i k) (j' Y) ∧ r' W = Q.adjoint k (r' Y) ∧
      ν (r' W) = ν (r' Y) ∧ halfTrace r' W = halfTrace r' Y)
    (ht : ∀ Z, r (t Z) = Z) (hj : ∀ Z, j (t Z) = j' (t' Z))
    (e₀ : (p × r'.ker) ≃ₗ[ℂ] g) (he₀ : ∀ A (B : r'.ker), e₀ (A,B) = j A + j' B.val)
    (a : p) (ha : ∀ k, P.adjoint (i k) (j a) = j a) (ha' : ∀ Z, ⁅a, t Z⁆ = 0)
    (hneg : LinearMap.ker r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅a, Y⁆ = (c : ℂ) • Y}) :
    ∃ b : Representation.Equiv (D₋).obj.ρ Xdual,
      (∀ R : Module.Dual ℂ ((D₋).obj ⊗[ℂ] (I).obj),
        (∀ w v, R (w ⊗ₜ[ℂ] v) = (q₁ w).val (q₀ v)) →
          ∀ z ∈ ((D₋).compact.tprod (I).compact).invariants,
            TensorProduct.lift ((F).subtype.comp b.toLinearMap) z = R z) ∧
      ∀ {m : (I).obj →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ} {w : ℝ → ℂ} {μ : Measure N}
        {c : ℝ → N → N} {B : (I).obj → F → N → N → ℂ},
      IsAnalyticCoefficient ((I).differential (j a)) (F).subtype.flip m →
      OpenCellFormula m w μ c B →
      (∀ f, q₁ (b.symm f) = 0 → ∀ v, ∀ᵐ n ∂μ, B v f n 1 = 0) →
      (∃ v f, (∫ n, B v f n 1 ∂μ) ≠ 0) →
      harishChandra P I ∧
      ∃ T : IntertwiningMap X₊ (space P J M).toRepresentation,
        (∀ v f, (q₁ (b.symm f)).val (evaluation P J M (T v)) = ∫ n, B v f n 1 ∂μ) ∧
        (∀ T' : IntertwiningMap X₊ (space P J M).toRepresentation,
          (∀ v f, (q₁ (b.symm f)).val (evaluation P J M (T' v)) = ∫ n, B v f n 1 ∂μ) → T' = T) ∧
        IsGreatest {S : Subrepresentation X₊ | S ≠ ⊤} (T.ker _ _) ∧
        (T.range _ _).toRepresentation.IsIrreducible ∧
        (∀ C : Subrepresentation X₊, C ≠ ⊤ →
          ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0) ∧
        harishChandra P (GK.submodule (X := O) (T.range _ _)) ∧
        ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
          (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
          ∀ q : IntertwiningMap X₊ π, Function.Surjective q →
            ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
              ∀ v, (α (q v)).val = T v := by
  have := P.finite
  have hr := halfTrace_opposite j j' r r' t t' ht hj e₀ he₀ hg hl
  obtain ⟨b, hb⟩ := canonical_dual P i j' r' t' ν hτ hadm φ hi u s ht' hs hu hc hg hk hl hx hy
  obtain ⟨δ, hδe, hδ⟩ := dual_morphism P (inclusion i j')
    (joint (dual τ) (action r' (dualCharacter ν) (dualLie hτ))) b
  have hd (f : F) : δ f = q₁ (b.symm f) := hδe f
  have hi' := regular_restriction (G := P.group) (D := Q.group) i φ hi
  have hsum (U : g) : ∃ A Z, U = j' A + P.embedding Z := ⟨_, _, hs U⟩
  refine ⟨b, hb, ?_⟩
  intro m w μ c B hm ho hz hne
  have hze : ∀ f, dualEvaluation (I).compatible i j' r' ν hτ δ f = 0 →
      ∀ v, ∀ᵐ n ∂μ, B v f n 1 = 0 := by
    intro f hf
    apply hz
    rw [← hd]
    exact Subtype.ext hf
  obtain ⟨hfin, T, hT, huni, hker, him, hmul, hhc, hq⟩ :=
    long_parabolic P i j j' r r' t t' ν hτ δ ht ht' hj hr hi' hsum hadm a ha ha' hneg
      hδ hm ho hze hne
  refine ⟨hfin, T, ?_, ?_, hker, him, hmul, hhc, hq⟩
  · intro v f
    rw [← hd]
    exact hT v f
  · intro T' h
    apply huni
    intro v f
    have hv := h v f
    rw [← hd] at hv
    exact hv

end Langlands.RealCoveringGroups
