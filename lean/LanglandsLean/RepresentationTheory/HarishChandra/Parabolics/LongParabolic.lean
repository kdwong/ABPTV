import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DualEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardModuleImage

/-! # The long operator between the two normalized algebraic inductions

The parabolic with algebra q is the initial parabolic, and that with
algebra p is its opposite. Both use the same Levi representation and
the same parameter. No distinguished compact type is part of the data.
-/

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
set_option maxHeartbeats 450000

variable (δ : IntertwiningMap
  ((joint (dual (Parabolic.induction r' ν τ d P i j').compact)
    (dualLie (Parabolic.induction r' ν τ d P i j').compatible)).comp (inclusion i j'))
  (joint (dual τ) (action r' (dualCharacter ν) (dualLie hτ))))
local notation "e" => (dualEvaluation (I).compatible i j' r' ν hτ δ)

set_option maxHeartbeats 1000000 in
/-- For the actual normalized inductions, dual realization, infinitesimal
Iwasawa decomposition and the open cell hypotheses imply the unique
simple quotient theorem. Both source and image are Harish-Chandra modules.

Blueprint: unitary_shimura.long_parabolic
-/
theorem long_parabolic (ht : ∀ Z, r (t Z) = Z) (ht' : ∀ Z, r' (t' Z) = Z)
    (hj : ∀ Z, j (t Z) = j' (t' Z)) (hr : ∀ Z, halfTrace r' (t' Z) = -halfTrace r (t Z))
    (hi : ∀ f, P.group.Regular f → Q.group.Regular (f ∘ i))
    (hg : ∀ Y, ∃ X₀ Z, Y = j' X₀ + P.embedding Z)
    (ha₀ : Q.group.FiniteMultiplicities τ)
    (a : p) (ha : ∀ k, P.adjoint (i k) (j a) = j a) (ha' : ∀ Z, ⁅a, t Z⁆ = 0)
    (hs : LinearMap.ker r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅a, Y⁆ = (c : ℂ) • Y})
    (hδ : ∀ f, (∀ w, δ (Xdual w f) = 0) → f = 0)
    {m : (I).obj →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ} {s : ℝ → ℂ} {μ : Measure N}
    {c : ℝ → N → N} {B : (I).obj → F → N → N → ℂ}
    (hm : IsAnalyticCoefficient ((I).differential (j a)) (F).subtype.flip m)
    (ho : OpenCellFormula m s μ c B)
    (hz : ∀ f, e f = 0 → ∀ v, ∀ᵐ n ∂μ, B v f n 1 = 0)
    (hne : ∃ v f, (∫ n, B v f n 1 ∂μ) ≠ 0) :
    harishChandra P I ∧
    ∃ T : IntertwiningMap X₊ (space P J M).toRepresentation,
      (∀ v f, e f (evaluation P J M (T v)) = ∫ n, B v f n 1 ∂μ) ∧
      (∀ T' : IntertwiningMap X₊ (space P J M).toRepresentation,
        (∀ v f, e f (evaluation P J M (T' v)) = ∫ n, B v f n 1 ∂μ) → T' = T) ∧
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
  have hk := dualEvaluation_group (I).compatible i j' r' ν hτ δ
  have hd := dualEvaluation_lie (I).compatible i j' r' ν hτ δ j r t t' ht ht' hj hr
  have he := dualEvaluation_separates (I).compatible i j' r' ν hτ δ hδ
  obtain ⟨T, hT, hu, hker, hsimp, hmul, huniv⟩ :=
    standard_module_image (I).compatible i j r t ν τ d ht a ha ha' hs Q.reductive hi
      hτ.1 ha₀ e hk hd he hm ho hz hne
  have hfin := finite_multiplicities P i j' r' ν τ d hg hi Q.reductive ha₀
  exact ⟨⟨(I).compact, (I).differential,
    harish_chandra_of_greatest (I).compatible hfin _ hker, (I).joint_eq.symm⟩,
    T, hT, hu, hker, hsimp, hmul, harish_chandra_range (I).compatible hfin O T hker, huniv⟩

end Langlands.RealCoveringGroups
