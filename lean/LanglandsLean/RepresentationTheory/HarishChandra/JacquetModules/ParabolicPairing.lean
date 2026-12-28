import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PairedExponents
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetOrdinary

/-! # Ordinary opposite exponents for parabolic restriction -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Parabolic

open Jacquet
attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  (h : IsGKModule P ρ σ) {χ : ℂ}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1700000 in
/-- The two ordinary parabolic restrictions being Harish-Chandra,
together with the individual pairings on Jacquet modules, suffice
for comparison of every ordinary exponent.

Blueprint: harish_chandra.parabolic_pairing
-/
theorem Opposite.ordinary_comparison (ho : Opposite A B a)
    (hp : ∀ C : Subrepresentation (joint ρ σ),
      let X := GK.submodule (X := ofActions h) C
      let D := contragredient X.compatible
      let U := B.coinvariants X.compatible
      let W := A.coinvariants D
      IsHarishChandraModule Q U.compact U.differential ∧
      IsHarishChandraModule Q W.compact W.differential ∧
      GradedPairing (positive_stable X.differential (B.positive_eigen (-a)))
        (positive_stable (dualLie X.compatible) (A.positive_eigen a))) :
    OppositeExponents h (B.positiveDirections (-a)) (A.positiveDirections a) (e.b a) χ := by
  have hM := B.positive_eigen (-a)
  rw [map_neg] at hM
  apply OppositeExponents.of_pairing h hM (A.positive_eigen a)
  intro C
  let X := GK.submodule (X := ofActions h) C
  obtain ⟨hu,hw,hl⟩ := hp C
  have h₁ := B.coinvariants_polynomial X.compatible hu ho.symm.fixed ho.symm.central
  have h₂ := A.coinvariants_polynomial (contragredient X.compatible) hw ho.fixed ho.central
  rw [← ho.symm.filtration_eq X.differential,map_neg e.b] at h₁
  rw [← ho.filtration_eq (dualLie X.compatible)] at h₂
  refine ⟨h₁,h₂,?_⟩
  simpa only [map_neg e.b] using hl

end Langlands.HarishChandra.Parabolic
