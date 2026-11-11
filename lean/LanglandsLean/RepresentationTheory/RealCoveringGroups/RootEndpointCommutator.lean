import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The commutator of prescribed root endpoints

The home entry is `unitary_shimura.pseudospherical_weyl_invariance`.
The root-coroot integer is evaluated on the original character and
cocharacter. The prescribed square and signed conjugation identities
give the commutator in the covering group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ

open scoped Classical in
/-- The prescribed endpoint commutator is the kernel element raised to the
root-coroot integer when both squares are that element. The square test
and centrality hypotheses are the rank-one period and centrality conclusions.
The conjugation sign is the value of the original root on the original coroot.


Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem commutatorElement_root_endpoints
    {A : Grp (Over (Spec R))} (α : CharacterGroup R A) (c : CocharacterGroup R A)
    (n : ℤ) (hn : c.hom.hom ≫ α.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n)
    {E : Type*} [Group E] (x y z : E) (hz : z ^ 2 = 1)
    (hx : x ^ 2 ≠ z → x ∈ Subgroup.center E)
    (hy : y ^ 2 ≠ z → y ∈ Subgroup.center E)
    (hconj : y * x * y⁻¹ =
      if characterRealUnit α (cocharacterRealMap c (-1)) = 1 then x else x⁻¹) :
    ⁅x, y⁆ = if x ^ 2 = z ∧ y ^ 2 = z then z ^ n else 1 := by
  classical
  have hz' : z ^ (2 : ℤ) = 1 := by simpa using hz
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hz)
  by_cases h : x ^ 2 = z ∧ y ^ 2 = z
  · rw [if_pos h]
    rw [characterRealUnit_cocharacterRealMap_of_eq_zpow α c n hn] at hconj
    rcases Int.even_or_odd n with he | ho
    · obtain ⟨k, hk⟩ := he
      have hn' : n = 2 * k := by omega
      have hzpow : z ^ n = 1 := by rw [hn', zpow_mul, hz', one_zpow]
      rw [show (-1 : ℝˣ) ^ n = 1 from (show Even n from ⟨k, hk⟩).neg_one_zpow,
        if_pos rfl] at hconj
      have hc : ⁅y, x⁆ = 1 := by
        change (y * x * y⁻¹) * x⁻¹ = 1
        rw [hconj, mul_inv_cancel]
      rw [← commutatorElement_inv, hc, inv_one, hzpow]
    · obtain ⟨k, hk⟩ := ho
      have hn' : n = 2 * k + 1 := by omega
      have hzpow : z ^ n = z := by rw [hn', zpow_add, zpow_mul, hz', one_zpow, zpow_one, one_mul]
      have hne : (-1 : ℝˣ) ≠ 1 := by
        intro hu
        have hv := congrArg (Units.val : ℝˣ → ℝ) hu
        norm_num at hv
      rw [show (-1 : ℝˣ) ^ n = -1 from (show Odd n from ⟨k, hk⟩).neg_one_zpow,
        if_neg hne] at hconj
      have hc : ⁅y, x⁆ = z := by
        change (y * x * y⁻¹) * x⁻¹ = z
        rw [hconj, ← mul_inv_rev, ← pow_two, h.1, hzi]
      rw [← commutatorElement_inv, hc, hzi, hzpow]
  · rw [if_neg h]
    apply commutatorElement_eq_one_iff_commute.mpr
    by_cases h₁ : x ^ 2 = z
    · exact ((hy (fun h₂ ↦ h ⟨h₁, h₂⟩)).comm x).symm
    · exact (hx h₁).comm y

end Langlands.RealCoveringGroups
