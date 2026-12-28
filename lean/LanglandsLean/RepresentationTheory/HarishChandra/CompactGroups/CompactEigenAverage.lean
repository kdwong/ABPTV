import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.UniformMeanTest
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.TestVector
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactPositive
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CoefficientAverage
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.RestrictedLaplacian

/-! # A simultaneous test of compact Casimir eigenmodules -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Z₀" => (fun i ↦ σ (P.embedding (z i)))
local notation "C₀" => laplacian Z₀

open Jacquet

set_option maxHeartbeats 2800000 in
/-- Vanishing on a compact eigenmodule passes from a single average to the original form.

Blueprint: harish_chandra.compact_eigen_average
-/
theorem compact_eigen_average (M : CompactRealForm P.group z) (h : IsGKModule P ρ σ)
    (b : ℝ) (ℓ : Dual ℂ V) :
    ∃ f ∈ (finitePart ρ.dual).toSubmodule,
      ∀ (W : Subrepresentation ρ) [Module.Finite ℂ W.toSubmodule],
        ∀ c : ℝ, c ≤ b → (∀ w ∈ W, C₀ w = (c : ℂ) • w) →
          (∀ w ∈ W, f w = 0) → ∀ w ∈ W, ℓ w = 0 := by
  let : Module ℝ V := Module.restrictScalars ℝ ℂ V
  let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  let m := compactMean M.a M.continuous M.μ
  obtain ⟨a,ha⟩ := M.mean_test (B := 1 + Real.sqrt b)
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))
  refine ⟨_,finite_averages h.1 ℓ m
    (compactMean_left M.a M.continuous M.μ M.dense) a,?_⟩
  intro W hW c hc ho hf w hw
  by_contra hn
  have := Module.Finite.trans (R := ℝ) ℂ W.toSubmodule
  let r := finite_rational h.1 W
  let D (j) := (compactDifferential r (z j)).restrictScalars ℝ
  let A (k : M.L) := (W.toRepresentation (M.a k)).restrictScalars ℝ
  let q := (ℓ.comp W.toSubmodule.subtype).restrictScalars ℝ
  have hq : q ≠ 0 := fun he ↦ hn (LinearMap.congr_fun he (⟨w,hw⟩ : W.toSubmodule))
  have hd (v : W.toSubmodule) : laplacian D v = c • v := by
    apply Subtype.ext
    rw [laplacian_submodule z h W v]
    exact (ho _ v.property).trans (IsScalarTower.algebraMap_smul ℂ c v.val)
  obtain ⟨B,hi,hs⟩ := M.skew_transposes r
  obtain ⟨v,hv,hk,hk'⟩ := test_vector B A D hi hs hd hc q hq
  have he : P.group.point 1 (inverseCoefficient h.1 ℓ v.val) = q v := by
    rw [inverseCoefficient_point,inv_one,map_one,End.one_apply]
    rfl
  refine ha (inverseCoefficient h.1 ℓ v.val) (by rwa [he]) ?_ ?_ (hf v.val v.property)
  · intro k
    rw [he,inverseCoefficient_point,← map_inv]
    exact hk k⁻¹
  intro k j
  rw [he,inverseCoefficient_derivative h,norm_neg,← map_inv]
  have hD (y : W.toSubmodule) : (D j y).val = σ (P.embedding (z j)) y.val :=
    restricted_differential h W (z j) y
  have hh := hk' k⁻¹ j
  change ‖ℓ (D j (A k⁻¹ v)).val‖ ≤ _ at hh
  rw [hD] at hh
  exact hh

end Langlands.HarishChandra.Casimir
