import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient
import Mathlib.MeasureTheory.Group.Integral

/-! # The algebraic invariance of integration over a compact real form -/

noncomputable section

open MeasureTheory Set Filter Topology Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {L K : Type*} [Group L] [TopologicalSpace L] [CompactSpace L]
  [Group K] {G : ComplexAffineGroup K} (a : L →* K)
  (c : ∀ f : G.Coord, Continuous (fun k ↦ G.point (a k) f))

variable [MeasurableSpace L] [BorelSpace L] [MeasurableMul L]
  (μ : Measure L) [IsFiniteMeasure μ]
  (hd : Function.Injective (compactRestriction a c))

open Langlands.LinearAlgebraicGroups

include hd

set_option quotPrecheck false
local notation "m" => compactMean a c μ
local notation "Δ" => Coalgebra.comul (R := ℂ)
local notation "R" => G.Coord

/-- Invariance under the full algebraic group follows from the real form.

Blueprint: harish_chandra.compact_mean_invariance
-/
theorem compactMean_left [μ.IsMulLeftInvariant] (k : K) (f g : R)
    (hg : ∀ h, G.point h g = G.point (k*h) f) : m g = m f := by
  let b := TensorProduct.rid ℂ R ((m).lTensor R (Δ f))
  have hb (x : K) (u : R) (hu : ∀ y, G.point y u = G.point (x*y) f) :
      G.point x b = m u := by
    have h : TensorProduct.lid ℂ R ((G.point x).toLinearMap.rTensor R (Δ f)) = u := by
      apply G.separates
      intro y
      exact (G.contraction_coefficient _ _ (G.point y).toLinearMap).trans
        ((G.point_mul x y f).symm.trans (hu y).symm)
    rw [← h]
    exact (G.contraction_coefficient _ (G.point x).toLinearMap m).symm
  have he : b = algebraMap ℂ R (m f) := by
    apply hd
    apply ContinuousMap.ext
    intro x
    change G.point (a x) b = G.point (a x) (algebraMap ℂ R (m f))
    rw [(G.point (a x)).commutes]
    obtain ⟨u,hu,_⟩ := Orbit.invariant_value G (0 : G.Lie) f (a x)
    rw [hb (a x) u hu]
    change (∫ y, G.point (a y) u ∂μ) = (∫ y, G.point (a y) f ∂μ)
    simp_rw [hu,← map_mul]
    exact integral_mul_left_eq_self (fun y ↦ G.point (a y) f) x
  rw [← hb k g hg,he,(G.point k).commutes]
  rfl

attribute [local instance] counitAlgebra in
/-- Integration annihilates each invariant derivation on regular functions.

Blueprint: harish_chandra.compact_mean_invariance
-/
theorem compactMean_derivative [μ.IsMulRightInvariant] (Y : G.Lie) (f : R) :
    m (Y.val f) = 0 := by
  let b := TensorProduct.lid ℂ R ((m).rTensor R (Δ f))
  have he : b = algebraMap ℂ R (m f) := by
    apply hd
    apply ContinuousMap.ext
    intro x
    change (G.point (a x)).toLinearMap b = G.point (a x) (algebraMap ℂ R (m f))
    unfold b
    rw [G.contraction_coefficient,(G.point (a x)).commutes]
    change (∫ y, G.point (a y) (TensorProduct.rid ℂ R
      ((G.point (a x)).toLinearMap.lTensor R (Δ f))) ∂μ) = ∫ y, G.point (a y) f ∂μ
    simp_rw [← G.point_mul,← map_mul]
    exact integral_mul_right_eq_self (fun y ↦ G.point (a y) f) x
  have h₀ : TensorProduct.rid ℂ R ((G.tangent Y).lTensor R (Δ f)) = Y.val f := by
    change extendIdentityDerivation ℂ R (evaluateDerivationAtIdentity ℂ R Y.val) f = Y.val f
    rw [extend_evaluateDerivationAtIdentity _ _ Y.val Y.property]
  have h₁ : G.tangent Y b = m (Y.val f) := by
    unfold b
    rw [G.contraction_coefficient,h₀]
  rw [← h₁,he]
  change Coalgebra.counit («R» := ℂ) (Y.val (algebraMap ℂ R (m f))) = 0
  rw [Derivation.map_algebraMap,map_zero]

end Langlands.HarishChandra.Jacquet
