import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Lifting intertwiners for compact representations

The home node is `unitary_shimura.compact_intertwiner_lifting`.
The lift is obtained by averaging the conjugates of a linear lift with
respect to normalized Haar measure.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContRepresentation

namespace Langlands.RealCoveringGroups

/-- A continuous linear lift of an intertwiner for a compact group can be
replaced by a continuous intertwining lift.

Blueprint: unitary_shimura.compact_intertwiner_lifting
-/
theorem exists_intertwining_lift_of_compact
    {K U V W : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (τ : ContRepresentation ℂ K U) (ρ : ContRepresentation ℂ K V)
    (σ : ContRepresentation ℂ K W)
    (hτ : Continuous τ) (hρ : Continuous ρ)
    (q : ρ →ⁱL σ) (f : τ →ⁱL σ) (ℓ : U →L[ℂ] V)
    (hℓ : ∀ u, q (ℓ u) = f u) :
    ∃ a : τ →ⁱL ρ, ∀ u, q (a u) = f u := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  have hμ : μ Set.univ = 1 := by
    simpa only [μ, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))
  let A (k : K) : U →L[ℂ] V := (ρ k).comp (ℓ.comp (τ k⁻¹))
  have hA : Continuous A := hρ.clm_comp ((hτ.comp continuous_inv).const_clm_comp ℓ)
  have hAI := hA.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace A)
  let a : U →L[ℂ] V := ∫ k, A k ∂μ
  have hcancel (k : K) (u : U) : τ k (τ k⁻¹ u) = u := by
    change (τ k * τ k⁻¹) u = u
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hinv (g : K) : (ρ g).comp (a.comp (τ g⁻¹)) = a := by
    let L : (U →L[ℂ] V) →L[ℂ] (U →L[ℂ] V) :=
      (ContinuousLinearMap.compL ℂ U V V (ρ g)).comp
        ((ContinuousLinearMap.compL ℂ U U V).flip (τ g⁻¹))
    change L a = a
    rw [← L.integral_comp_comm hAI]
    have hshift (k : K) : L (A k) = A (g * k) := by
      change (ρ g).comp (((ρ k).comp (ℓ.comp (τ k⁻¹))).comp (τ g⁻¹)) = _
      simp only [A, map_mul, mul_inv_rev, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc]
    simp_rw [hshift, integral_mul_left_eq_self]
    rfl
  refine ⟨⟨a, fun g ↦ ?_⟩, ?_⟩
  · ext u
    change a (τ g u) = ρ g (a u)
    have hh := DFunLike.congr_fun (hinv g) (τ g u)
    have hc : τ g⁻¹ (τ g u) = u := by simpa using hcancel g⁻¹ u
    simpa only [ContinuousLinearMap.comp_apply, hc] using hh.symm
  · have hqA (k : K) : q.toContinuousLinearMap.comp (A k) = f.toContinuousLinearMap := by
      ext u
      change q (ρ k (ℓ (τ k⁻¹ u))) = f u
      rw [q.isIntertwining, hℓ, ← f.isIntertwining, hcancel]
    let L := ContinuousLinearMap.compL ℂ U V W q.toContinuousLinearMap
    have hqa : q.toContinuousLinearMap.comp a = f.toContinuousLinearMap := by
      change L a = _
      rw [← L.integral_comp_comm hAI]
      simp only [L, ContinuousLinearMap.compL_apply, hqA, integral_const, measureReal_def,
        hμ, ENNReal.toReal_one, one_smul]
    intro u
    exact DFunLike.congr_fun hqa u

end Langlands.RealCoveringGroups
