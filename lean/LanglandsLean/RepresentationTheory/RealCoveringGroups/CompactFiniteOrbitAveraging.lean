import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import Mathlib.RepresentationTheory.Invariants
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Compact means in the original smooth locally finite representation

Integrate inside an original finite-dimensional smooth invariant subspace
containing the original vector. The resulting vector is returned in the
original ambient fixed space. Its values under all original invariant
scalar functionals agree with those of the original vector.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- An original vector has a compact fixed mean preserving every
original invariant scalar functional. Only its original finite-dimensional
orbit subspace receives the norm used to form the integral.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compact_fixed_mean_preserving_invariant_functionals
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [ChartedSpace H K] [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V]
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ) (x : V) :
    ∃ a : ρ.invariants, ∀ l : V →ₗ[ℂ] ℂ,
      (∀ (k : K) (v : V), l (ρ k v) = l v) → l (a : V) = l x := by
  obtain ⟨S, hx, hS, hSs⟩ := hρ x
  let := hS
  let W := Fin (Module.finrank ℂ S.toSubmodule) → ℂ
  let e : S.toSubmodule ≃ₗ[ℂ] W := (Module.finBasis ℂ S.toSubmodule).equivFun
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  have hμ : μ Set.univ = 1 := by
    simpa only [μ, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))
  let xS : S.toSubmodule := ⟨x, hx⟩
  let f : K → W := fun k ↦ e (S.toRepresentation k xS)
  have hsc := (isSmoothFiniteRepresentation_iff_contMDiff hS S.toRepresentation e).mp hSs
  have hfc : Continuous f := (hsc xS).continuous
  have hfi : Integrable f μ :=
    hfc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace f)
  let aW : W := ∫ k, f k ∂μ
  let aS : S.toSubmodule := e.symm aW
  have hfix (g : K) : S.toRepresentation g aS = aS := by
    let L : W →L[ℂ] W :=
      (e.toLinearMap.comp ((S.toRepresentation g).comp e.symm.toLinearMap)).toContinuousLinearMap
    apply e.injective
    change e (S.toRepresentation g (e.symm aW)) = e (e.symm aW)
    rw [e.apply_symm_apply]
    change L (∫ k, f k ∂μ) = ∫ k, f k ∂μ
    rw [← L.integral_comp_comm hfi]
    have hshift (k : K) : L (f k) = f (g * k) := by
      change e (S.toRepresentation g (e.symm (e (S.toRepresentation k xS)))) =
        e (S.toRepresentation (g * k) xS)
      rw [e.symm_apply_apply, map_mul, Module.End.mul_apply]
    simp_rw [hshift]
    exact integral_mul_left_eq_self f g
  let a : ρ.invariants := ⟨(aS : V), fun g ↦ congrArg Subtype.val (hfix g)⟩
  refine ⟨a, ?_⟩
  intro l hl
  let lW : W →L[ℂ] ℂ :=
    ((l.comp S.toSubmodule.subtype).comp e.symm.toLinearMap).toContinuousLinearMap
  have hscalar (k : K) : lW (f k) = l x := by
    change l ((e.symm (e (S.toRepresentation k xS)) : S.toSubmodule) : V) = l x
    rw [e.symm_apply_apply]
    exact hl k x
  change lW (∫ k, f k ∂μ) = l x
  rw [← lW.integral_comp_comm hfi]
  simp only [hscalar, integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]

end Langlands.RealCoveringGroups
