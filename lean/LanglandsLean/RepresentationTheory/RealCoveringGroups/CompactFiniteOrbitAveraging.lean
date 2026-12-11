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
/-- The Haar mean of a continuous orbit in finite-dimensional coordinates
is fixed and preserves all invariant linear functionals.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compact_fixed_mean_of_continuous_orbit
    {K V : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (ρ : Representation ℂ K V) (e : V ≃ₗ[ℂ] (Fin n → ℂ)) (x : V)
    (hc : Continuous (fun k : K ↦ e (ρ k x))) :
    ∃ a : ρ.invariants, ∀ l : V →ₗ[ℂ] ℂ,
      (∀ (k : K) (v : V), l (ρ k v) = l v) → l (a : V) = l x := by
  let W := Fin n → ℂ
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  have hμ : μ Set.univ = 1 := by
    simpa only [μ, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))
  let f : K → W := fun k ↦ e (ρ k x)
  have hfi : Integrable f μ :=
    hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace f)
  let aW : W := ∫ k, f k ∂μ
  let aV : V := e.symm aW
  have hfix (g : K) : ρ g aV = aV := by
    let L : W →L[ℂ] W :=
      (e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)).toContinuousLinearMap
    apply e.injective
    change e (ρ g (e.symm aW)) = e (e.symm aW)
    rw [e.apply_symm_apply]
    change L (∫ k, f k ∂μ) = ∫ k, f k ∂μ
    rw [← L.integral_comp_comm hfi]
    have hshift (k : K) : L (f k) = f (g * k) := by
      change e (ρ g (e.symm (e (ρ k x)))) = e (ρ (g * k) x)
      rw [e.symm_apply_apply, map_mul, Module.End.mul_apply]
    simp_rw [hshift]
    exact integral_mul_left_eq_self f g
  let a : ρ.invariants := ⟨aV, hfix⟩
  refine ⟨a, ?_⟩
  intro l hl
  let lW : W →L[ℂ] ℂ :=
    (l.comp e.symm.toLinearMap).toContinuousLinearMap
  have hscalar (k : K) : lW (f k) = l x := by
    change l (e.symm (e (ρ k x))) = l x
    rw [e.symm_apply_apply]
    exact hl k x
  change lW (∫ k, f k ∂μ) = l x
  rw [← lW.integral_comp_comm hfi]
  simp only [hscalar, integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]

set_option backward.isDefEq.respectTransparency false in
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
  let e := (Module.finBasis ℂ S.toSubmodule).equivFun
  let xS : S.toSubmodule := ⟨x, hx⟩
  have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hSs
  have hc := (isSmoothFiniteRepresentation_iff_contMDiff hS S.toRepresentation e).mp hs xS
  obtain ⟨aS, ha⟩ :=
    exists_compact_fixed_mean_of_continuous_orbit S.toRepresentation e xS hc.continuous
  let a : ρ.invariants :=
    ⟨(aS.val : V), fun g ↦ congrArg Subtype.val (aS.property g)⟩
  exact ⟨a, fun l hl ↦ ha (l.comp S.toSubmodule.subtype) (fun g v ↦ hl g v.val)⟩

end Langlands.RealCoveringGroups
