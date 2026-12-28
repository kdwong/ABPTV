import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Centralizers of perturbations in a split Cartan subspace -/

noncomputable section

open Filter Topology Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type*} [LieRing g] [LieAlgebra ℂ g] [HasCentralRadical ℂ g]
  [Module.Finite ℂ g] {H a : g} (f : I → g) (hspan : Submodule.span ℂ (Set.range f) = ⊤)
  {α β : I → ℂ} (ha : ∀ i, ⁅a,f i⁆ = α i • f i) (hH : ∀ i, ⁅H,f i⁆ = β i • f i)

include hspan ha hH

/-- Away from the exceptional roots the centralizer lies in that of the perturbation.

Blueprint: harish_chandra.split_perturbation
-/
theorem commute_of_weights {t : ℂ} (ht : ∀ i, α i ≠ 0 → β i + t * α i ≠ 0)
    (y : g) (hy : ⁅y,H + t • a⁆ = 0) : ⁅y,a⁆ = 0 := by
  have hb : ⁅y,a⁆ ∈ derivedSeries ℂ g 1 := by
    rw [derivedSeries_def,derivedSeriesOfIdeal_succ,derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top a)
  have hz : Submodule.span ℂ (Set.range f) ≤ LinearMap.ker (killingForm ℂ g ⁅y,a⁆) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change killingForm ℂ g ⁅y,a⁆ (f i) = 0
    rw [killingForm,LieModule.traceForm_apply_lie_apply,ha,map_smul]
    by_cases hi : α i = 0
    · rw [hi,zero_smul]
    have h : killingForm ℂ g ⁅y,H + t • a⁆ (f i) = 0 := by rw [hy,map_zero,LinearMap.zero_apply]
    rw [killingForm,LieModule.traceForm_apply_lie_apply,add_lie,smul_lie,hH,ha,
      smul_smul,← add_smul,map_smul,smul_eq_mul] at h
    rw [(mul_eq_zero.mp h).resolve_left (ht i hi),smul_zero]
  apply Osborne.derived_separation _ hb
  intro X
  rw [killingForm,LieModule.traceForm_comm]
  exact hz (show X ∈ Submodule.span ℂ (Set.range f) from hspan.symm ▸ Submodule.mem_top)

/-- The centralizer inclusion for all sufficiently small positive perturbations.

Blueprint: harish_chandra.split_perturbation
-/
theorem eventually_commute [Finite I] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : g, ⁅y,H + (t : ℂ) • a⁆ = 0 → ⁅y,a⁆ = 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, α i ≠ 0 → β i + (t : ℂ) * α i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hb : β i = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht hi
      rw [hb,zero_add]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) hi
    have hc : Continuous (fun t : ℝ ↦ β i + (t : ℂ) * α i) := by fun_prop
    have hz := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (eventually_ne_nhds (by simpa using hb : β i + ((0:ℝ) : ℂ) * α i ≠ 0))
    exact hz.mono fun _ h _ ↦ h
  exact he.mono fun _ ht ↦ commute_of_weights f hspan ha hH ht

end Langlands.HarishChandra.Jacquet
