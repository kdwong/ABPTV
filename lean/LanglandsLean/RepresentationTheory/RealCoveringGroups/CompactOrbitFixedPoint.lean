import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Topology.Semicontinuity.Basic

/-! # Fixed vectors in convex hulls of compact orbits -/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- A continuous finite-dimensional linear action of a compact group has
a fixed vector in the closed convex hull of each orbit.

Blueprint: unitary_shimura.compact_orbit_fixed_point
-/
theorem exists_fixed_in_closedConvexHull {K V : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : K → V →ₗ[ℝ] V) (one : ∀ x, T 1 x = x) (mul : ∀ k g x, T k (T g x) = T (k * g) x)
    (cont : ∀ x, Continuous fun k ↦ T k x) (v : V) :
    ∃ x ∈ closedConvexHull ℝ (Set.range fun k ↦ T k v), ∀ g, T g x = x := by
  let e := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv _ ℝ).symm
  let f (k : K) (x : V) := ‖e (T k x)‖
  let r (x : V) := ⨆ k, f k x
  have hc (x : V) : Continuous fun k ↦ f k x := (e.continuous.comp (cont x)).norm
  have hb (x : V) := (isCompact_range (hc x)).bddAbove
  have hr : LowerSemicontinuous r := lowerSemicontinuous_ciSup (f := f) hb fun k ↦
    (e.continuous.comp (T k).continuous_of_finiteDimensional).norm.lowerSemicontinuous
  let S := closedConvexHull ℝ (Set.range fun k ↦ T k v)
  have hS : IsCompact S := by
    rw [show S = _ from closedConvexHull_eq_closure_convexHull]
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(isCompact_range (cont v)).totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (s := S) ⟨T 1 v, subset_closedConvexHull ⟨1, rfl⟩⟩ hS (hr.lowerSemicontinuousOn S)
  refine ⟨x, hx, fun g ↦ ?_⟩
  have hg : T g x ∈ S := by
    apply closedConvexHull_min (t := T g ⁻¹' S) ?_ (convex_closedConvexHull.linear_preimage (T g))
      (isClosed_closedConvexHull.preimage (T g).continuous_of_finiteDimensional) hx
    rintro _ ⟨k, rfl⟩
    exact subset_closedConvexHull (𝕜 := ℝ) ⟨g * k, (mul g k v).symm⟩
  by_contra hne
  let y := (1 / 2 : ℝ) • T g x + (1 / 2 : ℝ) • x
  have hy : y ∈ S := convex_closedConvexHull (a := 1 / 2) (b := 1 / 2)
    hg hx (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k, _, hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hc y).continuousOn
  have hle : r x ≤ ‖e (T k y)‖ := (hmin hy).trans (ciSup_le fun j ↦ hk (Set.mem_univ j))
  have hne' : e (T k (T g x)) ≠ e (T k x) := by
    intro h
    have he := congrArg (T k⁻¹) (e.injective h)
    simp only [mul, inv_mul_cancel, inv_mul_cancel_left, one] at he
    exact hne he
  simp only [y, map_add, map_smul] at hle
  exact (norm_combo_lt_of_ne (r := r x) (by rw [mul]; exact le_ciSup (hb x) (k * g))
    (le_ciSup (hb x) k) hne' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).not_ge hle

end Langlands.RealCoveringGroups
