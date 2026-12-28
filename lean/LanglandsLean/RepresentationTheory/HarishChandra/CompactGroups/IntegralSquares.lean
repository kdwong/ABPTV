import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.IntegralDirections
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.DifferentiatedCoefficient
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! # The square of an integral infinitesimal direction -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Casimir

variable {K : Type*} [Group K] {G : ComplexAffineGroup K} {Y : G.Lie}
  {r : ℝ}

/-- Either of the two opposite eigenvalues suffices.

Blueprint: harish_chandra.integral_squares
-/
theorem IsIntegralDirection.square_frequency (hY : IsIntegralDirection G Y)
    (hr : 0 ≤ r) (a : G.Coord) (ha : a ≠ 0)
    (he : Y.val (Y.val a) = -(r : ℂ) • a) :
    ∃ n : ℤ, Real.sqrt r = (n : ℝ) := by
  let s := Real.sqrt r
  let t := (s : ℂ) * Complex.I
  have ht : t * t = -(r : ℂ) := by
    rw [show t*t = (s : ℂ)^2 * Complex.I^2 by unfold t; ring,
      Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt hr,mul_neg_one]
  by_cases hv : Y.val a + t • a = 0
  · obtain ⟨n,hn⟩ := hY (-s) a ha (by
      rw [Complex.ofReal_neg,neg_mul,neg_smul]
      exact eq_neg_of_add_eq_zero_left hv)
    exact ⟨-n,by rw [Int.cast_neg,← hn,neg_neg]⟩
  refine hY s _ hv ?_
  change Y.val (Y.val a + t • a) = t • (Y.val a + t • a)
  rw [map_add,show Y.val (t • a) = t • Y.val a from map_smul Y.val.toLinearMap _ _,
    he,smul_add,smul_smul,ht,add_comm]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {T : End ℂ V}

/-- The coordinate ring detects the frequency of every nonzero coefficient.

Blueprint: harish_chandra.integral_squares
-/
theorem IsIntegralDirection.square_coefficient (hY : IsIntegralDirection G Y)
    (h : G.HasDifferential ρ Y T) (hr : 0 ≤ r) (v : V) (hv : v ≠ 0)
    (he : T (T v) = -(r : ℂ) • v) :
    ∃ n : ℤ, Real.sqrt r = (n : ℝ) := by
  obtain ⟨f,hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ v).mp hv)
  obtain ⟨a,ha,_⟩ := h v f
  refine hY.square_frequency hr a ?_ (G.separates fun k ↦ ?_)
  · intro h₀
    apply hf
    simpa only [h₀,map_zero,map_one,End.one_apply] using (ha 1).symm
  rw [Orbit.differentiated_coefficient h (T v) f _ (Orbit.differentiated_coefficient h v f a ha),
    he,map_smul,map_smul,map_smul,ha]

end Langlands.HarishChandra.Casimir
