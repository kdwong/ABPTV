import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Algebraic differentiation on a compact exponential path -/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H C K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [TopologicalSpace C] [ChartedSpace H C] [LieGroup I ∞ C]
  [BoundarylessManifold I C] [T2Space C] [CompactSpace C]
  [Group K] {G : ComplexAffineGroup K} {r : C →* K}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The left-invariant algebraic derivation is the velocity of right multiplication
by the one-parameter subgroup.

Blueprint: unitary_shimura.compact_curve_derivative
-/
theorem IsCompactRealForm.exponential_derivative (h : IsCompactRealForm I G r)
    (Y : GroupLieAlgebra I C) (D : G.Lie)
    (hd : ∀ f, G.tangent D f = mfderiv I 𝓘(ℝ, ℂ) (fun k ↦ G.point (r k) f) 1 Y)
    (k : C) (t : ℝ) (f : G.Coord) :
    HasDerivAt (fun s : ℝ ↦ G.point (r (k * lieGroupExp (I := I) (s • Y))) f)
      (G.point (r (k * lieGroupExp (I := I) (t • Y))) (D.val f)) t := by
  let c := k * lieGroupExp (I := I) (t • Y)
  obtain ⟨g,hg,he⟩ := HarishChandra.Orbit.invariant_value G D f (r c)
  let m := fun x : C ↦ G.point (r x) g
  have hm : HasMFDerivAt I 𝓘(ℝ, ℂ) m (LieGroups.lieExp ((0 : ℝ) • Y))
      (mfderiv I 𝓘(ℝ, ℂ) m 1) := by
    rw [zero_smul,LieGroups.lieExp_zero]
    exact ((h.smooth g).mdifferentiableAt (x := (1 : C)) (by simp)).hasMFDerivAt
  have h₀ := (hm.comp (0 : ℝ)
    (LieGroups.lieExp_smul_hasMFDerivAt_zero Y)).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun s : ℝ ↦ m (lieGroupExp (I := I) (s • Y)))
    (mfderiv I 𝓘(ℝ, ℂ) m 1 ((1 : ℝ) • Y)) 0 at h₀
  rw [one_smul,← hd g,he] at h₀
  have h₁ := HasDerivAt.comp_sub_const t t (show HasDerivAt
    (fun s : ℝ ↦ m (lieGroupExp (I := I) (s • Y))) (G.point (r c) (D.val f)) (t - t)
    by rw [sub_self]; exact h₀)
  have hh : (fun s : ℝ ↦ m (lieGroupExp (I := I) ((s-t) • Y))) =
      fun s : ℝ ↦ G.point (r (k * lieGroupExp (I := I) (s • Y))) f := by
    funext s
    unfold m
    rw [hg,← map_mul]
    unfold c
    rw [mul_assoc,← lieGroupExp_smul_add,add_sub_cancel]
  rw [hh] at h₁
  exact h₁

end Langlands.RealCoveringGroups
