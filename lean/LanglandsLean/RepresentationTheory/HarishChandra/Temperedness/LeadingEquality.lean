import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.AnalyticCoefficients

/-! # Matrix coefficient equality and leading terms -/

noncomputable section

open Filter
open scoped Topology

namespace Langlands.RealCoveringGroups.IsAnalyticCoefficient

variable {V F : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  {A : Module.End ℂ V} {b : V →ₗ[ℂ] F →ₗ[ℂ] ℂ} {m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ}
  (h : IsAnalyticCoefficient A b m)

include h

/-- Agreement on all powers of the infinitesimal generator determines
equality along the full real one-parameter subgroup.

Blueprint: unitary_shimura.leading_equality
-/
theorem eq (v w : V) (f g : F)
    (he : ∀ n : ℕ, b ((A ^ n) v) f = b ((A ^ n) w) g) : m v f = m w g := by
  let z := fun (x y : V) ↦ m x f - m y g
  have ha : AnalyticOnNhd ℝ (z v w) Set.univ :=
    fun t ht ↦ (h.analytic _ _ t ht).sub (h.analytic _ _ t ht)
  have hd (n : ℕ) : iteratedDeriv n (z v w) = z ((A ^ n) v) ((A ^ n) w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih, pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact funext fun t ↦ ((h.diff _ f t).sub (h.diff _ g t)).deriv
  apply sub_eq_zero.mp
  apply ha.eq_of_eventuallyEq (g := 0) (fun _ _ ↦ analyticAt_const) (z₀ := 0)
  apply analyticOrderAt_eq_top.mp
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (ha 0 (Set.mem_univ _))).mpr fun i _ ↦ ?_
  rw [hd]
  exact sub_eq_zero.mpr ((h.zero _ _).trans ((he i).trans (h.zero _ _).symm))

/-- Equality of algebraic coefficients forces equality of leading values.

Blueprint: unitary_shimura.leading_equality
-/
theorem leading_eq {s : ℝ → ℂ} {L : V → F → ℂ}
    (hl : ∀ v f, Tendsto (fun t ↦ s t * m v f t) atTop (𝓝 (L v f)))
    (v w : V) (f g : F) (he : ∀ n : ℕ, b ((A ^ n) v) f = b ((A ^ n) w) g) :
    L v f = L w g := by
  have ht := hl v f
  rw [h.eq v w f g he] at ht
  exact tendsto_nhds_unique ht (hl w g)

end Langlands.RealCoveringGroups.IsAnalyticCoefficient
