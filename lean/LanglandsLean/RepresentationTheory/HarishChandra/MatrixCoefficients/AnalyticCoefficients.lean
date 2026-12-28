import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! # Analytic coefficients along a real split direction -/

noncomputable section

open Filter
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {V F : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  {A : Module.End ℂ V} {b : V →ₗ[ℂ] F →ₗ[ℂ] ℂ} {m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ}

/-- For the one-parameter subgroup with generator A, the infinitesimal
characterization of m with its prescribed pairing at zero.

Blueprint: unitary_shimura.analytic_coefficients
-/
structure IsAnalyticCoefficient (A : Module.End ℂ V) (b : V →ₗ[ℂ] F →ₗ[ℂ] ℂ)
    (m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ) : Prop where
  analytic : ∀ v f, AnalyticOnNhd ℝ (m v f) Set.univ
  zero : ∀ v f, m v f 0 = b v f
  diff : ∀ v f t, HasDerivAt (m v f) (m (A v) f t) t

namespace IsAnalyticCoefficient

private theorem zero_of_derivatives {z : ℝ → ℂ} (ha : AnalyticOnNhd ℝ z Set.univ)
    (hz : ∀ n, iteratedDeriv n z 0 = 0) : z = 0 := by
  apply ha.eq_of_eventuallyEq (g := 0) (fun _ _ ↦ analyticAt_const) (z₀ := 0)
  apply analyticOrderAt_eq_top.mp
  apply ENat.eq_top_iff_forall_ge.mpr
  exact fun _ ↦ (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (ha 0 (Set.mem_univ _))).mpr fun i _ ↦ hz i

variable (h : IsAnalyticCoefficient A b m)

include h

/-- Vanishing of all infinitesimal coefficients implies vanishing on the
whole one-parameter subgroup.

Blueprint: unitary_shimura.analytic_coefficients
-/
theorem vanish (v : V) (f : F) (hz : ∀ n : ℕ, b ((A ^ n) v) f = 0) : m v f = 0 := by
  apply zero_of_derivatives (h.analytic v f)
  intro n
  have he : iteratedDeriv n (m v f) = m ((A ^ n) v) f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih, pow_succ', Module.End.mul_apply]
      exact funext fun t ↦ (h.diff _ f t).deriv
  rw [he, h.zero, hz]

/-- The conjugation formula follows from its infinitesimal version.

Blueprint: unitary_shimura.analytic_coefficients
-/
theorem commute (Y : Module.End ℂ V) (r : ℝ)
    (hY : ∀ v, A (Y v) = Y (A v) + (r : ℂ) • Y v)
    (f f' : F) (hb : ∀ v, b (Y v) f = b v f') (v : V) (t : ℝ) :
    m (Y v) f t = (Real.exp (r * t) : ℂ) * m v f' t := by
  let e : ℝ → ℂ := fun t ↦ Real.exp (r * t)
  let z : V → ℝ → ℂ := fun x u ↦ m (Y x) f u - e u * m x f' u
  have he (u : ℝ) : HasDerivAt e (e u * r) u := by
    simpa [e] using (((hasDerivAt_id' u).const_mul r).exp.ofReal_comp)
  have hd (x : V) : deriv (z x) = z (A x + (r : ℂ) • x) := by
    ext1 u
    have hd' := ((h.diff (Y x) f u).sub ((he u).mul (h.diff x f' u))).deriv
    change deriv (m (Y x) f - e * m x f') u = _
    rw [hd', hY]
    simp only [z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hz (n : ℕ) (x : V) : iteratedDeriv n (z x) 0 = 0 := by
    induction n generalizing x with
    | zero => simp [z, e, h.zero, hb]
    | succ n ih => rw [iteratedDeriv_succ', hd, ih]
  have ha : AnalyticOnNhd ℝ (z v) Set.univ := by
    intro u hu
    have ha : AnalyticAt ℝ e u :=
      (Complex.ofRealCLM.analyticAt _).comp
        ((analyticAt_const.mul analyticAt_id).rexp)
    exact (h.analytic _ _ _ hu).sub (ha.mul (h.analytic _ _ _ hu))
  exact sub_eq_zero.mp (congrFun (zero_of_derivatives ha (fun n ↦ hz n v)) t)

variable {s : ℝ → ℂ} {L : V → F → ℂ}
  (hl : ∀ v f, Tendsto (fun t ↦ s t * m v f t) atTop (𝓝 (L v f)))

include hl

/-- Covariance of the leading term for endomorphisms commuting with A.

Blueprint: unitary_shimura.analytic_coefficients
-/
theorem limit_commute (Y : Module.End ℂ V) (hY : ∀ v, A (Y v) = Y (A v))
    (f f' : F) (hb : ∀ v, b (Y v) f = b v f') (v : V) : L (Y v) f = L v f' := by
  have he (t : ℝ) : m (Y v) f t = m v f' t := by
    simpa using h.commute Y 0 (by simp [hY]) f f' hb v t
  have ht := hl (Y v) f
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht (hl v f')

/-- Every contracted root space acts trivially on the leading term.

Blueprint: unitary_shimura.analytic_coefficients
-/
theorem limit_negative (Y : Module.End ℂ V) (r : ℝ) (hr : r < 0)
    (hY : ∀ v, A (Y v) = Y (A v) + (r : ℂ) • Y v)
    (f f' : F) (hb : ∀ v, b (Y v) f = b v f') (v : V) : L (Y v) f = 0 := by
  have he : Tendsto (fun t ↦ (Real.exp (r * t) : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def, id_eq] using (Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr))
  have ht := he.mul (hl v f')
  rw [zero_mul] at ht
  apply tendsto_nhds_unique (hl (Y v) f)
  refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [h.commute Y r hY f f' hb]
  ring

end IsAnalyticCoefficient

end Langlands.RealCoveringGroups
