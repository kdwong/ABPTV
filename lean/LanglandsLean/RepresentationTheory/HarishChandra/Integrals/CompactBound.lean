import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrable majorants on compact orbits -/

noncomputable section

open MeasureTheory Filter

namespace Langlands.RealCoveringGroups

variable {K R V W N : Type*} [Group K] [TopologicalSpace R] [CompactSpace R]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [MeasurableSpace N] (μ : Measure N)
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  (u : R → K) (hc : ∀ f, G.Regular f → Continuous (f ∘ u))

include hc

/-- A majorant for each fixed vector suffices for the entire compact orbit.
The point of the compact space can vary with the integration variable.

Blueprint: unitary_shimura.compact_bound
-/
theorem compact_orbit_bound (hr : G.IsRational ρ)
    (T : ℝ → N → Module.Dual ℂ V)
    (hT : ∀ x, ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖T t n x‖ ≤ b n)
    (v : V) (k : ℝ → N → R) :
    ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖T t n (ρ (u (k t n)) v)‖ ≤ b n := by
  classical
  obtain ⟨U, hv, hU⟩ := hr.1 v
  let j := U.toSubmodule.subtype
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.toSubmodule.subtype_injective)
  let a := Module.finBasis ℂ U.toSubmodule
  let q := fun i ↦ (a.coord i).comp p
  have he (r : R) : ρ (u r) v = ∑ i, q i (ρ (u r) v) • j (a i) := by
    let x : U.toSubmodule := ⟨ρ (u r) v, U.apply_mem_toSubmodule _ hv⟩
    have hx : p (ρ (u r) v) = x := LinearMap.congr_fun hp x
    simp only [q, LinearMap.comp_apply, hx, Module.Basis.coord_apply]
    change j x = ∑ i, a.repr x i • j (a i)
    simpa only [map_sum, map_smul] using congrArg j (a.sum_repr x).symm
  choose C hC using fun i ↦ isCompact_univ.exists_bound_of_continuousOn
    (hc _ (hr.2 v (q i))).continuousOn
  choose d hd hm using fun i ↦ hT (j (a i))
  refine ⟨fun n ↦ ∑ i, C i * d i n,
    integrable_finsetSum _ (fun i _ ↦ (hd i).const_mul (C i)), ?_⟩
  filter_upwards [eventually_all.mpr hm] with t ht
  filter_upwards [ae_all_iff.mpr ht] with n hn
  rw [he, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, norm_smul]
  have hi : ‖q i (ρ (u (k t n)) v)‖ ≤ C i := hC i (k t n) (Set.mem_univ _)
  exact mul_le_mul hi (hn i) (norm_nonneg _) ((norm_nonneg _).trans hi)

/-- An integrable majorant for each pair of fixed vectors suffices for
a bilinear expression with independent compact translates.

Blueprint: unitary_shimura.compact_bound
-/
theorem compact_pair_bound (hr : G.IsRational ρ) (hs : G.IsRational τ)
    (T : ℝ → N → V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hT : ∀ x y, ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖T t n x y‖ ≤ b n)
    (v : V) (w : W) (k l : ℝ → N → R) :
    ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖T t n (ρ (u (k t n)) v) (τ (u (l t n)) w)‖ ≤ b n := by
  exact compact_orbit_bound μ u hc hr (fun t n ↦ (T t n).flip (τ (u (l t n)) w))
    (fun x ↦ compact_orbit_bound μ u hc hs (fun t n ↦ T t n x) (hT x) w l) v k

end Langlands.RealCoveringGroups
