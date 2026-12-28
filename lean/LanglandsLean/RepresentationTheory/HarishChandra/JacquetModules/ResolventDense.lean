import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! # Density of the ranges of positive resolvent denominators -/

noncomputable section

open Module Filter Topology
open scoped NNReal

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : End ℂ V} {p : Seminorm ℂ V}
    {R : ℝ} (hR : 0 < R)
    (ha : ∀ h : ℝ, 0 ≤ h → ∀ x, p x ≤ p (x + (h : ℂ) • A x))
    (hd : ∀ x, Tendsto (fun n : ℕ ↦ (R / ((n+1 : ℕ) : ℝ))^(n+1) * p ((A^(n+1)) x))
      atTop (𝓝 0))

include hR ha hd

/-- A uniform improvement of the bound for a negative eigenform.

Blueprint: harish_chandra.resolvent_dense
-/
theorem resolvent_improve {r : ℝ} (hr : 0 < r) (l : Dual ℂ V)
    (hl : ∀ v, l (A v) = -(r : ℂ) * l v)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x, ‖l x‖ ≤ C * p x) (v : V) :
    (1 + R/4 * r) * ‖l v‖ ≤ C * p v := by
  have hlim := ((hd v).const_add (p v)).const_mul C
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain _ | m := n
  · exact absurd hn (by decide)
  let k := m+1+1
  let h : ℝ := R / 4 / k
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  have hh : 0 ≤ h := by unfold h; positivity
  obtain ⟨a,ha₁,he⟩ := resolvent_eigenvalue A h hh hr.le l hl m k v
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha₁
  have hh₁ : (k : ℝ) * h = R/4 := mul_div_cancel₀ _ hk.ne'
  have heq : (2:ℝ)^k * (2*h)^k = (R/k)^k := by
    rw [← mul_pow, show 2*(2*h) = R/k by unfold h; ring]
  rw [hh₁] at ha₁
  have hb := (hc _).trans (mul_le_mul_of_nonneg_left
    (resolvent_bound A p hh (ha h hh) (m+1) k v) hC)
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha₀] at hb
  change _ ≤ C * (p v + 2^k * (2*h)^k * p ((A^k) v)) at hb
  rw [heq] at hb
  exact (mul_le_mul_of_nonneg_right ha₁ (norm_nonneg _)).trans hb

/-- There is no bounded eigenform of negative real eigenvalue.

Blueprint: harish_chandra.resolvent_dense
-/
theorem resolvent_eigen_zero {r : ℝ} (hr : 0 < r) (l : Dual ℂ V)
    (hl : ∀ v, l (A v) = -(r : ℂ) * l v)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x, ‖l x‖ ≤ C * p x) : l = 0 := by
  let a := 1 + R/4 * r
  have ha₁ : 1 < a := lt_add_of_pos_right _ (by positivity)
  have ha₀ : 0 < a := lt_trans zero_lt_one ha₁
  have hi (n : ℕ) (v : V) : ‖l v‖ ≤ (a⁻¹^n * C) * p v := by
    induction n generalizing v with
    | zero => simpa using hc v
    | succ n ih =>
      have h := resolvent_improve hR ha hd hr l hl
        (show 0 ≤ a⁻¹^n * C by positivity) ih v
      rw [pow_succ',mul_assoc,mul_assoc,← mul_assoc (_ ^ n) C,le_inv_mul_iff₀ ha₀]
      exact h
  apply LinearMap.ext
  intro v
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr ha₀.le) (inv_lt_one_of_one_lt₀ ha₁)).mul_const C).mul_const (p v)
  rw [zero_mul,zero_mul] at hlim
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hi n v))

/-- A bound on the range of the resolvent denominator extends to all vectors.

Blueprint: harish_chandra.resolvent_dense
-/
theorem resolvent_dense {t : ℝ} (ht : 0 < t) (q : Dual ℂ V)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x, ‖q x‖ ≤ C * p x)
    {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ x, ‖q (x + (t : ℂ) • A x)‖ ≤ ε * p (x + (t : ℂ) • A x)) (v : V) :
    ‖q v‖ ≤ ε * p v := by
  let S := LinearMap.range (LinearMap.id + (t : ℂ) • A : End ℂ V)
  let c : NNReal := ⟨ε,he⟩
  let p' : Seminorm ℂ V := c • p
  have hs : ∀ x : S, ‖(q.comp S.subtype) x‖ ≤ p' x := by
    intro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := hx
    exact hb w
  obtain ⟨g,hg,hg'⟩ := Dual.exists_extension_of_le_seminorm S _ hs
  have heq : q - g = 0 := by
    refine resolvent_eigen_zero hR ha hd (inv_pos.mpr ht) _
      ?_ (add_nonneg hC he) ?_
    · intro x
      have h₀ : (q-g) (x + (t : ℂ) • A x) = 0 :=
        sub_eq_zero.mpr (hg ⟨_,x,rfl⟩).symm
      rw [map_add,map_smul,smul_eq_mul] at h₀
      rw [Complex.ofReal_inv,neg_mul,eq_neg_iff_add_eq_zero]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      apply mul_left_cancel₀ ht'
      rw [mul_add,mul_inv_cancel_left₀ ht',mul_zero,add_comm]
      exact h₀
    · intro x
      rw [LinearMap.sub_apply,add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hc x) (hg' x))
  rw [sub_eq_zero.mp heq]
  exact hg' v

end Langlands.HarishChandra.Jacquet
