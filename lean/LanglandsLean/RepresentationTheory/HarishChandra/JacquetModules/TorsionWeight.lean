import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Generalized weights of nilradical torsion -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} {μ : ℂ} {f : Dual ℂ V}
  (hA : ∀ Y ∈ N, ∃ c : ℝ, 0 ≤ c ∧ ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)

local notation "T" => (-A.dualMap)

private theorem shift_torsion_dual {c : ℝ} {Y : End ℂ V}
    (he : ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v) (μ : ℂ) (f : Dual ℂ V) :
    (T - (μ + c) • (1 : End ℂ (Dual ℂ V))) (f.comp Y) =
      ((T - μ • (1 : End ℂ (Dual ℂ V))) f).comp Y := by
  ext v
  have h := congrArg f (he v)
  rw [map_sub,map_smul,smul_eq_mul] at h
  change -f (Y (A v)) - (μ + c) * f (Y v) = -f (A (Y v)) - μ * f (Y v)
  rw [add_mul,← h]
  ring

include hA

private theorem first_order (hf : f ≠ 0) (h : ∀ Y ∈ N, f.comp Y = 0) (m : ℕ)
    (he : ((T - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f = 0) :
    ∃ g : Dual ℂ V, g ≠ 0 ∧ (∀ v ∈ power N 1, g v = 0) ∧ ∀ v, g (A v) = -μ • g v := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero,End.one_apply] at he
    exact (hf he).elim
  | succ m ih =>
    let g := (T - μ • (1 : End ℂ (Dual ℂ V))) f
    by_cases hg : g = 0
    · have hN : power N 1 ≤ LinearMap.ker f :=
        power_le fun Y hY v _ ↦ LinearMap.congr_fun (h Y hY) v
      refine ⟨f,hf,fun _ hv ↦ hN hv,fun v ↦ ?_⟩
      have hv := LinearMap.congr_fun hg v
      change -f (A v) - μ • f v = 0 at hv
      rw [neg_smul,← sub_eq_zero.mp hv,neg_neg]
    rw [pow_succ,End.mul_apply] at he
    refine ih hg (fun Y hY ↦ ?_) he
    obtain ⟨c,_,hc⟩ := hA Y hY
    unfold g
    rw [← shift_torsion_dual hc,h Y hY,map_zero]

/-- A generalized weight in the full dual torsion gives an
ordinary exponent with the stated real part bound.

Blueprint: harish_chandra.torsion_weight
-/
theorem ordinary_of_torsion (hf : f ≠ 0) (ht : f ∈ torsion N) (m : ℕ)
    (he : ((T - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f = 0) :
    ∃ (η : ℂ) (g : Dual ℂ V), g ≠ 0 ∧ (∀ v ∈ power N 1, g v = 0) ∧
      (∀ v, g (A v) = η • g v) ∧ η.re ≤ -μ.re := by
  obtain ⟨k,hk⟩ := mem_torsion.mp ht
  clear ht
  induction k generalizing f μ with
  | zero =>
    rw [power] at hk
    exact (hf (LinearMap.ext fun v ↦ hk v trivial)).elim
  | succ k ih =>
    by_cases h : ∀ Y ∈ N, f.comp Y = 0
    · obtain ⟨g,hg,h₁,h₂⟩ := first_order hA hf h m he
      exact ⟨-μ,g,hg,h₁,h₂,(Complex.neg_re _).le⟩
    obtain ⟨Y,hY,hf'⟩ : ∃ Y ∈ N, f.comp Y ≠ 0 := by
      by_contra! h'
      exact h h'
    obtain ⟨c,hc,hc'⟩ := hA Y hY
    have hpow (n) : ((T - (μ + c) • (1 : End ℂ (Dual ℂ V))) ^ n) (f.comp Y) =
        (((T - μ • (1 : End ℂ (Dual ℂ V))) ^ n) f).comp Y := by
      induction n with
      | zero => rw [pow_zero,pow_zero,End.one_apply,End.one_apply]
      | succ i hi =>
        rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,hi,shift_torsion_dual hc']
    have hg := (hpow m).trans (by rw [he,LinearMap.zero_comp])
    obtain ⟨η,g,hn,h₁,h₂,hη⟩ := ih hf' hg (fun v hv ↦ hk _ (apply_mem hY hv))
    refine ⟨η,g,hn,h₁,h₂,hη.trans ?_⟩
    rw [Complex.add_re,Complex.ofReal_re]
    exact neg_le_neg (le_add_of_nonneg_right hc)

end Langlands.HarishChandra.Jacquet
