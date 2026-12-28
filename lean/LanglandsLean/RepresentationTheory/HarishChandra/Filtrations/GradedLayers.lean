import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBounds
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Increasing lower bounds on the weights of the graded pieces -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} {S : Finset ℝ}
  (hN : ∀ Y ∈ N, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
  {ε : ℝ} (hS : ∀ c ∈ S, ε ≤ c)
  {p : Polynomial ℂ} (ha : ∀ v, aeval A p v ∈ power N 1)

include hN hS ha

/-- Each step raises the real parts of the possible roots by at least ε.

Blueprint: harish_chandra.graded_layers
-/
theorem layer_polynomial {b : ℝ} (hb : ∀ z : ℂ, z.re < b → p.eval z ≠ 0) (j : ℕ) :
    ∃ q : Polynomial ℂ, (∀ z : ℂ, z.re < b + j * ε → q.eval z ≠ 0) ∧
      ∀ v ∈ power N j, aeval A q v ∈ power N (j+1) := by
  induction j with
  | zero => exact ⟨p,by simpa using hb,fun v _ ↦ ha v⟩
  | succ j ih =>
    obtain ⟨q,hq,he⟩ := ih
    let R := ∏ c ∈ S, q.comp (X - C (c : ℂ))
    refine ⟨R,fun z hz ↦ ?_,?_⟩
    · unfold R
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun c hc ↦ ?_
      rw [eval_comp,eval_sub,eval_X,eval_C]
      apply hq
      rw [Complex.sub_re, Complex.ofReal_re]
      rw [Nat.cast_succ,add_mul,one_mul] at hz
      linarith [hS _ hc]
    change power N (j+1) ≤ (power N (j+1+1)).comap (aeval A R)
    refine power_le fun Y hy v hv ↦ ?_
    obtain ⟨c,hc,h⟩ := hN Y hy
    have hd : q.comp (X - C (c : ℂ)) ∣ R :=
      Finset.dvd_prod_of_mem (fun t : ℝ ↦ q.comp (X - C (t : ℂ))) hc
    obtain ⟨u,hu⟩ := hd
    change aeval A R (Y v) ∈ power N (j+1+1)
    rw [hu,mul_comm,map_mul,End.mul_apply,polynomial_shift h]
    exact polynomial_mem (A := A) (S := power N (j+1+1))
      (fun _ h ↦ grading_stable hN _ h) u _ (apply_mem hy (he v hv))

set_option maxHeartbeats 680000 in
/-- A fixed finite spectrum misses every sufficiently high layer.

Blueprint: harish_chandra.graded_layers
-/
theorem coprime_layers (hε : 0 < ε) (hp : p ≠ 0) {d : Polynomial ℂ} (hd : d ≠ 0) :
    ∃ m : ℕ, ∀ j ≥ m, ∃ q : Polynomial ℂ, IsCoprime d q ∧
      ∀ v ∈ power N j, aeval A q v ∈ power N (j+1) := by
  obtain ⟨b,hb⟩ := (p.roots.toFinset.finite_toSet.image Complex.re).bddBelow
  obtain ⟨c,hc⟩ := (d.roots.toFinset.finite_toSet.image Complex.re).bddAbove
  have hb' (z : ℂ) (hz : z.re < b) : p.eval z ≠ 0 :=
    fun h ↦ hz.not_ge (hb ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h),rfl⟩)
  obtain ⟨m,hm⟩ := exists_nat_gt ((c-b)/ε)
  refine ⟨m,fun j hj ↦ ?_⟩
  obtain ⟨q,hq,hq'⟩ := layer_polynomial hN hS ha hb' j
  refine ⟨q,(isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ d q).mpr ?_,hq'⟩
  intro z
  change d.eval z ≠ 0 ∨ q.eval z ≠ 0
  by_cases h : d.eval z = 0
  · right
    have hz : z.re ≤ c := hc ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hd).mpr h),rfl⟩
    have hj' : c - b < j * ε := (div_lt_iff₀ hε).mp
      (hm.trans_le (Nat.cast_le.mpr hj))
    exact hq z (by linarith)
  exact Or.inl h

end Langlands.HarishChandra.Jacquet
