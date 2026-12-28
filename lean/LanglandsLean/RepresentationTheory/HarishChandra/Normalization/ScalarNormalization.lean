import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Normalization of finitely many rational coefficients -/

noncomputable section

open Polynomial

namespace Langlands.HarishChandra

variable {ι : Type*} [Fintype ι]

/-- Remove the largest power of Z - x common to a finite family.

Blueprint: harish_chandra.scalar_normalization
-/
theorem primitive_polynomials (Q : ι → Polynomial ℂ) (h : ∃ i, Q i ≠ 0) (x : ℂ) :
    ∃ (m : ℕ) (B : ι → Polynomial ℂ), (∀ i, Q i = (X - C x)^m * B i) ∧
      ∃ i, (B i).eval x ≠ 0 := by
  classical
  let U := Finset.univ.filter fun i ↦ Q i ≠ 0
  have hu : U.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image U (fun i ↦ rootMultiplicity x (Q i)) hu
  let m := rootMultiplicity x (Q j)
  have hd (i) : (X - C x)^m ∣ Q i := by
    by_cases hi : Q i = 0
    · rw [hi]
      exact dvd_zero _
    exact dvd_trans (pow_dvd_pow _ (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)))
      (pow_rootMultiplicity_dvd (Q i) x)
  choose B hB using hd
  obtain ⟨r, hr, hr'⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd (Q j) (Finset.mem_filter.mp hj).2 x
  have he : B j = r := mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero x))
    ((hB j).symm.trans hr)
  refine ⟨m, B, hB, j, ?_⟩
  rw [he]
  exact fun hz ↦ hr' (dvd_iff_isRoot.mpr hz)

/-- A common scalar multiple of the family is polynomial off x and
has at least one nonzero coefficient at x.

Blueprint: harish_chandra.scalar_normalization
-/
theorem scalar_normalization {S : Set ℂ} {z₀ : ℂ} (h₀ : z₀ ∈ S)
    (f : ι → ℂ → ℂ) (c : ℂ → ℂ) (hc : ∀ z ∈ S, c z ≠ 0)
    (hne : ∃ i, f i z₀ ≠ 0)
    (h : ∀ i, ∃ p q : Polynomial ℂ, p.eval z₀ ≠ 0 ∧
      ∀ z ∈ S, p.eval z * f i z = q.eval z * c z)
    (x : ℂ) :
    ∃ (p : Polynomial ℂ) (m : ℕ) (B : ι → Polynomial ℂ), p.eval z₀ ≠ 0 ∧
      (∀ i, ∀ z ∈ S \ {x}, p.eval z / (c z * (z-x)^m) * f i z = (B i).eval z) ∧
      ∃ i, (B i).eval x ≠ 0 := by
  classical
  choose p q hp hq using h
  let P := ∏ i, p i
  let Q := fun i ↦ q i * ∏ j ∈ Finset.univ.erase i, p j
  have hP : P.eval z₀ ≠ 0 := by
    unfold P
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i
  have hQ (i) (z) (hz : z ∈ S) : P.eval z * f i z = (Q i).eval z * c z := by
    unfold P Q
    rw [← Finset.mul_prod_erase _ p (Finset.mem_univ i), eval_mul, eval_mul,
      mul_right_comm _ _ (f i z), hq i z hz]
    ring
  have hQ' : ∃ i, Q i ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, fun h ↦ mul_ne_zero hP hi ?_⟩
    rw [hQ i z₀ h₀, h, eval_zero, zero_mul]
  obtain ⟨m, B, hB, hb⟩ := primitive_polynomials Q hQ' x
  refine ⟨P, m, B, hP, fun i z hz ↦ ?_, hb⟩
  have hzx : z ≠ x := hz.2
  have hd := mul_ne_zero (hc z hz.1) (pow_ne_zero m (sub_ne_zero.mpr hzx))
  rw [div_mul_eq_mul_div, div_eq_iff hd, hQ i z hz.1, hB, eval_mul, eval_pow, eval_sub,
    eval_X, eval_C]
  ring

end Langlands.HarishChandra
