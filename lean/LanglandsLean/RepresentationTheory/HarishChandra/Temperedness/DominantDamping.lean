import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaExpansion
import Mathlib.Tactic.Linarith

/-! # A uniform weight for a finite list of split directions -/

noncomputable section

namespace Langlands.HarishChandra.Jacquet

variable {R I L : Type*} [CommRing R] [Algebra ℂ R] [Fintype I]

/-- A positive integral multiple of the fixed strictly positive weight
dominates the negative real parts of any given ordinary weight.

Blueprint: harish_chandra.dominant_damping
-/
theorem dominant_damping (r : L → R →ₐ[ℂ] ℂ) {b : I → R}
    (hb : ∀ k i, 0 ≤ (r k (b i)).re ∧ (r k (b i)).im = 0)
    {η : I → ℂ} (hη : ∀ i, 0 < (η i).re) (μ : I → ℂ) :
    ∃ n : ℕ, ∀ k, 0 ≤ (r k (splitCoefficient b μ - (n:R) * (-splitCoefficient b η))).re := by
  classical
  have h (i) : ∃ n : ℕ, -(μ i).re ≤ n * (η i).re := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-(μ i).re / (η i).re)
    exact ⟨n,(div_lt_iff₀ (hη i)).mp hn |>.le⟩
  choose m hm using h
  let n := ∑ i, m i
  have hn (i : I) : 0 ≤ (μ i).re + n * (η i).re := by
    have hi : m i ≤ n := Finset.single_le_sum (f := m) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h' := (hm i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (hη i).le)
    linarith
  refine ⟨n,fun k ↦ ?_⟩
  unfold splitCoefficient
  rw [mul_neg,sub_neg_eq_add,Finset.mul_sum,← Finset.sum_add_distrib,map_sum,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [map_add,map_mul,map_natCast,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.mul_re,(hb k i).2]
  linarith [mul_nonneg (hn i) (hb k i).1]

end Langlands.HarishChandra.Jacquet
