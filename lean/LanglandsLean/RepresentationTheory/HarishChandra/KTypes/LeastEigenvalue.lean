import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferenceSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactScale
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizingForm

/-! # A bound for the least compact eigenvalue from finite evaluation -/

open RealInnerProductSpace

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι W V : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V] [Module ℝ V] {Y : ι → Module.End ℝ W}
  {Z : ι → Module.End ℝ V} {P : ι → W →ₗ[ℝ] V} {a : ι → ι → ι → ℝ}
  {R : ι → ι → ℝ}

variable [Module.Finite ℝ V] {I : Type*} [Fintype I]
  {c b L : ℝ} {d : ι → ι → ι → ℝ} {e : ι → I → I → ℝ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Uniformity in the two representations and their dimensions.

Blueprint: harish_chandra.least_eigenvalue
-/
theorem least_eigenvalue
    (hmin : ∀ r : ℝ, ∀ v, v ≠ 0 → laplacian Z v = r • v → c ≤ r)
    (hy : ∀ x, laplacian Y x = c • x) (hc₀ : 1 ≤ c)
    (B' : InnerProductSpace.Core ℝ (Module.Dual ℝ W))
    (hB' : ∀ i x y, B'.inner x ((Y i).dualMap y) = -B'.inner ((Y i).dualMap x) y)
    (B : InnerProductSpace.Core ℝ (Module.Dual ℝ V))
    (hB : ∀ i x y, B.inner x ((Z i).dualMap y) = -B.inner ((Z i).dualMap x) y)
    (J : W →ₗ[ℝ] V) (q : I → Module.Dual ℝ V)
    (hq : ∃ m, (q m).comp J ≠ 0)
    (he : ∀ i m w, q m (P i w) - q m (J (Y i w)) = ∑ l, e i m l * q l (J w))
    (hd : ∀ i j w, Y i (Y j w) - Y j (Y i w) = ∑ k, d i j k • Y k w)
    (hc : ∀ i j x, Z i (P j x) = P j (Y i x) + ∑ k, a i j k • P k x)
    (hR : ∀ j l, R j l = -(∑ i, ∑ k, a i j k * a i k l))
    (ha : ∀ i j k, a i j k = -a i k j)
    (h : ι) (hh : ∀ i k, i ≠ k → a i h k = 0)
    (hz : ∀ i, 1 ≤ 2 * a i h i ∨ (a i h i = 0 ∧ (Y i = 0 ∨ P i = 0)))
    (hb : 1 ≤ b) (hL : 0 ≤ L)
    (he' : ∀ i m, (∑ l, |e i m l|) ≤ b - 1) (hd' : ∀ i j, (∑ k, |d i j k|) ≤ b)
    (hL' : ∀ j, (∑ i, ∑ k, |-2 * a i j k|) + ∑ k, |R j k| ≤ L) :
    let n : ℝ := Fintype.card ι
    c ≤ (8 * ((n*b^2+L*b)^4+n*L*(b+3)*b*(n*(L*b)*(L*(L*b))+1)))^2 := by
  let : InnerProductSpace.Core ℝ (Module.Dual ℝ W) := B'
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := Module.Dual ℝ W)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ W))
  let T : ι → Module.End ℝ (Module.Dual ℝ W) := fun i ↦ (Y i).dualMap
  have hs : ∀ i x y, ⟪x, T i y⟫ = -⟪T i x, y⟫ := hB'
  let t := (Real.sqrt c)⁻¹
  have hc' : 0 < c := zero_lt_one.trans_le hc₀
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hc')
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀
    (by simpa using Real.sqrt_le_sqrt hc₀)
  have ht₂ : t^2 * c = 1 := by
    unfold t
    rw [inv_pow, Real.sq_sqrt hc'.le,
      inv_mul_cancel₀ hc'.ne']
  have hy' : ∀ x, laplacian T x = c • x := dual_scalar hy
  have hn := scaled_contraction hs hy' ht₂
  let D (i) := t • T i
  have hsk (i) (x y : Module.Dual ℝ W) : ⟪x, D i y⟫ = -⟪D i x, y⟫ := by
    rw [show D i = t • T i from rfl, LinearMap.smul_apply, LinearMap.smul_apply,
      real_inner_smul_right, real_inner_smul_left, hs, mul_neg]
  obtain ⟨s,m,_,hu,hu'⟩ := normalizing_form (u := fun j ↦ (q j).comp J) hq
  let u := s • (q m).comp J
  let F (i) := t • (s • (q m).comp (P i))
  have hdiff (i) : (q m).comp (P i) - T i ((q m).comp J) =
      ∑ l, e i m l • (q l).comp J := by
    ext w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply,T,LinearMap.dualMap_apply,smul_eq_mul]
    exact he i m w
  have hε (i) : ‖F i - D i u‖ ≤ t * (b - 1) :=
    restricted_error (u := fun j ↦ (q j).comp J) (a := m) hu' ht.le (hdiff i) (he' i m)
  have hε' (i) : ‖F i - D i u‖ ≤ t * b :=
    (hε i).trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) ht.le)
  have hf (i) : ‖F i‖ ≤ b := by
    have h₁ : ‖D i u‖ ≤ 1 := (hn i u).trans_eq hu
    have h₂ := (hε i).trans (mul_le_of_le_one_left (sub_nonneg.mpr hb) ht')
    linarith only [h₁,h₂,norm_le_norm_sub_add (F i) (D i u)]
  have hZ (i) : -2 * a i h i ≤ -1 ∨ (-2 * a i h i = 0 ∧ ‖D i u‖ ≤ t * b) := by
    rcases hz i with h₀ | ⟨h₀,h₁⟩
    · left; linarith only [h₀]
    refine Or.inr ⟨by rw [h₀,mul_zero],?_⟩
    rcases h₁ with hi | hi
    · have hzero : D i u = 0 := by ext w; simp [D,T,hi]
      rw [hzero,norm_zero]
      exact mul_nonneg ht.le (zero_le_one.trans hb)
    · have hzero : F i = 0 := by ext w; simp [F,hi]
      simpa only [hzero,zero_sub,norm_neg] using hε' i
  have hsq : (∑ i, ‖D i u‖^2) = 1 := (scaled_squares hs hy' ht₂ u).trans
    (by rw [show ‖u‖ = 1 from hu,one_pow])
  have hbr := scaled_bracket (T := T) (transpose_bracket hd) hd' ht.le hn (u := u) hu
  obtain ⟨S,f,hr,hi,heig,hsum⟩ := difference_spectrum hc hR hy ht B hB hmin (s • q m)
  have hF : F = ∑ r ∈ S, f r := by
    rw [← hsum]
    ext i x
    rfl
  have hA (i j k) : -2 * a i j k = -(-2 * a i k j) := by rw [ha i j k,mul_neg]
  have hbound := scale_bound (F := F) (D := D) (u := u) hL ht' hL'
    (zero_le_one.trans hb) ht.le hu hsk hn hbr hε' hf hsq h
    (fun i k hk ↦ by rw [hh i k hk,mul_zero]) hZ hA (coefficient_symmetric ha hR)
    hr hi heig hF
  let n : ℝ := Fintype.card ι
  let M := (8 * ((n*b^2+L*b)^4+n*L*(b+3)*b*(n*(L*b)*(L*(L*b))+1)))
  have hm : 1 ≤ M*t := hbound
  have hm₂ : 1 ≤ (M*t)^2 := by nlinarith only [hm]
  have hmc := mul_le_mul_of_nonneg_right hm₂ hc'.le
  rw [one_mul,mul_pow,mul_assoc,ht₂,mul_one] at hmc
  exact hmc

end Langlands.HarishChandra.Casimir
