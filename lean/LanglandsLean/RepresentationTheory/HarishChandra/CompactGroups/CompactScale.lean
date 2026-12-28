import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FirstMoment
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.GradingComponent
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirMoments
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PositiveDifference

/-! # A lower bound for the reciprocal compact Casimir scale -/

noncomputable section

open RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [Fintype ι] {A : ι → ι → ι → ℝ} {R : ι → ι → ℝ}
  {D : ι → Module.End ℝ W} {F : ι → W} {u : W} {L b t : ℝ}
variable {J : Type*} {s : Finset J} {r : J → ℝ} {f : J → ι → W}

/-- The bound depends only on the coefficient bounds and the number of indices.

Blueprint: harish_chandra.compact_scale
-/
theorem scale_bound (hL₀ : 0 ≤ L) (ht' : t ≤ 1)
    (hL : ∀ j, (∑ i, ∑ k, |A i j k|) + ∑ k, |R j k| ≤ L)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : ‖u‖ = 1)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫)
    (hn : ∀ i x, ‖D i x‖ ≤ ‖x‖)
    (hc : ∀ i k, ‖D i (D k u) - D k (D i u)‖ ≤ t * b)
    (he : ∀ k, ‖F k - D k u‖ ≤ t * b) (hf : ∀ k, ‖F k‖ ≤ b)
    (hsq : (∑ i, ‖D i u‖^2) = 1)
    (h : ι) (hA : ∀ i k, i ≠ k → A i h k = 0)
    (hZ : ∀ i, A i h i ≤ -1 ∨ (A i h i = 0 ∧ ‖D i u‖ ≤ t * b))
    (ha : ∀ i j k, A i j k = -A i k j) (hR : ∀ j k, R j k = R k j)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hi : Set.InjOn r s)
    (heig : ∀ i ∈ s, difference A R D t (f i) = r i • f i)
    (hF : F = ∑ i ∈ s, f i) :
    let n : ℝ := Fintype.card ι
    1 ≤ 8 * ((n*b^2+L*b)^4+n*L*(b+3)*b*(n*(L*b)*(L*(L*b))+1))*t := by
  let G := difference A R D t F
  have hg (j) : ‖G j‖ ≤ L*b := difference_bound (hL j) hb ht ht' hn hf
  have h₁ (j) : ⟪G j, difference A R D t G j⟫ ≤ L*b*(L*(L*b)) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans (mul_le_mul (hg j)
      (difference_bound (hL j) (mul_nonneg hL₀ hb) ht ht' hn hg) (norm_nonneg _)
        (mul_nonneg hL₀ hb)))
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h₁ j)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h₂
  have h₃ : ‖G h‖ ^ 2 ≤ ∑ j, ‖G j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖G j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  exact scale_lower_bound (moment_positivity ha hR hs hr hi heig hF (G := G) rfl)
    (by positivity) h₂ ht ht' (grading_component hb ht ht' hu hs hn hsq he hf h hA hZ (hL h))
    h₃ (first_moment hL hb ht hu hs hn hc he hf)

end Langlands.HarishChandra.Casimir
