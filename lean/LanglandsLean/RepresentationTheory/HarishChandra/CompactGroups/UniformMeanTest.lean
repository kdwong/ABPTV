import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactApproximation
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm

/-! # One regular mean for all coefficients with controlled derivatives -/

noncomputable section

open Module Langlands.RealCoveringGroups MeasureTheory Filter Topology

namespace Langlands.HarishChandra.Jacquet

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option maxHeartbeats 1400000 in
/-- Uniform bounds relative to the value at the identity allow a single test function.

Blueprint: harish_chandra.uniform_mean_test
-/
theorem CompactRealForm.mean_test {B : ℝ} (hB : 0 < B) :
    ∃ h, ∀ f : G.Coord, G.point 1 f ≠ 0 →
      (∀ k, ‖G.point (M.a k) f‖ ≤ 2 * ‖G.point 1 f‖) →
      (∀ k j, ‖G.point (M.a k) ((Z j).val f)‖ ≤ B * (2 * ‖G.point 1 f‖)) →
      compactMean M.a M.continuous M.μ (h * f) ≠ 0 := by
  let r := compactRestriction M.a M.continuous
  let P (f : G.Coord) := 2 * ‖G.point 1 f‖
  let S := {f : G.Coord | (∀ k, ‖r f k‖ ≤ P f) ∧
    ∀ k j, ‖r ((Z j).val f) k‖ ≤ B * P f}
  have hl (δ : ℝ) (hd : 0 < δ) : ∀ᶠ k in 𝓝 (1 : M.L),
      ∀ f : S, ‖r f.val 1 - r f.val k‖ ≤ δ * P f.val := by
    filter_upwards [M.paths.oscillation (U := Set.univ) Filter.univ_mem (div_pos hd hB)]
      with k hk
    intro f
    have hp : 0 ≤ P f.val := mul_nonneg (by norm_num) (norm_nonneg _)
    have hh := hk f.val (B * P f.val) (mul_nonneg hB.le hp)
      (fun l _ j ↦ f.property.2 l j)
    rwa [← mul_assoc,div_mul_cancel₀ _ hB.ne'] at hh
  obtain ⟨h,hh⟩ := compact_approximation M.μ r M.conjugate
    (compact_separates M.a M.continuous M.injective)
    1 (fun f : S ↦ r f.val) (fun f ↦ P f.val) (fun f ↦ f.property.1)
    hl (1/4) (by norm_num)
  refine ⟨h,fun f hf hp hd he ↦ ?_⟩
  have hn := hh (⟨f,hp,hd⟩ : S)
  have hr : r f 1 = G.point 1 f := by change G.point (M.a 1) f = _; rw [map_one]
  have hz : (∫ k, r h k * r f k ∂M.μ) = 0 := by
    change (∫ k, G.point (M.a k) (h * f) ∂M.μ) = 0 at he
    simp only [map_mul] at he
    exact he
  change ‖r f 1 - ∫ k, r h k * r f k ∂M.μ‖ ≤ 1/4 * P f at hn
  rw [hr,hz,sub_zero] at hn
  unfold P at hn
  linarith [norm_pos_iff.mpr hf]

end Langlands.HarishChandra.Jacquet
