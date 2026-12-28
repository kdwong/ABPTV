import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.MomentSeparation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Compact mean identities with invariant regular weights -/

noncomputable section

open MeasureTheory Set Module Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet.CompactRealForm

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1600000 in
/-- Integrating a translation difference gives zero for every invariant weight.

Blueprint: harish_chandra.invariant_moments
-/
theorem invariant_moments (z : K) (p f : G.Coord)
    (hp : ∀ x, G.point (z*x) p = G.point x p)
    (hi : ∀ k, (G.point (M.a k) p).im = 0) (δ B : ℝ) (n : ℕ) :
    (∫ k, (G.point (z * M.a k) f - G.point (M.a k) f).re *
      (1 + (δ - (G.point (M.a k) p).re) / B) ^ n ∂M.μ) = 0 := by
  obtain ⟨g,hg,_⟩ := Orbit.invariant_value G 0 f z
  let w : G.Coord := 1 + (algebraMap ℂ G.Coord δ - p) * algebraMap ℂ G.Coord (B : ℂ)⁻¹
  have hw (x) : G.point (z*x) w = G.point x w := by
    simp only [w,map_add,map_one,map_sub,map_mul,hp,AlgHom.commutes]
  have hW (k) : G.point (M.a k) w =
      ((1 + (δ - (G.point (M.a k) p).re) / B : ℝ) : ℂ) := by
    have hh : (((G.point (M.a k) p).re : ℝ) : ℂ) = G.point (M.a k) p := by
      exact Complex.ext rfl (by rw [Complex.ofReal_im,hi])
    simp only [w,map_add,map_one,map_sub,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub,hh,div_eq_mul_inv]
  have h := compactMean_left M.a M.continuous M.μ M.dense z (f * w ^ n) (g * w ^ n)
    (fun x ↦ by rw [map_mul,map_mul,map_pow,map_pow,hg,hw])
  have h₀ : compactMean M.a M.continuous M.μ ((g - f) * w ^ n) = 0 := by
    rw [sub_mul,map_sub,h,sub_self]
  have hj : Integrable (fun k ↦ G.point (M.a k) ((g - f) * w ^ n)) M.μ :=
    (M.continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := integral_re hj
  change (∫ k, (G.point (M.a k) ((g - f) * w ^ n)).re ∂M.μ) =
    (compactMean M.a M.continuous M.μ ((g - f) * w ^ n)).re at he
  rw [h₀,Complex.zero_re] at he
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)) he
  rw [map_mul,map_sub,map_pow,hg,hW,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- An invariant regular function vanishing at the identity cannot dominate the
negative of a regular difference strictly on the compact form.

Blueprint: harish_chandra.invariant_moments
-/
theorem no_positive_difference (z : K) (p f : G.Coord)
    (hp : ∀ x, G.point (z*x) p = G.point x p) (he : G.point 1 p = 0)
    (hi : ∀ k, (G.point (M.a k) p).im = 0 ∧ 0 ≤ (G.point (M.a k) p).re) :
    ¬ ∀ k, 0 < (G.point (z * M.a k) f - G.point (M.a k) f).re + (G.point (M.a k) p).re := by
  obtain ⟨g,hg,_⟩ := Orbit.invariant_value G 0 f z
  have hc : Continuous (fun k ↦ G.point (z * M.a k) f) :=
    (M.continuous g).congr fun k ↦ hg (M.a k)
  exact moment_separation M.μ 1 _ _
    (Complex.continuous_re.comp (hc.sub (M.continuous f)))
    (Complex.continuous_re.comp (M.continuous p)) (fun k ↦ (hi k).2)
    (by rw [map_one M.a,he,Complex.zero_re])
    (fun δ B _ _ ↦ M.invariant_moments z p f hp (fun k ↦ (hi k).1) δ B)

end Langlands.HarishChandra.Jacquet.CompactRealForm
