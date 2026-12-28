import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CorootRestriction

/-! # Orthogonal complement of the split component of a Cartan -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] (b : R.Base)
  {T : Type*} [AddCommGroup T] [Module ℂ T]

set_option maxHeartbeats 1100000 in
/-- The real and imaginary split coordinates of an orthogonal vector both vanish.

Blueprint: unitary_shimura.compact_cartan_orthogonal
-/
theorem compact_cartan_orthogonal (Z : Dual ℝ X → T) (U : Set T)
    (κ : LinearMap.BilinForm ℂ T) (hz : Z 0 = 0)
    (h : ∀ H, ∃ W ∈ U, ∃ x y, H = W + Z x + Complex.I • Z y)
    (ho : ∀ i : b.support, ∀ W ∈ U, κ (Z (R.coroot' i)) W = 0)
    (hd : ∀ i : b.support, ∃ d : ℝ, 0 < d ∧
      ∀ y, 2 * κ (Z (R.coroot' i)) (Z y) = (d : ℂ) * (y (R.root i) : ℂ))
    (H : T) (hh : ∀ y, κ (Z y) H = 0) : H ∈ U := by
  obtain ⟨W,hw,x,y,rfl⟩ := h H
  have he (i : b.support) : x (R.root i) = 0 ∧ y (R.root i) = 0 := by
    obtain ⟨d,hp,hi⟩ := hd i
    have h' := hh (R.coroot' i)
    rw [map_add,map_add,ho i W hw,zero_add,map_smul,smul_eq_mul] at h'
    have ha : (x (R.root i) : ℂ) + Complex.I * (y (R.root i) : ℂ) = 0 := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
      rw [mul_add,mul_zero,← hi x,mul_left_comm (d : ℂ),← hi y]
      linear_combination (2 : ℂ) * h'
    exact ⟨by simpa using congrArg Complex.re ha,by simpa using congrArg Complex.im ha⟩
  have hx : x = 0 := b.toWeightBasis.ext fun i ↦ by rw [b.toWeightBasis_apply]; exact (he i).1
  have hy : y = 0 := b.toWeightBasis.ext fun i ↦ by rw [b.toWeightBasis_apply]; exact (he i).2
  rwa [hx,hy,hz,smul_zero,add_zero,add_zero]

end Langlands.RealCoveringGroups.StandardIntegral
