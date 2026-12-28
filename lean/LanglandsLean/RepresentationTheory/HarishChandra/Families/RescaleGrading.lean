import LanglandsLean.RepresentationTheory.HarishChandra.Families.GradingLine

/-! # Changes of scale on a grading line -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l}
variable {a : l}

/-- Multiplication by a strictly positive real scalar does not change the parabolics.

Blueprint: harish_chandra.rescale_grading
-/
theorem Opposite.smul (ho : Opposite A B a) {r : ℝ} (hr : 0 < r) :
    Opposite A B ((r : ℂ) • a) := by
  refine ⟨fun h ↦ by rw [map_smul,ho.fixed],fun X ↦ by rw [smul_lie,ho.central,smul_zero],
    ho.sum,ho.positive.trans (Submodule.span_mono ?_),ho.negative.trans (Submodule.span_mono ?_)⟩
  · rintro Y ⟨hy,c,hc,he⟩
    exact ⟨hy,r*c,mul_pos hr hc,by rw [map_smul,smul_lie,he,smul_smul,Complex.ofReal_mul]⟩
  rintro Y ⟨hy,c,hc,he⟩
  exact ⟨hy,r*c,mul_neg_of_pos_of_neg hr hc,
    by rw [map_smul,smul_lie,he,smul_smul,Complex.ofReal_mul]⟩

/-- The affine equation is determined by the initial value and the Killing slope.

Blueprint: harish_chandra.rescale_grading
-/
theorem IsGradingLine.value (L : IsGradingLine e a ν) (t : ℂ) (Y : l) :
    ν t Y = ν 0 Y + t * killingForm ℂ g (e.b a) (e.b Y) := by
  obtain ⟨f,hf⟩ := L.affine Y
  rw [L.slope,hf,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one,← hf]
  abel

end Langlands.HarishChandra.Parabolic
