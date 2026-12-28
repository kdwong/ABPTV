import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairEmbedding

/-! # Opposite parabolics with a fixed Levi inclusion -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}

/-- The Lie maps for a parabolic and its chosen Levi, compatible
with the compact intersection and the infinitesimal Iwasawa sum.

Blueprint: harish_chandra.parabolic_splitting
-/
structure Splitting (e : PairEmbedding Q P) (p : Type*) [LieRing p] [LieAlgebra ℂ p] where
  j : p →ₗ⁅ℂ⁆ g
  injective : Function.Injective j
  r : p →ₗ⁅ℂ⁆ l
  t : l →ₗ⁅ℂ⁆ p
  rt : ∀ X, r (t X) = X
  jt : ∀ X, j (t X) = e.b X
  stable : ∀ h Y, ∃ W, j W = P.adjoint (e.i h) (j Y) ∧ r W = Q.adjoint h (r Y)
  sum : ∀ X, ∃ Y Z, X = j Y + P.embedding Z
  intersection : ∀ Y Z, j Y = P.embedding Z → ∃ U, t (Q.embedding U) = Y ∧ e.di U = Z

variable {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q]

/-- Opposite parabolics for a real grading, ordered with the positive
radical first. The grading element is in the centre of the common Levi.

Blueprint: harish_chandra.parabolic_splitting
-/
structure Opposite (A : Splitting e p) (B : Splitting e q) (a : l) : Prop where
  fixed : ∀ h, Q.adjoint h a = a
  central : ∀ X : l, ⁅a,X⁆ = 0
  sum : ∀ X, ∃ Y Z, X = A.j Y + B.j Z
  positive : LinearMap.ker A.r.toLinearMap ≤ Submodule.span ℂ
    {Y : p | A.r Y = 0 ∧ ∃ c : ℝ, 0 < c ∧ ⁅A.t a,Y⁆ = (c : ℂ) • Y}
  negative : LinearMap.ker B.r.toLinearMap ≤ Submodule.span ℂ
    {Y : q | B.r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅B.t a,Y⁆ = (c : ℂ) • Y}

/-- Reversal of the grading interchanges the parabolics.

Blueprint: harish_chandra.parabolic_splitting
-/
theorem Opposite.symm {A : Splitting e p} {B : Splitting e q} {a : l}
    (h : Opposite A B a) : Opposite B A (-a) := by
  refine ⟨fun k ↦ by rw [map_neg, h.fixed], fun X ↦ by rw [neg_lie, h.central, neg_zero],
    fun X ↦ ?_, h.negative.trans (Submodule.span_mono ?_),
    h.positive.trans (Submodule.span_mono ?_)⟩
  · obtain ⟨Y, Z, hX⟩ := h.sum X
    exact ⟨Z, Y, hX.trans (add_comm _ _)⟩
  · rintro Y ⟨hy, c, hc, he⟩
    exact ⟨hy, -c, neg_pos.mpr hc, by rw [map_neg, neg_lie, he, Complex.ofReal_neg, neg_smul]⟩
  · rintro Y ⟨hy, c, hc, he⟩
    exact ⟨hy, -c, neg_neg_of_pos hc, by rw [map_neg, neg_lie, he, Complex.ofReal_neg, neg_smul]⟩

end Langlands.HarishChandra.Parabolic
