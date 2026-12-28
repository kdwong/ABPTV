import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylExponent
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetOrdinary

/-! # Generalized weights on Bruhat pieces -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {J : Set ι} [Fintype J] {ξ : X} {x : X →ₗ[ℝ] ℝ}
  (hξ : IsParabolicallyPositive P₀ b J (P₀.toLinearMap ξ))
  (hx : ∀ i, b.IsPos i → 0 ≤ x (P₀.root i))
  (hx' : ∀ i ∈ b.support, i ∉ J → 0 < x (P₀.root i))

include hξ hx hx'

/-- The shift from the transported tempered exponent cannot offset
the strict Weyl inequality. In the identity cell the terms remaining
after order zero have a strictly positive transverse degree.

Blueprint: unitary_shimura.bruhat_weights
-/
theorem bruhat_weights {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : End ℂ V} {χ : ℂ} {F : ℕ → Submodule ℂ (Dual ℂ V)} {s : ℕ}
    (hstep : ∀ i < s, F (i+1) ≤ F i ⊔ Submodule.span ℂ {f |
      ∃ (w : P₀.weylGroup) (c : J → ℝ) (d : ℝ) (μ : ℂ) (m : ℕ),
        (∀ j ∈ inversions P₀ b w, P₀.coroot j ∉ Submodule.span ℝ (P₀.coroot '' J)) ∧
        (∀ j, 0 ≤ c j) ∧ 0 ≤ d ∧ (w ≠ 1 ∨ 0 < d) ∧
        μ.re = -χ.re + (x (w • ξ) - x ξ -
          (∑ j : J, c j * x (P₀.root (P₀.weylGroupToPerm w j))) - d) ∧
        ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i}) :
    ∀ i < s, F (i+1) ≤ Submodule.span ℂ {f | ∃ μ : ℂ, μ.re < -χ.re ∧
      ∃ m : ℕ, ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i} := by
  intro i hi
  refine (hstep i hi).trans (sup_le ?_ (Submodule.span_mono ?_))
  · intro f hf
    refine Submodule.subset_span ⟨-χ-1, ?_, 0, by rw [pow_zero, End.one_apply]; exact hf⟩
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact sub_lt_self _ one_pos
  · rintro f ⟨w,c,d,μ,m,hw,hc,hd,hn,he,hf⟩
    refine ⟨μ,?_,m,hf⟩
    rw [he]
    exact add_lt_of_neg_right _ (hξ.jacquet_weight hx hx' hw c hc hd hn)

end Langlands.RealCoveringGroups
