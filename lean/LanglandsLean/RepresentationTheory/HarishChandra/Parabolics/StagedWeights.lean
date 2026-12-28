import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.StageExponent

/-! # Real parts of the inner and outer Bruhat weights -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) (b : P.Base) (J R : Set ι)
  (ξ : X) (x : X →ₗ[ℝ] ℝ) (χ : ℂ) (Δ : P.weylGroup → ℝ)

/-- Weights of the inner induction at the transported grading, away
from the initial evaluation term.

Blueprint: unitary_shimura.staged_weights
-/
def innerWeights [Fintype J] [Fintype R] (w : P.weylGroup) : Set ℝ :=
  {t | ∃ (v : P.weylGroup) (c : J → ℝ) (d : R → ℝ),
    (∀ i, b.IsPos i → P.coroot i ∈ Submodule.span ℝ (P.coroot '' J) →
      P.weylGroupToPerm v i ∈ R) ∧
    (v ≠ 1 → ∃ i ∈ R, ¬b.IsPos (P.weylGroupToPerm v⁻¹ i)) ∧
    (∀ j, 0 ≤ c j) ∧ (∀ i, 0 ≤ d i) ∧
    (v = 1 → ∃ i : R, 0 < d i ∧ 0 < x (P.root i)) ∧
    t = -χ.re - Δ w + (x ((w*v) • ξ) - x ξ -
      (∑ j : J, c j * x (P.root (P.weylGroupToPerm (w*v) j))) -
      (∑ i : R, d i * x (P.root (P.weylGroupToPerm w i))))}

/-- Weights obtained by induction from exponent sets in the larger Levi.

Blueprint: unitary_shimura.staged_weights
-/
def outerWeights (E : P.weylGroup → Set ℂ) : Set ℝ :=
  {t | ∃ (w : P.weylGroup) (η : ℂ) (e : ℝ),
    (∀ i ∈ R, b.IsPos (P.weylGroupToPerm w i)) ∧
    η ∈ E w ∧ 0 ≤ e ∧ t = η.re + Δ w - e}

variable {P b J R ξ x χ Δ}

/-- No outer correction increases the weight.

Blueprint: unitary_shimura.staged_weights
-/
theorem outer_strict {E : P.weylGroup → Set ℂ}
    (h : ∀ w : P.weylGroup, (∀ i ∈ R, b.IsPos (P.weylGroupToPerm w i)) →
      ∀ η ∈ E w, η.re < -χ.re - Δ w) :
    ∀ t ∈ outerWeights P b R Δ E, t < -χ.re := by
  rintro _ ⟨w,η,e,hw,hη,he,rfl⟩
  exact lt_of_le_of_lt (sub_le_self _ he) (lt_sub_iff_add_lt.mp (h w hw η hη))

variable [Fintype ι] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  [Fintype J] [Fintype R]

/-- The inner bound after the shift associated to the outer representative.

Blueprint: unitary_shimura.staged_weights
-/
theorem IsParabolicallyPositive.inner_strict
    (h : IsParabolicallyPositive P b J (P.toLinearMap ξ))
    (hx : ∀ i, b.IsPos i → 0 ≤ x (P.root i))
    (hx' : ∀ i ∈ b.support, i ∉ J → 0 < x (P.root i))
    {w : P.weylGroup} (hw : ∀ i ∈ R, b.IsPos (P.weylGroupToPerm w i)) :
    ∀ t ∈ innerWeights P b J R ξ x χ Δ w, t < -χ.re - Δ w := by
  rintro _ ⟨v,c,d,hv,hi,hc,hd,ht,rfl⟩
  apply add_lt_of_neg_right
  simpa only [sub_zero] using h.stage_weight hx hx' hw hv hi c d hc hd le_rfl ht

end Langlands.RealCoveringGroups
