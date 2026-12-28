import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawa
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PositivePerturbation

/-! # Positive perturbations for the opposite restricted radicals -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {S : SplitCartan P Δ Z} {N M : Set g} (B : RestrictedIwasawa S N M)
  {x y : Dual ℝ U}

/-- Strict positivity on indivisible positive roots.

Blueprint: unitary_shimura.restricted_perturbation
-/
theorem restricted_strict (hy : ∀ j ∈ Δ.support, 0 < y (R.root j))
    {h : ι} (hh : Δ.IsPos h) : 0 < y (R.root h) := by
  have hp : IsParabolicallyPositive R.flip Δ.flip ∅ y :=
    ⟨Set.empty_subset _,fun _ he ↦ he.elim,fun j hj _ ↦ hy j hj⟩
  apply hp.outside ((Base.isPos_flip_iff R Δ h).mpr hh)
  change R.root h ∉ Submodule.span ℝ (R.root '' ∅)
  rw [Set.image_empty,Submodule.span_empty,Submodule.mem_bot]
  exact R.ne_zero h

namespace RestrictedIwasawa

/-- Precisely the nonzero weights index the opposite radical.

Blueprint: unitary_shimura.restricted_perturbation
-/
theorem opposite_weight (hy : ∀ j ∈ Δ.support, 0 < y (R.root j)) (j : J) :
    0 < y (B.γ j) ↔ B.γ j ≠ 0 := by
  refine ⟨fun hp he ↦ ?_,fun he ↦ ?_⟩
  · rw [he,map_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨h,c,hh,hc,hγ⟩ := (B.positive j).resolve_left he
  rw [hγ,map_smul,smul_eq_mul]
  exact mul_pos hc (restricted_strict hy hh)

include B

/-- The same pair of split elements serves both opposite choices.

Blueprint: unitary_shimura.restricted_perturbation
-/
theorem perturbations {L : Set ι} (hx : IsParabolicallyPositive R.flip Δ.flip L x)
    (hy : ∀ j ∈ Δ.support, 0 < y (R.root j)) :
    PositivePerturbation N (S.A x) (S.A y) ∧ PositivePerturbation M (-S.A x) (-S.A y) := by
  have hc := S.abelian _ (S.split x) _ (S.split y)
  have hp (h : ι) (hh : Δ.IsPos h) : 0 ≤ x (R.root h) :=
    hx.nonneg ((Base.isPos_flip_iff R Δ h).mpr hh)
  refine ⟨⟨hc,?_,?_⟩,⟨by rw [neg_lie,lie_neg,neg_neg,hc],?_,?_⟩⟩
  · intro U hU
    obtain ⟨h,c,hh,hc,he⟩ := B.roots U hU
    exact ⟨_,mul_nonneg hc.le (hp h hh),he x⟩
  · intro U hU
    obtain ⟨h,c,hh,hc,he⟩ := B.roots U hU
    exact ⟨_,mul_pos hc (restricted_strict hy hh),he y⟩
  · rw [B.opposite]
    rintro _ ⟨j,rfl⟩
    obtain ⟨h,c,hh,hc,hγ⟩ := (B.positive j.val).resolve_left j.property
    refine ⟨x (B.γ j.val),?_,?_⟩
    · rw [hγ,map_smul,smul_eq_mul]
      exact mul_nonneg hc.le (hp h hh)
    rw [neg_lie,B.weights,neg_smul,neg_neg]
  · rw [B.opposite]
    rintro _ ⟨j,rfl⟩
    refine ⟨_,(B.opposite_weight hy j.val).mpr j.property,?_⟩
    rw [neg_lie,B.weights,neg_smul,neg_neg]

end RestrictedIwasawa

end Langlands.RealCoveringGroups.StandardIntegral
