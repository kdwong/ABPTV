import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation

/-! # An extremal vector and determinant form throughout the chamber -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

universe v

variable {ι U W K J : Type*} {g : Type v} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {S : SplitCartan P Δ Z} {N M : Set g} (B : RestrictedIwasawa S N M)
  {x y : Dual ℝ U}


set_option maxHeartbeats 1600000 in
/-- The auxiliary determinant representation for every regular split element.

Blueprint: unitary_shimura.restricted_lines
-/
theorem RestrictedIwasawa.extremal (hx : ∀ j ∈ Δ.support, 0 < x (R.root j)) :
    Nonempty (ExtremalPair.{v} P N (fun j : Δ.support ↦ -S.A (R.coroot' j)) (S.A x) B.X) := by
  refine restricted_extremal R Δ P B.p B.f B.section_p (B.basis_weight x) (B.split x)
    ?_ ?_ B.normalize B.m B.invariant B.mult B.α B.c B.count ?_
  · intro Y hY
    obtain ⟨h,c,hh,hc,he⟩ := B.roots Y hY
    exact ⟨⟨_,Complex.ofReal_ne_zero.mpr (mul_pos hc (restricted_strict hx hh)).ne',he x⟩,
      B.stable Y hY⟩
  · intro i y hy
    rw [neg_lie,map_neg,B.split _ y hy,neg_zero]
  intro i j
  rw [neg_lie,B.basis_weight,neg_smul,neg_neg]

end Langlands.RealCoveringGroups.StandardIntegral
