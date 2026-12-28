import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedInterior

/-! # Killing orthogonality for the positive radical -/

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
  (S : SplitCartan P Δ Z) {N : Set g}
  [R.IsRootSystem]

set_option maxHeartbeats 1100000 in
/-- The centralizer of the split component is orthogonal to the positive radical.

Blueprint: unitary_shimura.radical_killing
-/
theorem SplitCartan.radical_killing
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y) {W' : g}
    (h : ∀ x, ⁅W',S.A x⁆ = 0) {Y : g} (hY : Y ∈ Submodule.span ℂ N) :
    killingForm ℂ g W' Y = 0 := by
  obtain ⟨x,hx⟩ := restricted_interior Δ
  suffices hl : Submodule.span ℂ N ≤ LinearMap.ker (killingForm ℂ g W') from hl hY
  refine Submodule.span_le.mpr ?_
  intro V hV
  obtain ⟨i,c,hi,hc,hv⟩ := roots V hV
  have hn : ((c * x (R.root i) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hc (restricted_strict hx hi)).ne'
  change killingForm ℂ g W' V = 0
  apply mul_left_cancel₀ hn
  rw [mul_zero,← smul_eq_mul,← map_smul,← hv,killingForm,← LieModule.traceForm_apply_lie_apply,
    h,map_zero,LinearMap.zero_apply]

end Langlands.RealCoveringGroups.StandardIntegral
