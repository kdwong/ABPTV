import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RealMinimalSum
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.NegativeCoordinates

/-! # Reality of the compact Iwasawa projection -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet HarishChandra.Parabolic

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  (S : SplitCartan P Δ Z)

set_option maxHeartbeats 1750000 in
/-- The signed compact coefficients are real on the real form.

Blueprint: unitary_shimura.real_minimal_projection
-/
theorem SplitCartan.real_minimal_projection (N M : Set g)
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y)
    (ht : Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤)
    {r : J → Dual ℂ g}
    (hr : ∀ Y (c : J → ℂ), Y + ∑ j, c j • P.embedding (Z j) ∈
        Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range S.A) ↔ ∀ j, r j Y = c j)
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (ha : ∀ x, σ (S.A x) = S.A x) (hk : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    {V : g} (hv : σ V = V) (j : J) : (r j V).im = 0 := by
  exact negative_coordinates_real _ _ hr (S.real_minimal_sum N M roots neg ht hb ha) hk hv j

end Langlands.RealCoveringGroups.StandardIntegral
