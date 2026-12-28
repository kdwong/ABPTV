import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedFrame
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedInterior

/-! # Uniform opposite directions along a face -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

universe v

variable {ι J : Type} {U W K : Type*} {g : Type v} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {S : SplitCartan P Δ Z} {N M : Set g} (B : RestrictedIwasawa S N M)
  {x y : Dual ℝ U}

variable [R.IsRootSystem] [HasCentralRadical ℂ g]
  {u : Type*} [LieRing u] [LieAlgebra ℂ u]

include B

/-- An interior element and all the frames from the fixed restricted coordinates.

Blueprint: unitary_shimura.restricted_boundary
-/
theorem RestrictedIwasawa.boundary {L : Set ι} (hx : IsParabolicallyPositive R.flip Δ.flip L x)
    {a : g} (he : S.A x = -a)
    {i : u →ₗ⁅ℂ⁆ g} (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M) :
    ∃ b : g, PositivePerturbation N (-a) (-b) ∧ PositivePerturbation M a b ∧
      ∀ t : ℝ, 0 < t → Nonempty (OppositeFrame.{v} P N i (-a + (t : ℂ) • (-b))) := by
  obtain ⟨y,hy⟩ := restricted_interior Δ
  obtain ⟨hm,hn⟩ := B.perturbations hx hy
  refine ⟨-S.A y,?_,?_,?_⟩
  · rw [neg_neg,← he]
    exact hm
  · rwa [he,neg_neg] at hn
  intro t ht
  rw [neg_neg,← he]
  exact B.frames hi hx hy t ht

end Langlands.RealCoveringGroups.StandardIntegral
