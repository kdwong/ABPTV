import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactConvexity
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.RealOrbit
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitNormalizer

/-! # The maximum of a fundamental weight on the compact adjoint orbit -/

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

variable [HasCentralRadical ℂ g] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 1600000 in
/-- Reduction of the full orbit inequality to Weyl dominance.

Blueprint: unitary_shimura.split_cartan_maximum
-/
theorem SplitCartan.maximum (S : SplitCartan P Δ Z) (x : Dual ℝ U)
    (hx : ∀ j ∈ Δ.support, 0 < x (R.root j)) (i : Δ.support) (k : S.compact.L) :
    (killingForm ℂ g (S.A (S.d i)) (P.adjoint (S.compact.a k)⁻¹ (S.A x))).re ≤
      (killingForm ℂ g (S.A (S.d i)) (S.A x)).re := by
  have hi (l : S.compact.L) (z : g) (hz : z ∈ S.p) :
      P.adjoint (S.compact.a l)⁻¹ z ∈ S.p := by
    rw [← map_inv]
    exact S.stable _ z hz
  refine S.compact.maximum_of_commuting S.p S.decompose S.orthogonal S.bracket S.span
    (S.sub (S.split x)) (S.sub (S.split (S.d i))) (fun l ↦ hi l _ (S.sub (S.split x)))
    (S.compact.real_orbit _ _ (S.real x x))
    (S.compact.real_orbit _ _ (S.real x (S.d i)))
    S.f S.spans (S.weights x) (S.weights (S.d i)) ?_ k
  intro l hl
  have hn := normalizes_of_commuting P S.sub S.abelian (S.split x)
    (S.regular x hx) _ (S.stable l) (hi l) hl
  obtain ⟨w,hw⟩ := S.normalizer l hn
  rw [hw,S.metric,Complex.ofReal_re,Complex.ofReal_re]
  exact weyl_maximum R Δ x (S.ω i) (fun j hj ↦ (hx j hj).le) (S.dominant i) w

end Langlands.RealCoveringGroups.StandardIntegral
