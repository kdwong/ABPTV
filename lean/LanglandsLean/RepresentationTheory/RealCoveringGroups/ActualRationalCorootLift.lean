import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCocharacterDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RationalRootPairingSpan

/-! # Actual rational coroot lattice lift
The lift is derived by injectivity of the actual differential, not by assuming
that the algebraic cocharacter lattice equals the coroot lattice.
-/
noncomputable section
namespace Langlands.RealCoveringGroups
variable {I X Y U : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup U]
    (Q : RootPairing I ℝ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]
local instance : Module ℚ X := Module.compHom X (algebraMap ℚ ℝ)
local instance : Module ℚ Y := Module.compHom Y (algebraMap ℚ ℝ)

/-- Tangent-compatible actual coroots extend uniquely to the integral lattice
of the rational restriction of the actual real root system. -/
theorem exists_actual_rational_coroot_lift
    (δ : U →ₗ[ℤ] Y) (hδ : Function.Injective δ)
    (c : I → U) (hc : ∀ i, δ (c i) = Q.coroot i) :
    ∃ κ : Q.restrictScalarsRat.corootSpan ℤ →ₗ[ℤ] U,
      Function.Injective κ ∧
      (∀ x, δ (κ x) = ((x : Submodule.span ℚ (Set.range Q.coroot)) : Y)) ∧
      (∀ i, κ (Q.restrictScalarsRat.corootSpanMem ℤ i) = c i) := by
  obtain ⟨e, he⟩ := exists_rational_corootSpan_equiv Q
  obtain ⟨k, hk, hkv, hkc⟩ := exists_lift_span_through_injective δ hδ Q.coroot c hc
  refine ⟨k.comp e.toLinearMap, hk.comp e.injective, ?_, ?_⟩
  · intro x
    exact (hkv (e x)).trans (he x)
  · intro i
    apply hδ
    exact (hkv (e (Q.restrictScalarsRat.corootSpanMem ℤ i))).trans
      ((he _).trans (hc i).symm)
end Langlands.RealCoveringGroups
