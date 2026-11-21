import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianSignReflection

/-! # Reflection of unitarizability for the compact Haar form -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance (priority := 25) compactReflectionModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) compactReflectionScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For the compact realization of normalized induction, an invariant
Haar form reflects unitarizability under the irreducibility, multiplicity
one, nonzero inducing form, and scalar peak hypotheses.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem isUnitarizable_of_compactInductionHaarHermitianForm_of_peak
    {C EC HC K EK HK M L G V U : Type*}
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] [MeasurableMul C]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
    [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
    [BoundarylessManifold IK K] [T2Space K]
    [Group M] [LieRing L] [LieAlgebra ℝ L] [LieRing G] [LieAlgebra ℝ G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (μ : Measure C) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (ν : Measure K) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    (i : C →* K) (hi : Continuous i) (q : K → ℝ) (hq : Continuous q)
    (hq₀ : ∀ k, 0 ≤ q k) (hq₁ : q 1 = 1) (hpeak : ∀ c ≠ 1, q (i c) < 1)
    (hqsm : trivialCoinducedScalar (fun k ↦ (q k : ℂ)) ∈
      smoothLocallyFinitePart IK (coind (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)))
    (p : C →* M) (ρ : Representation ℂ M V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := IC) (ρ.comp p))
    (hirr : ∀ S : Submodule ℂ V, (∀ c v, v ∈ S → ρ c v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInvariantHermitianForm ρ σ b) (hn : b ≠ 0)
    (τ : Representation ℂ K U) :
    let ρC : Representation ℂ C V := ρ.comp p
    let S := smoothLocallyFinitePart IK (coind i ρC)
    let T := S.toSubmodule
    let _ : AddCommGroup T := Submodule.addCommGroup (R := ℂ) (M := coindV i ρC) T
    let π := S.toRepresentation
    ∀ (A : G →ₗ⁅ℝ⁆ Module.End ℂ T)
      (_hirrA : ∀ P : Submodule ℂ T, (∀ k w, w ∈ P → π k w ∈ P) →
        (∀ X w, w ∈ P → A X w ∈ P) → P = ⊥ ∨ P = ⊤)
      (j : τ.IntertwiningMap π) (_hj : j ≠ 0)
      (_hm : Module.finrank ℂ (τ.IntertwiningMap π) = 1)
      (H : T →ₗ⋆[ℂ] T →ₗ[ℂ] ℂ) (_hH : IsInvariantHermitianForm π A H)
      (_hHaar : ∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂ν)
      (_hunit : IsUnitarizable π A), IsUnitarizable ρ σ := by
  intro ρC S T _ π A hirrA j hj hm H hH hHaar hunit
  have hC (c : C) (v w : V) : b (ρC c v) (ρC c w) = b v w := hb.2.1 (p c) v w
  obtain ⟨hneg, hpos⟩ := compactInductionHaar_diagonal_detects_signs μ ν i hi q hq
    hq₀ hq₁ hpeak hqsm ρC hρ b hb.1 hC
  have hlf : IsLocallyFinite π :=
    (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρC)).isLocallyFinite
  refine isUnitarizable_of_invariantHermitianForm_of_detected_signs ρ σ π A hirr hirrA hlf
    τ j hj hm b hb hn H hH ?_ ?_ hunit
  · intro v hv
    obtain ⟨f, hf⟩ := hneg v hv
    exact ⟨f, by rw [hHaar]; exact hf⟩
  · intro v hv
    obtain ⟨f, hf⟩ := hpos v hv
    exact ⟨f, by rw [hHaar]; exact hf⟩

end Langlands.RealCoveringGroups
