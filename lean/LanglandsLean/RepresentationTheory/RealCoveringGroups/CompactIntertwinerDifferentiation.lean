import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothInducedCompactAction

/-!
# Compact intertwiners and the actual original compact differentials

Use the same finite-dimensional smooth original orbit space twice: its
actual inclusion in the original source and that inclusion followed by
the actual compact intertwiner. The original differentiated-induction
identity identifies both maps with the same actual finite orbit derivative.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalCompactIntertwinerRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every actual compact intertwiner between original smooth finite
inducing spaces automatically intertwines their actual compact Lie
differentials, without an ambient finite-generation assumption.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem compact_intertwiner_differentiatedInduction_compact_differential
    {E H EK HK G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (B K : Subgroup G) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hi : ContMDiff IK I ∞ (K.subtype : K → G))
    (σ τ : Representation ℂ B ℂ) :
    let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
    let Q := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype τ
    let dP := differentiatedInducedAction (I := I) K.subtype B.subtype σ
    let dQ := differentiatedInducedAction (I := I) K.subtype B.subtype τ
    ∀ (T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation)
      (Y : GroupLieAlgebra IK K) (f : P.toSubmodule),
      T (dP (1 ⊗ₜ[ℝ] mfderiv IK I K.subtype 1 Y) f) =
        dQ (1 ⊗ₜ[ℝ] mfderiv IK I K.subtype 1 Y) (T f) := by
  classical
  dsimp only
  let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
  let Q := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype τ
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let : Module ℝ P.toSubmodule := Module.restrictScalars ℝ ℂ P.toSubmodule
  let : IsScalarTower ℝ ℂ P.toSubmodule :=
    IsScalarTower.restrictScalars ℝ ℂ P.toSubmodule
  intro T Y f
  have hρ := isSmoothLocallyFinite_smoothFiniteCoinduced I IK
    K.subtype B.subtype σ hi
  obtain ⟨S, hfS, hS, hSs⟩ := hρ f
  let := hS
  let fS : S.toSubmodule := ⟨f, hfS⟩
  let j : Representation.IntertwiningMap S.toRepresentation P.toRepresentation := {
    toLinearMap := S.toSubmodule.subtype
    isIntertwining' u := by ext v; rfl }
  have hsource := differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
    (I := I) K.subtype B.subtype σ hi S.toRepresentation hS hSs j fS Y
  have htarget := differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
    (I := I) K.subtype B.subtype τ hi S.toRepresentation hS hSs (T.comp j) fS Y
  calc
    T (differentiatedInducedAction (I := I) K.subtype B.subtype σ
        (1 ⊗ₜ[ℝ] mfderiv IK I K.subtype 1 Y) f) =
      T (j (finiteOrbitDerivative (I := IK) hS S.toRepresentation fS Y)) := by
        rw [hsource]
        rfl
    _ = _ := htarget

end Langlands.RealCoveringGroups
