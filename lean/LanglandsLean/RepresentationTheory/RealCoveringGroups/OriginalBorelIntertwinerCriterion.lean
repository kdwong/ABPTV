import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdentityIntertwinerCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIntertwinerDifferentiation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials

/-!
# The actual original Borel criterion for full infinitesimal intertwining

The original Iwasawa inclusion differentials span the actual original
tangent Lie algebra. The compact differential identity is automatic for
the original compact intertwiner. Hence only its original Borel identity
evaluation is needed; the original identity criterion gives full complex
Lie intertwining.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalBorelIntertwinerRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- Equality of the actual original Borel infinitesimal evaluations at
the original identity suffices for full complex Lie intertwining of an
actual compact intertwiner, using the actual Iwasawa tangent sum.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem differentiatedInduction_intertwining_of_borel_identity_evaluation
    {E H EB HB EK HK G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HB B] [LieGroup IB ∞ B]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hi : ContMDiff IK I ∞ (K.subtype : K → G))
    (hBK : ∀ g : G, ∃ b : B, ∃ u : K, (b : G) * (u : G) = g)
    (hsum : Function.Surjective
      ((mfderiv IB I B.subtype 1).coprod (mfderiv IK I K.subtype 1)))
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (σ τ : Representation ℂ B V) :
    let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
    let Q := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype τ
    let dP := differentiatedInducedAction (I := I) K.subtype B.subtype σ
    let dQ := differentiatedInducedAction (I := I) K.subtype B.subtype τ
    ∀ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (Y : GroupLieAlgebra IB B) (f : P.toSubmodule),
        (T (dP (1 ⊗ₜ[ℝ] mfderiv IB I B.subtype 1 Y) f)).val.val (1 : G) =
          (dQ (1 ⊗ₜ[ℝ] mfderiv IB I B.subtype 1 Y) (T f)).val.val (1 : G)) →
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f) := by
  classical
  dsimp only
  let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
  let Q := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype τ
  let dP := differentiatedInducedAction (I := I) K.subtype B.subtype σ
  let dQ := differentiatedInducedAction (I := I) K.subtype B.subtype τ
  intro T hB
  apply differentiatedInduction_intertwining_of_identity_evaluation I B K σ τ hBK T
  intro X f
  obtain ⟨⟨Y, Z⟩, hYZ⟩ := hsum X
  change
    (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype Y :
      GroupLieAlgebra I G) +
      LieGroups.homLieDifferential (I := IK) (J := I) K.subtype Z = X at hYZ
  have hK := compact_intertwiner_differentiatedInduction_compact_differential
    I B K IK hi σ τ T Z f
  have hKval := congrArg (fun v : Q.toSubmodule ↦ v.val.val (1 : G)) hK
  rw [← hYZ, TensorProduct.tmul_add, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply, map_add]
  change
    (T (dP (1 ⊗ₜ[ℝ] mfderiv IB I B.subtype 1 Y) f)).val.val (1 : G) +
      (T (dP (1 ⊗ₜ[ℝ] mfderiv IK I K.subtype 1 Z) f)).val.val (1 : G) =
    (dQ (1 ⊗ₜ[ℝ] mfderiv IB I B.subtype 1 Y) (T f)).val.val (1 : G) +
      (dQ (1 ⊗ₜ[ℝ] mfderiv IK I K.subtype 1 Z) (T f)).val.val (1 : G)
  rw [hB, hKval]

end Langlands.RealCoveringGroups
