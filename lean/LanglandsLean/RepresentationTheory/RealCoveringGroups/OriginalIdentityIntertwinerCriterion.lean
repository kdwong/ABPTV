import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedRestriction
import Mathlib.Tactic

/-!
# Original Lie intertwining from identity evaluations

Actual compact covariance transports the identity evaluation to every
original compact point. Original inducing covariance and the original
product decomposition determine the full original functions. Finally
complex linearity extends from the original real tangent Lie algebra.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalIdentityIntertwinerRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- An actual compact intertwiner of the original smooth inducing spaces
intertwines their full complex Lie actions if their original real Lie
evaluations agree at the original group identity.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem differentiatedInduction_intertwining_of_identity_evaluation
    {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K : Subgroup G) (σ τ : Representation ℂ B V)
    (hBK : ∀ g : G, ∃ b : B, ∃ u : K, (b : G) * (u : G) = g) :
    let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
    let Q := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype τ
    let dP := differentiatedInducedAction (I := I) K.subtype B.subtype σ
    let dQ := differentiatedInducedAction (I := I) K.subtype B.subtype τ
    ∀ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (X : GroupLieAlgebra I G) (f : P.toSubmodule),
        (T (dP (1 ⊗ₜ[ℝ] X) f)).val.val (1 : G) =
          (dQ (1 ⊗ₜ[ℝ] X) (T f)).val.val (1 : G)) →
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f) := by
  classical
  dsimp only
  let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
  let Q := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype τ
  let dP := differentiatedInducedAction (I := I) K.subtype B.subtype σ
  let dQ := differentiatedInducedAction (I := I) K.subtype B.subtype τ
  intro T hidentity
  have hTP (u : K) (f : P.toSubmodule) :
      T (P.toRepresentation u f) = Q.toRepresentation u (T f) :=
    T.isIntertwining P.toRepresentation Q.toRepresentation u f
  have hcovP (u : K) (X : GroupLieAlgebra I G) (f : P.toSubmodule) :
      P.toRepresentation u (dP (1 ⊗ₜ[ℝ] X) f) =
        dP (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (u : G) X)
          (P.toRepresentation u f) := by
    have h := differentiatedInducedAction_covariant (I := I) K.subtype B.subtype σ u
      (1 ⊗ₜ[ℝ] X) f
    simp only [TensorProduct.map_tmul, LinearMap.id_apply] at h
    change P.toRepresentation u (dP (1 ⊗ₜ[ℝ] X) f) =
      dP (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (u : G) X)
        (P.toRepresentation u f) at h
    exact h
  have hcovQ (u : K) (X : GroupLieAlgebra I G) (f : Q.toSubmodule) :
      Q.toRepresentation u (dQ (1 ⊗ₜ[ℝ] X) f) =
        dQ (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (u : G) X)
          (Q.toRepresentation u f) := by
    have h := differentiatedInducedAction_covariant (I := I) K.subtype B.subtype τ u
      (1 ⊗ₜ[ℝ] X) f
    simp only [TensorProduct.map_tmul, LinearMap.id_apply] at h
    change Q.toRepresentation u (dQ (1 ⊗ₜ[ℝ] X) f) =
      dQ (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (u : G) X)
        (Q.toRepresentation u f) at h
    exact h
  have hreal (X : GroupLieAlgebra I G) (f : P.toSubmodule) :
      T (dP (1 ⊗ₜ[ℝ] X) f) = dQ (1 ⊗ₜ[ℝ] X) (T f) := by
    apply Subtype.ext
    apply restrictCoinduced_injective B K τ hBK
    apply Subtype.ext
    funext u
    change (T (dP (1 ⊗ₜ[ℝ] X) f)).val.val (u : G) =
      (dQ (1 ⊗ₜ[ℝ] X) (T f)).val.val (u : G)
    calc
      _ = (Q.toRepresentation u (T (dP (1 ⊗ₜ[ℝ] X) f))).val.val (1 : G) := by
        change (T (dP (1 ⊗ₜ[ℝ] X) f)).val.val (u : G) =
          (T (dP (1 ⊗ₜ[ℝ] X) f)).val.val ((1 : G) * (u : G))
        rw [one_mul]
      _ = (T (P.toRepresentation u (dP (1 ⊗ₜ[ℝ] X) f))).val.val (1 : G) := by
        rw [hTP]
      _ = (T (dP (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (u : G) X)
          (P.toRepresentation u f))).val.val (1 : G) := by rw [hcovP]
      _ = (dQ (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (u : G) X)
          (T (P.toRepresentation u f))).val.val (1 : G) := hidentity _ _
      _ = (dQ (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (u : G) X)
          (Q.toRepresentation u (T f))).val.val (1 : G) := by rw [hTP]
      _ = (Q.toRepresentation u (dQ (1 ⊗ₜ[ℝ] X) (T f))).val.val (1 : G) := by
        rw [hcovQ]
      _ = _ := by
        change (dQ (1 ⊗ₜ[ℝ] X) (T f)).val.val ((1 : G) * (u : G)) =
          (dQ (1 ⊗ₜ[ℝ] X) (T f)).val.val (u : G)
        rw [one_mul]
  intro X f
  induction X using TensorProduct.induction_on with
  | zero =>
    rw [map_zero dP, map_zero dQ]
    change T (0 : P.toSubmodule) = (0 : Q.toSubmodule)
    exact map_zero T
  | tmul c X =>
    have ht : c ⊗ₜ[ℝ] X = c • (1 ⊗ₜ[ℝ] X) := by
      symm
      simpa only [smul_eq_mul, mul_one] using
        (TensorProduct.smul_tmul' (R := ℝ) c (1 : ℂ) X)
    rw [ht]
    simpa only [map_smul, LinearMap.smul_apply] using
      congrArg (fun v : Q.toSubmodule ↦ c • v) (hreal X f)
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY]

end Langlands.RealCoveringGroups
