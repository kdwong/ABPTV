import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint

/-!
# Covariance of evaluation in the compact realization

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance compactEvaluationCovarianceModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactEvaluationCovarianceScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {E H G EP HP P EK HK K C V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [Group P] [TopologicalSpace P] [ChartedSpace HP P] [LieGroup IP ∞ P]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [Group C] [AddCommGroup V] [Module ℂ V]
  (i : C →* K) (ρ : Representation ℂ C V)

private abbrev inducedPart := smoothLocallyFinitePart IK (coind i ρ)

set_option backward.isDefEq.respectTransparency false in
/-- The defining evaluations on the parabolic and compact directions
imply covariance under the compact intersection, provided that the
inducing differential is covariant there and the tangent sum spans.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactEvaluation_covariant
    (j : C →* P) (p : P →* G) (k : K →* G)
    (hp : ContMDiff IP I ∞ p) (hk : ContMDiff IK I ∞ k) (hC : p.comp j = k.comp i)
    (d : GroupLieAlgebra IP P →ₗ[ℝ] Module.End ℂ V)
    (hd : ∀ c Y v, d (LieGroups.lieAdjoint (I := IP) (j c) Y) (ρ c v) = ρ c (d Y v))
    (D : GroupLieAlgebra I G →ₗ[ℝ] (inducedPart (IK := IK) i ρ).toSubmodule →ₗ[ℂ] V)
    (hSpan : Function.Surjective
      ((LieGroups.homLieDifferential (I := IP) (J := I) p).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := IK) (J := I) k).toLinearMap))
    (hP : ∀ Y f, D (LieGroups.homLieDifferential (I := IP) (J := I) p Y) f = d Y (f.val.val 1))
    (hK : ∀ Z f, D (LieGroups.homLieDifferential (I := IK) (J := I) k Z) f =
      (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK)
        (coind i ρ)) Z f).val.val 1)
    (c : C) (X : GroupLieAlgebra I G) (f : (inducedPart (IK := IK) i ρ).toSubmodule) :
    D (LieGroups.lieAdjoint (I := I) (k (i c)) X) ((inducedPart (IK := IK) i ρ).toRepresentation (i c) f) =
      ρ c (D X f) := by
  let W := (inducedPart (IK := IK) i ρ).toSubmodule
  let π := (inducedPart (IK := IK) i ρ).toRepresentation
  let dπ := smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK)
    (coind i ρ))
  let dp := LieGroups.homLieDifferential (I := IP) (J := I) p
  let dk := LieGroups.homLieDifferential (I := IK) (J := I) k
  let Ad := LieGroups.lieAdjoint (I := I) (k (i c))
  have he (w : W) : (π (i c) w).val.val 1 = ρ c (w.val.val 1) :=
    (compactCoinducedEvaluation (IK := IK) i ρ).isIntertwining _ _ c w
  have hc : p (j c) = k (i c) := DFunLike.congr_fun hC c
  have hp' (Y : GroupLieAlgebra IP P) : Ad (dp Y) = dp (LieGroups.lieAdjoint (I := IP) (j c) Y) := by
    change LieGroups.lieAdjoint (I := I) (k (i c)) (dp Y) = _
    rw [← hc]
    exact (LieGroups.homLieDifferential_adjoint p hp (j c) Y).symm
  have hk' (Z : GroupLieAlgebra IK K) : Ad (dk Z) = dk (LieGroups.lieAdjoint (I := IK) (i c) Z) :=
    (LieGroups.homLieDifferential_adjoint k hk (i c) Z).symm
  have h1 (Y : GroupLieAlgebra IP P) : D (Ad (dp Y)) (π (i c) f) = ρ c (D (dp Y) f) := by
    rw [hp', hP, hP, he]
    exact hd c Y _
  have h2 (Z : GroupLieAlgebra IK K) : D (Ad (dk Z)) (π (i c) f) = ρ c (D (dk Z) f) := by
    rw [hk', hK, hK]
    change (dπ (LieGroups.lieAdjoint (I := IK) (i c) Z) (π (i c) f)).val.val 1 =
      ρ c ((dπ Z f).val.val 1)
    rw [← smoothLocallyFiniteDifferential_adjoint _ (i c) Z f]
    exact he (dπ Z f)
  obtain ⟨⟨Y, Z⟩, h⟩ := hSpan X
  change dp Y + dk Z = X at h
  change D (Ad X) (π (i c) f) = ρ c (D X f)
  rw [← h]
  simp only [map_add, LinearMap.add_apply, h1, h2]

omit [LieGroup IK ∞ K] in
set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars carries covariance of the real tangent evaluation
to covariance for the complexified adjoint action.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactEvaluation_liftBaseChange_covariant
    (k : K →* G)
    (D : GroupLieAlgebra I G →ₗ[ℝ] (inducedPart (IK := IK) i ρ).toSubmodule →ₗ[ℂ] V)
    (hD : ∀ c X f, D (LieGroups.lieAdjoint (I := I) (k (i c)) X)
        ((inducedPart (IK := IK) i ρ).toRepresentation (i c) f) = ρ c (D X f))
    (c : C) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : (inducedPart (IK := IK) i ρ).toSubmodule) :
    D.liftBaseChange ℂ (complexifiedGroupAdjoint (I := I) k (i c) X)
      ((inducedPart (IK := IK) i ρ).toRepresentation (i c) f) =
        ρ c (D.liftBaseChange ℂ X f) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    simp only [complexifiedGroupAdjoint_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.smul_apply, map_smul, hD]

end Langlands.RealCoveringGroups
