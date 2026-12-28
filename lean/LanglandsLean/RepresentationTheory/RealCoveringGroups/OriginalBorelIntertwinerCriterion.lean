import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CoinducedRestriction
import Mathlib.Tactic
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SmoothInducedCompactAction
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

/-!
## Original Lie intertwining from identity evaluations

Actual compact covariance transports the identity evaluation to every
original compact point. Original inducing covariance and the original
product decomposition determine the full original functions. Finally
complex linearity extends from the original real tangent Lie algebra.
-/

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

/-!
## Compact intertwiners and the actual original compact differentials

Use the same finite-dimensional smooth original orbit space twice: its
actual inclusion in the original source and that inclusion followed by
the actual compact intertwiner. The original differentiated-induction
identity identifies both maps with the same actual finite orbit derivative.
-/

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every actual compact intertwiner between original smooth finite
inducing spaces automatically intertwines their actual compact Lie
differentials, without an ambient finite-generation assumption.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem compact_intertwiner_differentiatedInduction_compact_differential
    {E H EK HK G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (B K : Subgroup G) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hi : ContMDiff IK I ∞ (K.subtype : K → G))
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (σ τ : Representation ℂ B V) :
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
  intro T Y f
  have hρ := isSmoothLocallyFinite_smoothFiniteCoinduced I IK
    K.subtype B.subtype σ hi
  obtain ⟨S, hfS, hS, hSs⟩ := hρ f
  have hSs : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hSs
  let := hS
  let fS : S.toSubmodule := ⟨f, hfS⟩
  let j : Representation.IntertwiningMap S.toRepresentation P.toRepresentation := {
    toLinearMap := S.toSubmodule.subtype
    isIntertwining' u := by ext v; rfl }
  have hsource := differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
    (I := I) K.subtype B.subtype σ hi S.toRepresentation hS hSs j fS Y
  have htarget := differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
    (I := I) K.subtype B.subtype τ hi S.toRepresentation hS hSs (T.comp j) fS Y
  exact (congrArg T hsource).symm.trans htarget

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
