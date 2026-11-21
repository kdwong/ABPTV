import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedPrincipalStagesComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInductionTransport

/-!
# The ambient Lie action in the comparison of principal series in stages
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance principalStagesTransportModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance principalStagesTransportScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance principalStagesTransportRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {P EP HP L EL HL G EG HG K EK HK V : Type*}
  [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
  [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
  [FiniteDimensional ℝ EL] [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
  [ChartedSpace HL L] [LieGroup IL ∞ L]
  [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G]
  [Group K] [TopologicalSpace K] [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 12000 in
/-- A compact equivalence satisfying evaluation at the Levi identity
identifies the actual differentiated principal series with the staged
action. The latter has the compact differential and the full normalized
Levi coefficient as its parabolic evaluation.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_differentiatedPrincipalStages_of_compactEquiv
    (j : P →* G) (hj : ContMDiff IP IG ∞ j) (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (hpₛ : Function.Surjective p) (u : K →* G) (hu : ContMDiff IK IG ∞ u)
    (D M : Subgroup L) (a : M →* K) (s : M →* P)
    (hs : ∀ k : M, p (s k) = (k : L)) (hsK : ∀ k : M, u (a k) = j (s k))
    (hDM : ∀ l : L, ∃ d : D, ∃ k : M, (d : L) * (k : L) = l)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (hχM : ∀ k : M, χ (s k) = 1)
    (σ : Representation ℂ D V) :
    let B := D.comap p
    let σB := scalarCharacterTwist (χ.comp B.subtype) (σ.comp (p.subgroupComap D))
    let F := smoothFiniteCoinducedSubrepresentation IG u (j.comp B.subtype) σB
    let U := smoothFiniteCoinducedSubrepresentation IL M.subtype D.subtype σ
    let _ : AddCommGroup F.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV (j.comp B.subtype) σB) F.toSubmodule
    let _ : AddCommGroup U.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV D.subtype σ) U.toSubmodule
    let _ : AddCommGroup (coindV a U.toRepresentation) :=
      Submodule.addCommGroup (R := ℂ) (M := K → U.toSubmodule) (coindV a U.toRepresentation)
    let T := smoothLocallyFinitePart IK (coind a U.toRepresentation)
    let _ : AddCommGroup T.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV a U.toRepresentation) T.toSubmodule
    let δ := normalizedParabolicInducingLieAction p hp χ hχ
      (differentiatedInducedAction (I := IL) M.subtype D.subtype σ)
    ∀ (E : Representation.Equiv T.toRepresentation F.toRepresentation),
      (∀ (v : T.toSubmodule) (k : K), (E v).val.val (u k) = (v.val.val k).val.val 1) →
      ∃ A : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ T.toSubmodule,
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (v : T.toSubmodule), E (A X v) =
          differentiatedInducedAction (I := IG) u (j.comp B.subtype) σB X (E v)) ∧
        (∀ (k : K) (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (v : T.toSubmodule),
          T.toRepresentation k (A X v) =
          A (complexifiedGroupAdjoint (I := IG) u k X) (T.toRepresentation k v)) ∧
        (∀ Z : GroupLieAlgebra IK K,
          A (1 ⊗ₜ[ℝ] mfderiv IK IG u 1 Z) =
            smoothLocallyFiniteDifferential
              (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind a U.toRepresentation)) Z) ∧
        ∀ Y : GroupLieAlgebra IP P, ∀ v : T.toSubmodule,
          (A (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IG) j Y) v).val.val 1 =
            δ (1 ⊗ₜ[ℝ] Y) (v.val.val 1) := by
  have evaluation := differentiatedPrincipalStages_parabolic_of_intertwining_equiv
    (IP := IP) (IL := IL) (IG := IG) (IK := IK)
    j hj p hp hpₛ u D M a s hs hsK hDM χ hχ hχM σ
  intro B σB F U _ _ _ T _ δ E hE
  let hT : IsSmoothLocallyFinite (I := IK) T.toRepresentation :=
    isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind a U.toRepresentation)
  let : Module ℝ T.toSubmodule := Module.restrictScalars ℝ ℂ T.toSubmodule
  let : IsScalarTower ℝ ℂ T.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ T.toSubmodule
  have transport := exists_differentiatedInducedAction_transport (IG := IG) (IK := IK)
    (W := T.toSubmodule) u (j.comp B.subtype) σB hu T.toRepresentation hT E
  obtain ⟨A, hLie, hCov, hK⟩ := transport
  refine ⟨A, hLie, hCov, hK, ?_⟩
  exact evaluation E hE A hLie
end Langlands.RealCoveringGroups

