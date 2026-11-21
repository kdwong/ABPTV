import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalStagesLeviEvaluation

/-!
# The ambient Lie action in the comparison of principal series in stages
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance ambientStagesModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance ambientStagesScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance ambientStagesRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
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
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 12000 in
/-- An equivalence with the literal compact evaluation and intertwining
properties determines the normalized parabolic evaluation in the entire
Levi coefficient.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem differentiatedPrincipalStages_parabolic_of_intertwining_equiv
    (j : P →* G) (hj : ContMDiff IP IG ∞ j) (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (hpₛ : Function.Surjective p) (u : K →* G)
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
      ∀ (A : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ T.toSubmodule),
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (v : T.toSubmodule), E (A X v) =
        differentiatedInducedAction (I := IG) u (j.comp B.subtype) σB X (E v)) →
        ∀ Y : GroupLieAlgebra IP P, ∀ v : T.toSubmodule,
          (A (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IG) j Y) v).val.val 1 =
            δ (1 ⊗ₜ[ℝ] Y) (v.val.val 1) := by
  intro B σB F U _ _ _ T _ δ E hE A hLie
  intro Y v
  let Z := (1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IG) j Y
  have hmatch (w : T.toSubmodule) (k : M) :
      (E w).val.val (j (s k)) = (w.val.val 1).val.val (k : L) := by
    have h : w.val.val (a k) = U.toRepresentation k (w.val.val 1) := by
      simpa only [mul_one] using w.val.property k 1
    calc
      _ = (E w).val.val (u (a k)) := congrArg (fun g : G ↦ (E w).val.val g) (hsK k).symm
      _ = (w.val.val (a k)).val.val 1 := hE w (a k)
      _ = (U.toRepresentation k (w.val.val 1)).val.val 1 :=
        congrArg (fun f : U.toSubmodule ↦ f.val.val 1) h
      _ = _ := by
        change (w.val.val 1).val.val (1 * (k : L)) = _
        rw [one_mul]
  exact originalNormalizedPrincipalStages_parabolic_evaluation_on_levi j hj p hp hpₛ u
    D M s hs hDM χ hχ hχM σ (E v) (v.val.val 1) ((A Z v).val.val 1) Y (hmatch v) (fun k ↦
      (congrArg (fun f : F.toSubmodule ↦ f.val.val (j (s k))) (hLie Z v)).symm.trans
        (hmatch (A Z v) k))

end Langlands.RealCoveringGroups
