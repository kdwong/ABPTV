import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalStagesEvaluation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedRestriction

/-!
# Parabolic evaluation in the full Levi coefficient
-/

noncomputable section

open Representation
open scoped BigOperators Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance principalStagesLeviRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The parabolic evaluation identity determines the entire Levi coefficient
from its values on the compact Levi subgroup.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem originalNormalizedPrincipalStages_parabolic_evaluation_on_levi
    {P EP HP L EL HL G EG HG K V : Type*}
    [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
    [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
    [FiniteDimensional ℝ EL] [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    [ChartedSpace HL L] [LieGroup IL ∞ L]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    [ChartedSpace HG G] [LieGroup IG ∞ G] [Group K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V]
    (j : P →* G) (hj : ContMDiff IP IG ∞ j) (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (hpₛ : Function.Surjective p) (i : K →* G)
    (D M : Subgroup L) (s : M →* P) (hs : ∀ k : M, p (s k) = (k : L))
    (hDM : ∀ l : L, ∃ d : D, ∃ k : M, (d : L) * (k : L) = l)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (hχM : ∀ k : M, χ (s k) = 1)
    (σ : Representation ℂ D V) :
    let B := D.comap p
    let σB := scalarCharacterTwist (χ.comp B.subtype) (σ.comp (p.subgroupComap D))
    let F := smoothFiniteCoinducedSubrepresentation IG i (j.comp B.subtype) σB
    let W := smoothFiniteCoinducedSubrepresentation IL M.subtype D.subtype σ
    let _ : AddCommGroup W.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV D.subtype σ) W.toSubmodule
    let δ := normalizedParabolicInducingLieAction p hp χ hχ
      (differentiatedInducedAction (I := IL) M.subtype D.subtype σ)
    ∀ (f : F.toSubmodule) (w w' : W.toSubmodule)
      (Y : GroupLieAlgebra IP P),
      (∀ k : M, f.val.val (j (s k)) = w.val.val (k : L)) →
      (∀ k : M,
        (differentiatedInducedAction (I := IG) i (j.comp B.subtype) σB
          (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IG) j Y) f).val.val (j (s k)) =
          w'.val.val (k : L)) →
      w' = δ (1 ⊗ₜ[ℝ] Y) w := by
  intro B σB F W _ δ f w w' Y h h'
  apply Subtype.ext
  apply restrictCoinduced_injective D M σ hDM
  apply Subtype.ext
  funext k
  change w'.val.val (k : L) = (δ (1 ⊗ₜ[ℝ] Y) w).val.val (k : L)
  exact (h' k).symm.trans (originalNormalizedPrincipalStages_parabolic_evaluation_at_compact
    j hj p hp hpₛ i D M s hs hDM χ hχ hχM σ f w h Y k)

end Langlands.RealCoveringGroups
