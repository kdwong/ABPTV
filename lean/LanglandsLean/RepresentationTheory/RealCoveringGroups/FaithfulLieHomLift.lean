import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity
import LieGroups.GraphIntegrationLocalDiffeomorph
import LieGroups.HomomorphismUniqueness

/-! # Lifting a Lie homomorphism through a faithful group inclusion -/

noncomputable section

open LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

private instance faithfulLiftRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨ENat.LEInfty.minSmoothness_le_infty⟩

variable {E F V G H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Group G] [TopologicalSpace G] [T2Space G] [ConnectedSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group H] [TopologicalSpace H] [T2Space H]
  [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
  [Group K] [TopologicalSpace K] [T2Space K]
  [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "L" => 𝓘(ℝ, V)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- A smooth homomorphism from a connected Lie group lifts through a
faithful smooth homomorphism when its Lie homomorphism factors there.
The lift has the specified differential.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_smoothHom_lift_of_injective
    (p : H →* K) (hp : ContMDiff J L ∞ p) (hpi : Function.Injective p)
    (r : G →* K) (hr : ContMDiff I L ∞ r)
    (φ : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra J H)
    (hφ : ∀ v, homLieDifferential («I» := J) («J» := L) p (φ v) =
      homLieDifferential («I» := I) («J» := L) r v) :
    ∃ q : G →* H, ContMDiff I J ∞ q ∧ p.comp q = r ∧
      ∀ v, homLieDifferential («I» := I) («J» := J) q v = φ v := by
  obtain ⟨A⟩ := nonempty_lieHomomorphismGraphIntegration φ
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let a := A.sourceHom
  let b := A.targetHom
  have ha : ContMDiff Iₐ I ∞ a := A.contMDiff_sourceHom
  have hb : ContMDiff Iₐ J ∞ b := A.contMDiff_targetHom
  have hcomm : p.comp b = r.comp a := by
    apply hom_eq_of_homLieDifferential_eq (p.comp b) (r.comp a) (hp.comp hb) (hr.comp ha)
    ext v
    rw [homLieDifferential_comp b p hb hp, homLieDifferential_comp a r ha hr,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change homLieDifferential («I» := J) («J» := L) p
      (homLieDifferential («I» := Iₐ) («J» := J) A.targetHom v) =
        homLieDifferential («I» := I) («J» := L) r
          (homLieDifferential («I» := Iₐ) («J» := I) A.sourceHom v)
    rw [A.differential_relation, hφ]
  have hbi : Function.Bijective a := by
    refine ⟨?_, A.sourceHom_surjective⟩
    intro x y hxy
    apply A.presentation.injective
    apply Prod.ext
    · exact hxy
    · apply hpi
      calc
        p (b x) = r (a x) := DFunLike.congr_fun hcomm x
        _ = r (a y) := congrArg r hxy
        _ = p (b y) := (DFunLike.congr_fun hcomm y).symm
  let e := MulEquiv.ofBijective a hbi
  let D := A.isLocalDiffeomorph_sourceHom.diffeomorphOfBijective hbi
  have hE : ContMDiff Iₐ I ∞ e := ha
  have hE' : ContMDiff I Iₐ ∞ e.symm := by
    have heq : (fun x ↦ e.symm x) = D.symm := by
      funext x
      apply hbi.injective
      exact (e.apply_symm_apply x).trans (D.apply_symm_apply x).symm
    change ContMDiff I Iₐ ∞ (fun x ↦ e.symm x)
    rw [heq]
    exact D.contMDiff_invFun
  let q := b.comp e.symm.toMonoidHom
  refine ⟨q, hb.comp hE', ?_, ?_⟩
  · ext x
    change p (b (e.symm x)) = r x
    rw [show p (b (e.symm x)) = r (e (e.symm x)) from DFunLike.congr_fun hcomm _,
      e.apply_symm_apply]
  · intro v
    change homLieDifferential («I» := I) («J» := J) (b.comp e.symm.toMonoidHom) v = φ v
    rw [homLieDifferential_comp e.symm.toMonoidHom b hE' hb, ContinuousLinearMap.comp_apply]
    change homLieDifferential («I» := Iₐ) («J» := J) A.targetHom
      (homLieDifferential («I» := I) («J» := Iₐ) e.symm.toMonoidHom v) = φ v
    rw [A.differential_relation]
    have hinv := congrArg (fun T : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G ↦ T v)
      (homLieDifferential_symm_comp («I» := I) («J» := Iₐ) e.symm hE' hE)
    change homLieDifferential («I» := Iₐ) («J» := I) A.sourceHom
      (homLieDifferential («I» := I) («J» := Iₐ) e.symm.toMonoidHom v) = v at hinv
    rw [hinv]

end Langlands.RealCoveringGroups
