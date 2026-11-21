import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactStagesCoefficientEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-!
# The compact equivalence for principal series in stages
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance stagesComparisonModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance stagesComparisonScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {P L EL HL G EG HG K EK HK EM HM V : Type*}
  [Group P] [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
  [ChartedSpace HL L] [LieGroup IL ∞ L]
  [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G]
  [Group K] [TopologicalSpace K] [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 12000 in
/-- Under literal compact restriction at both stages, compact transitivity
gives the ambient principal series by evaluation at the Levi identity.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_principalStagesCompact
    (j : P →* G) (p : P →* L) (u : K →* G)
    (D M : Subgroup L) [ChartedSpace HM M]
    (a : M →* K) (ha : ContMDiff IM IK ∞ a) (χ : P →* ℂˣ)
    (σ : Representation ℂ D V) :
    let B := D.comap p
    let σB := scalarCharacterTwist (χ.comp B.subtype) (σ.comp (p.subgroupComap D))
    let F := smoothFiniteCoinducedSubrepresentation IG u (j.comp B.subtype) σB
    let U := smoothFiniteCoinducedSubrepresentation IL M.subtype D.subtype σ
    let _ : AddCommGroup F.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV (j.comp B.subtype) σB) F.toSubmodule
    let _ : AddCommGroup U.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV D.subtype σ) U.toSubmodule
    let N := D.comap M.subtype
    let τ := σ.comp (M.subtype.subgroupComap D)
    let S := smoothLocallyFinitePart IM (coind N.subtype τ)
    let _ : AddCommGroup S.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV N.subtype τ) S.toSubmodule
    let W := smoothLocallyFinitePart IK (coind (a.comp N.subtype) τ)
    let _ : AddCommGroup W.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV (a.comp N.subtype) τ) W.toSubmodule
    let _ : AddCommGroup (coindV a U.toRepresentation) :=
      Submodule.addCommGroup (R := ℂ) (M := K → U.toSubmodule) (coindV a U.toRepresentation)
    let T := smoothLocallyFinitePart IK (coind a U.toRepresentation)
    let _ : AddCommGroup T.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV a U.toRepresentation) T.toSubmodule
    ∀ (eL : Representation.Equiv U.toRepresentation S.toRepresentation)
      (eG : Representation.Equiv F.toRepresentation W.toRepresentation),
      (∀ (w : U.toSubmodule) (k : M), (eL w).val.val k = w.val.val (k : L)) →
      (∀ (f : F.toSubmodule) (k : K), (eG f).val.val k = f.val.val (u k)) →
      ∃ E : Representation.Equiv T.toRepresentation F.toRepresentation,
        ∀ (v : T.toSubmodule) (k : K), (E v).val.val (u k) = (v.val.val k).val.val 1 := by
  intro B σB F U _ _ N τ S _ W _ _ T _ eL eG hL hG
  obtain ⟨b, hb⟩ := exists_equiv_compactInductionStages_of_coefficients (IK := IK) (IC := IM)
    N.subtype a ha τ U.toRepresentation eL
  let E : Representation.Equiv T.toRepresentation F.toRepresentation := b.trans eG.symm
  have hE (v : T.toSubmodule) (k : K) : (E v).val.val (u k) = (v.val.val k).val.val 1 := by
    have h := hG (E v) k
    have he : eG (E v) = b v := eG.apply_symm_apply (b v)
    rw [he] at h
    exact h.symm.trans ((hb v k).trans (hL (v.val.val k) 1))
  exact ⟨E, hE⟩

end Langlands.RealCoveringGroups
