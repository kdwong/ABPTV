import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactInductionStages

/-!
# Compact induction in stages under a coefficient equivalence
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance stagesEquivModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance stagesEquivScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {M C K EC HC EK HK V U : Type*}
  [Group M] [Group C] [Group K] [TopologicalSpace C] [TopologicalSpace K]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IC : ModelWithCorners ℝ EC HC} {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HC C] [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Compact induction in stages applies to any coefficient representation
identified with the smooth compact realization of the intermediate
induction. The comparison retains evaluation at the intermediate identity.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_compactInductionStages_of_coefficients
    (i : M →* C) (j : C →* K) (hj : ContMDiff IC IK ∞ j)
    (σ : Representation ℂ M V) (ρ : Representation ℂ C U) :
    let S := smoothLocallyFinitePart IC (coind i σ)
    let _ : AddCommGroup S.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i σ) S.toSubmodule
    ∀ a : Representation.Equiv ρ S.toRepresentation,
      let T := smoothLocallyFinitePart IK (coind j ρ)
      let W := smoothLocallyFinitePart IK (coind (j.comp i) σ)
      ∃ e : Representation.Equiv T.toRepresentation W.toRepresentation,
        ∀ f k, (e f).val.val k = (a (f.val.val k)).val.val 1 := by
  intro S _ a T W
  let : AddCommGroup (coindV j S.toRepresentation) :=
    Submodule.addCommGroup (R := ℂ) (M := K → S.toSubmodule) (coindV j S.toRepresentation)
  let A := smoothLocallyFinitePartMap IK (coindMap j a.toIntertwiningMap)
  let B := smoothLocallyFinitePartMap IK (coindMap j a.symm.toIntertwiningMap)
  have hleft (f : T.toSubmodule) : B (A f) = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact a.symm_apply_apply (f.val.val k)
  have hright (f : (smoothLocallyFinitePart IK (coind j S.toRepresentation)).toSubmodule) :
      A (B f) = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact a.apply_symm_apply (f.val.val k)
  obtain ⟨e, he⟩ := exists_equiv_smoothCompactCoinduced_inStages i j hj σ
  let eA := A.ofBijective ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  refine ⟨eA.trans e, ?_⟩
  intro f k
  change (e (A f)).val.val k = _
  exact he (A f) k

end Langlands.RealCoveringGroups
