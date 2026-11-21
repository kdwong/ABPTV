import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedTransitivity

/-!
# Induction in stages on smooth locally finite compact realizations
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance compactStagesModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactStagesScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {M C K EC HC EK HK V : Type*}
  [Group M] [Group C] [Group K] [TopologicalSpace C] [TopologicalSpace K]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IC : ModelWithCorners ℝ EC HC} {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HC C] [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Transitivity on equivariant functions restricts to the smooth locally
finite compact realizations, including smooth local finiteness of the
intermediate coefficients.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_smoothCompactCoinduced_inStages
    (i : M →* C) (j : C →* K) (hj : ContMDiff IC IK ∞ j)
    (σ : Representation ℂ M V) :
    let S := smoothLocallyFinitePart IC (coind i σ)
    let _ : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) (M := coindV i σ) S.toSubmodule
    let _ : AddCommGroup (coindV j S.toRepresentation) :=
      Submodule.addCommGroup (R := ℂ) (M := K → S.toSubmodule) (coindV j S.toRepresentation)
    let T := smoothLocallyFinitePart IK (coind j S.toRepresentation)
    let W := smoothLocallyFinitePart IK (coind (j.comp i) σ)
    ∃ e : Representation.Equiv T.toRepresentation W.toRepresentation,
      ∀ f k, (e f).val.val k = ((f.val.val k).val).val 1 := by
  intro S _ _ T W
  let ρ := coind i σ
  let : AddCommGroup (coindV j ρ) :=
    Submodule.addCommGroup (R := ℂ) (M := K → coindV i σ) (coindV j ρ)
  let π := coind j ρ
  let τ := coind (j.comp i) σ
  let a : S.toRepresentation.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype, fun c ↦ by ext f; rfl⟩
  let A := coindMap j a
  have hA : Function.Injective A := by
    intro f g h
    apply Subtype.ext
    funext k
    apply Subtype.ext
    exact congrArg (fun u : coindV j ρ ↦ u.val k) h
  let E : Representation.Equiv π τ := coinducedTransitivity i j σ
  let F := E.toIntertwiningMap.comp A
  let Q : T.toRepresentation.IntertwiningMap W.toRepresentation := smoothLocallyFinitePartMap IK F
  have hQ (f : T.toSubmodule) : (Q f).val = E (A f.val) := rfl
  have hQi : Function.Injective Q := by
    intro f g h
    apply Subtype.ext
    exact hA (E.injective ((hQ f).symm.trans ((congrArg Subtype.val h).trans (hQ g))))
  have hQs : Function.Surjective Q := by
    intro w
    let v := E.symm w.val
    have hv : v ∈ smoothLocallyFinitePart IK π := by
      change E.symm w.val ∈ smoothLocallyFinitePart IK π
      exact map_mem_smoothLocallyFinitePart (I := IK) (ρ := τ) (τ := π)
        E.symm.toIntertwiningMap w.property
    let U := smoothLocallyFinitePart IK π
    let : AddCommGroup U.toSubmodule := Submodule.addCommGroup (R := ℂ) (M := coindV j ρ) U.toSubmodule
    let u : U.toSubmodule := ⟨v, hv⟩
    have hsm := (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) π).comp j hj
    have hvS (k : K) : v.val k ∈ S := by
      have h := map_mem_smoothLocallyFinitePart (I := IC) (compactCoinducedEvaluation (IK := IK) j ρ)
        (hsm (U.toRepresentation k u))
      change v.val (1 * k) ∈ S at h
      simpa only [one_mul] using h
    let g : coindV j S.toRepresentation := ⟨fun k ↦ ⟨v.val k, hvS k⟩, fun c k ↦ by
      apply Subtype.ext
      exact v.property c k⟩
    have hg : A g = v := by
      apply Subtype.ext
      rfl
    have hgT : g ∈ T := by
      apply (mem_smoothLocallyFinitePart_iff_of_injective (I := IK) A hA g).mp
      rw [hg]
      exact hv
    refine ⟨⟨g, hgT⟩, Subtype.ext ?_⟩
    rw [hQ, hg]
    exact E.apply_symm_apply w.val
  let e := Representation.Equiv.mk (LinearEquiv.ofBijective Q.toLinearMap ⟨hQi, hQs⟩)
    Q.isIntertwining'
  exact ⟨e, fun _ _ ↦ rfl⟩

end Langlands.RealCoveringGroups
