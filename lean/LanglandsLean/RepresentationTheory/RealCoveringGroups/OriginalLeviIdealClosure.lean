import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanDerivedIdealClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots

/-! # Algebraic closure of a derived ideal -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori LieGroups Matrix
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth RealGroupPoints.charts RealGroupPoints.lieGroup RealGroupPoints.hausdorff


attribute [local instance] LieRing.ofAssociativeRing

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A derived ideal has an algebraic closure with the prescribed Lie algebra
when a split torus contains the central directions of the ambient Lie algebra.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedIdealClosure_of_splitTorus
    (M A : Grp (Over (Spec R))) [IsAffine M.X.left] [Smooth M.X.hom]
    [FiniteDimensional ℝ (Tangent M)] [HasCentralRadical ℝ (Tangent M)]
    [IsAffine A.X.left] [Smooth A.X.hom] (hA : IsSplitTorus ℝ A) (k : A ⟶ M)
    (hcenter : (center ℝ (Tangent M)).toSubmodule ≤
      (homLieDifferential (I := Chart A) (J := Chart M) (realGroupHom k)).toLinearMap.range)
    (I : LieIdeal ℝ (derivedSeries ℝ (Tangent M) 1)) :
    let D := derivedSeries ℝ (Tangent M) 1
    let j := D.incl.comp I.incl
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ M) (hQa : IsAffine Q.X.left)
      (hQs : Smooth Q.X.hom),
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      letI := hQa
      letI := hQs
      ∃ e : Tangent Q ≃ₗ⁅ℝ⁆ I,
        (∀ X, j (e X) = homLieDifferential (I := Chart Q) (J := Chart M) (realGroupHom i) X) ∧
        ∀ b : Γ(M.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
          ∀ x ∈ lieSubalgebraSubgroup j.range, realPointsEvaluation M.X.left x b = 0 := by
  intro D j
  let B := j.range
  obtain ⟨Q, i, hQa, hQs, hi, hQc, hLower, hvan⟩ :=
    exists_realSubgroupClosure_lieSubalgebra_le_differential M B
  let := hQa
  let := hQs
  let q := homLieDifferential (I := Chart Q) (J := Chart M) (realGroupHom i)
  let : LieAlgebra.IsKilling ℝ D := isKilling_derivedSeries
  have hRange : q.toLinearMap.range ≤ B.toSubmodule := by
    intro X hX
    have hUpper : X ∈ (LieAlgebra.center ℝ (Tangent M)).toSubmodule ⊔ B.toSubmodule := by
      obtain ⟨Z, rfl⟩ := hX
      have hBmap : I.toLieSubalgebra.map D.incl = B := by
        ext x
        exact ⟨fun ⟨y, hy, e⟩ ↦ ⟨⟨y, hy⟩, e⟩, fun ⟨y, e⟩ ↦ ⟨y.val, y.property, e⟩⟩
      rw [← hBmap]
      refine mem_center_sup_derivedIdeal_of_lie_killingCompl_eq_zero I (q Z) fun Y ↦ ?_
      apply lie_eq_zero_of_mem_realSubgroupClosure_differential M Q i B hvan
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      have hdisj : Disjoint I I.killingCompl := I.isCompl_killingCompl.disjoint
      have hz : ⁅Y.val, y⁆ ∈ I ⊓ I.killingCompl :=
        ⟨lie_mem_right ℝ D I Y.val y hy, lie_mem_left ℝ D I.killingCompl Y.val y Y.property⟩
      rw [hdisj.eq_bot] at hz
      exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hz)
    obtain ⟨Z, hZ, Y, hY, hsum⟩ := Submodule.mem_sup.mp hUpper
    have hz : Z = 0 := by
      by_contra hne
      obtain ⟨z, hz⟩ := hcenter hZ
      obtain ⟨f, hf, hfZ⟩ := exists_regularFunction_vanishing_derived_of_central_mem_splitTorus
        M A hA k Z hZ hne z hz
      have hB (x : RP M) (hx : x ∈ lieSubalgebraSubgroup B) :
          realPointsEvaluation M.X.left x f = 0 := by
        apply hf x
        apply lieSubalgebraSubgroup_mono (T := D.toLieSubalgebra) ?_ hx
        rintro _ ⟨v, rfl⟩
        exact v.val.property
      let δ := mvfderiv (Chart M) (fun x : RP M ↦ realPointsEvaluation M.X.left x f) 1
      have hδ (W : Tangent M) (hW : W ∈ q.toLinearMap.range) : δ W = 0 := by
        obtain ⟨w, rfl⟩ := hW
        exact mvfderiv_eval_eq_zero_on_realSubgroupClosure_differential M Q i B hvan f hB w
      have h := hδ X hX
      rw [← hsum, map_add, hδ Y (hLower hY), add_zero] at h
      exact hfZ h
    rw [hz, zero_add] at hsum
    exact hsum ▸ hY
  let dq := homLieHom (realGroupHom i) (realGroupHom_smooth i)
  let g := i.hom.hom.left
  let : g.IsOver (Spec R) := ⟨i.hom.hom.w⟩
  let : IsMonHom (g.asOver (Spec R)) := inferInstanceAs (IsMonHom i.hom.hom)
  let : IsClosedImmersion g := hi
  have hdi : Function.Injective dq := injective_mfderiv_realPointsMap_one Q.X.left g
  have hji : Function.Injective j := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hr : dq.range = j.range :=
    LieSubalgebra.toSubmodule_injective (le_antisymm hRange hLower)
  let c := LieEquiv.ofEq dq.range j.range
    (congrArg (fun T : LieSubalgebra ℝ (Tangent M) ↦ (T : Set (Tangent M))) hr)
  let e := (dq.equivRangeOfInjective hdi).trans (c.trans (j.equivRangeOfInjective hji).symm)
  refine ⟨Q, i, hQa, hQs, hi, hQc, e, fun X ↦ ?_, hvan⟩
  change j (e X) = dq X
  exact congrArg Subtype.val ((j.equivRangeOfInjective hji).apply_symm_apply (c (dq.equivRangeOfInjective hdi X)))

end Langlands.RealCoveringGroups
