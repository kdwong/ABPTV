import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieStructure
import LieGroups.HomomorphismLieAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Coordinate projections on the tangent of a finite product -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable
    {ι E H : Type*} [finι : Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
    (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    (hp : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hi : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
include hp hi

omit finι in
set_option maxHeartbeats 600000 in
/-- The differentials of coordinate projection and inclusion compose to the
identity on the same factor and to zero on distinct factors. -/
theorem factorProjectionDifferential_compositions :
    let D (i : ι) : GroupLieAlgebra I (∀ j, G j) →L[ℝ] GroupLieAlgebra (I' i) (G i) :=
      LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)
    let C (i : ι) : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra I (∀ j, G j) :=
      LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i)
    (∀ i Y, D i (C i Y) = Y) ∧ (∀ i j, j ≠ i → ∀ Y, D j (C i Y) = 0) := by
  intro D C
  have hcomp (i j : ι) :
      (D j).comp (C i) = LieGroups.homLieDifferential (I := I' i) (J := I' j)
        ((Pi.evalMonoidHom G j).comp (MonoidHom.mulSingle G i)) :=
    (LieGroups.homLieDifferential_comp (MonoidHom.mulSingle G i) (Pi.evalMonoidHom G j)
      (hi i) (hp j)).symm
  have hdiag (i : ι) (Y : GroupLieAlgebra (I' i) (G i)) : D i (C i Y) = Y := by
    have h := hcomp i i
    have he : (Pi.evalMonoidHom G i).comp (MonoidHom.mulSingle G i) = MonoidHom.id (G i) := by
      ext y
      exact Pi.mulSingle_eq_same i y
    rw [he, LieGroups.homLieDifferential_id] at h
    exact congrArg (fun L : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra (I' i) (G i) ↦
      L Y) h
  have hoff (i j : ι) (hji : j ≠ i) (Y : GroupLieAlgebra (I' i) (G i)) :
      D j (C i Y) = 0 := by
    have h := hcomp i j
    have he : (Pi.evalMonoidHom G j).comp (MonoidHom.mulSingle G i) = 1 := by
      ext y
      exact Pi.mulSingle_eq_of_ne hji y
    rw [he] at h
    change (D j).comp (C i) = mfderiv (I' i) (I' j) (fun _ : G i ↦ (1 : G j)) 1 at h
    rw [mfderiv_const] at h
    exact congrArg (fun L : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra (I' j) (G j) ↦
      L Y) h
  exact ⟨hdiag, hoff⟩

include finι

set_option maxHeartbeats 600000 in
/-- The real differentials of the actual projection maps attain every
tuple of factor tangent directions.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem surjective_realPiFactorProjections :
    Function.Surjective (fun (X : GroupLieAlgebra I (∀ j, G j)) i ↦
      LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X) := by
  obtain ⟨hdiag, hoff⟩ := factorProjectionDifferential_compositions I I' hp hi
  let D (i : ι) : GroupLieAlgebra I (∀ j, G j) →L[ℝ] GroupLieAlgebra (I' i) (G i) :=
    LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)
  let C (i : ι) : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra I (∀ j, G j) :=
    LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i)
  intro Y
  refine ⟨∑ i, C i (Y i), funext fun j ↦ ?_⟩
  change D j (∑ i, C i (Y i)) = Y j
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact hdiag j (Y j)
  · intro i _ hij
    exact hoff i j (Ne.symm hij) (Y i)

set_option maxHeartbeats 900000 in
/-- The complexified differentials of the actual coordinate projections
map onto the product of the complexified factor Lie algebras.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem surjective_complexifiedPiFactorProjections :
    let p (i : ι) : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ[ℂ]
        (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i))
    Function.Surjective (fun Z i ↦ p i Z) := by
  intro p
  let L (i : ι) := GroupLieAlgebra (I' i) (G i)
  let D : GroupLieAlgebra I (∀ j, G j) →ₗ[ℝ] (∀ i, L i) :=
    LinearMap.pi (fun i ↦
      (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)).toLinearMap)
  have hD : Function.Surjective D := surjective_realPiFactorProjections I I' hp hi
  let F := TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ D
  have hF : Function.Surjective F := LinearMap.lTensor_surjective ℂ hD
  let e := TensorProduct.piRight ℝ ℂ ℂ L
  have he : e.toLinearMap.comp F = LinearMap.pi p := by
    apply LinearMap.restrictScalars_injective ℝ
    apply TensorProduct.ext'
    intro z x
    ext i
    simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, F, e, D, p,
      TensorProduct.AlgebraTensorModule.lTensor_tmul, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, TensorProduct.AlgebraTensorModule.map_tmul,
      LinearMap.id_apply, LinearMap.pi_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
  change Function.Surjective (LinearMap.pi p)
  rw [← he]
  exact e.surjective.comp hF

end Langlands.RealCoveringGroups
