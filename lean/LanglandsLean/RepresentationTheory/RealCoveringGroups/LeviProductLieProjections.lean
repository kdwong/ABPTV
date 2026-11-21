import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductTangent
import LieGroups.HomomorphismLieAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Coordinate projections on the tangent of a finite product -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 600000 in
private theorem factorProjectionDifferential_compositions
    {ι E H : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
    (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    (hp : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hi : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i)) :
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

set_option maxHeartbeats 600000 in
/-- The real differentials of the actual projection maps attain every
tuple of factor tangent directions.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem surjective_realPiFactorProjections
    {ι E H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
    (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    (hp : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hi : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i)) :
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

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The real Lie algebra of the prescribed product is identified
with the coordinatewise product by the differentials of the actual
factor projections.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_realLinearEquiv_piFactorProjections
    {ι E H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, CompleteSpace (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    (hp : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hi : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i)) :
    ∃ e : GroupLieAlgebra I (∀ i, G i) ≃ₗ[ℝ] (∀ i, GroupLieAlgebra (I' i) (G i)),
      (∀ X i, e X i = LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X) ∧
      ∀ X Y i, e ⁅X, Y⁆ i = ⁅e X i, e Y i⁆ := by
  let D (i : ι) := LieGroups.homLieHom (Pi.evalMonoidHom G i) (hp i)
  let C (i : ι) := LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i)
  let F : GroupLieAlgebra I (∀ i, G i) →ₗ[ℝ] (∀ i, GroupLieAlgebra (I' i) (G i)) :=
    { toFun := fun X i ↦ D i X
      map_add' := fun X Y ↦ funext fun i ↦ map_add (D i) X Y
      map_smul' := fun a X ↦ funext fun i ↦ map_smul (D i) a X }
  have hF : Function.Injective F := by
    intro X Y h
    calc
      X = ∑ i, C i (D i X) := (sum_factorLieDifferential_eq_self I I' hp hi X).symm
      _ = ∑ i, C i (D i Y) := Finset.sum_congr rfl fun i _ ↦ congrArg (C i) (congrFun h i)
      _ = Y := sum_factorLieDifferential_eq_self I I' hp hi Y
  exact ⟨LinearEquiv.ofBijective F ⟨hF, surjective_realPiFactorProjections I I' hp hi⟩,
    fun _ _ ↦ rfl, fun X Y i ↦ (D i).map_lie X Y⟩

set_option maxHeartbeats 900000 in
/-- The complexified differentials of the actual coordinate projections
map onto the product of the complexified factor Lie algebras.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem surjective_complexifiedPiFactorProjections
    {ι E H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
    (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    (hp : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hi : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i)) :
    let p (i : ι) : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ[ℂ]
        (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i))
    Function.Surjective (fun Z i ↦ p i Z) := by
  intro p
  let D (i : ι) : GroupLieAlgebra I (∀ j, G j) →L[ℝ] GroupLieAlgebra (I' i) (G i) :=
    LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)
  let C (i : ι) : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra I (∀ j, G j) :=
    LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i)
  obtain ⟨hdiag, hoff⟩ := factorProjectionDifferential_compositions I I' hp hi
  let s (i : ι) : (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) →ₗ[ℂ]
      (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (C i).toLinearMap
  have hpp (i : ι) (Z : ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) : p i (s i Z) = Z := by
    induction Z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ']
    | tmul z Y =>
      change TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (D i).toLinearMap
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (C i).toLinearMap
          (z ⊗ₜ[ℝ] Y)) = z ⊗ₜ[ℝ] Y
      simp only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe]
      exact congrArg (fun U : GroupLieAlgebra (I' i) (G i) ↦ z ⊗ₜ[ℝ] U) (hdiag i Y)
  have hpq (i j : ι) (hji : j ≠ i) (Z : ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) :
      p j (s i Z) = 0 := by
    induction Z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ', add_zero]
    | tmul z Y =>
      change TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (D j).toLinearMap
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (C i).toLinearMap
          (z ⊗ₜ[ℝ] Y)) = 0
      simp only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe]
      simpa only [TensorProduct.tmul_zero] using
        congrArg (fun U : GroupLieAlgebra (I' j) (G j) ↦ z ⊗ₜ[ℝ] U) (hoff i j hji Y)
  intro Z
  refine ⟨∑ i, s i (Z i), funext fun j ↦ ?_⟩
  change p j (∑ i, s i (Z i)) = Z j
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact hpp j (Z j)
  · intro i _ hij
    exact hpq i j (Ne.symm hij) (Z i)

end Langlands.RealCoveringGroups
