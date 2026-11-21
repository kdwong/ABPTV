import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieProjections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules

/-! # Unitarizability for finite tensors with the actual Levi product directions -/

noncomputable section

open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option maxHeartbeats 1200000 in
/-- The finite tensor constituent, with the sum of the projected
complexified factor actions, is unitarizable on the real product
exactly when the real actions of all factors are unitarizable.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizable_realAction_externalPiTensorProduct_iff
    {ι E H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G K V : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    [∀ i, Group (K i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module ℝ (V i)] [∀ i, IsScalarTower ℝ ℂ (V i)] [∀ i, Nontrivial (V i)]
    (hproj : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hinc : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (ρ : ∀ i, Representation ℂ (K i) (V i))
    (d : ∀ i, (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) →ₗ⁅ℂ⁆ Module.End ℂ (V i))
    (D : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ i, G i)) →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] i, V i)) :
    let P (i : ι) : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ[ℂ]
        (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i))
    D.toLinearMap = piTensorProductDifferential (fun i ↦ (d i).toLinearMap.comp (P i)) →
    (IsUnitarizable (externalPiTensorProduct ρ) (realLieAction D) ↔
      ∀ i, IsUnitarizable (ρ i) (realLieAction (d i))) := by
  intro P hD
  let p (i : ι) : GroupLieAlgebra I (∀ j, G j) →ₗ[ℝ] GroupLieAlgebra (I' i) (G i) :=
    (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)).toLinearMap
  have hp : Function.Surjective (fun X i ↦ p i X) :=
    surjective_realPiFactorProjections I I' hproj hinc
  refine isUnitarizable_externalPiTensorProduct_iff ρ (fun i ↦ realLieAction (d i))
    p hp (realLieAction D) ?_
  intro X
  change D.toLinearMap (1 ⊗ₜ[ℝ] X) = _
  rw [hD]
  simp only [piTensorProductDifferential, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hP : P i (1 ⊗ₜ[ℝ] X) = 1 ⊗ₜ[ℝ] (p i X) :=
    TensorProduct.AlgebraTensorModule.map_tmul _ _ _ _
  exact congrArg (fun Y ↦ piTensorFactorAlgHom i (d i Y)) hP

end Langlands.RealCoveringGroups
