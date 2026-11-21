import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductTangent

/-! # Right differentiation of tensors on the finite covering product -/

noncomputable section

open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

section Differential

variable {ι E H W : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  {E' H' G V : ι → Type*}
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
  (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
  [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] [∀ i, NormedSpace ℝ (V i)]
  [∀ i, IsScalarTower ℝ ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  (a₀ : (⨂[ℂ] i, V i) →ₗ[ℂ] W)
  (hproj : ∀ i, ContMDiff I (I' i) ∞ (fun g : (∀ j, G j) ↦ g i))
  (f : ∀ i, G i → V i) (hf : ∀ i, ContMDiff (I' i) 𝓘(ℝ, V i) ∞ (f i))

include hproj hf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Along a single factor, right differentiation of a tensor of
functions differentiates the corresponding argument of the tensor.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem rightTranslationDerivative_pointwisePiTensor_singleFactor (i : ι)
    (hi : ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (Y : GroupLieAlgebra (I' i) (G i)) (x : ∀ j, G j) :
    rightTranslationDerivative I
        (LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i) Y)
        (fun y ↦ a₀ (PiTensorProduct.tprod ℂ (fun j ↦ f j (y j)))) x =
      a₀ (PiTensorProduct.tprod ℂ
        (Function.update (fun j ↦ f j (x j)) i (rightTranslationDerivative (I' i) Y (f i) (x i)))) := by
  obtain ⟨t₀, ht₀⟩ := exists_continuousPiTensorProduct_tprod a₀
  let t := t₀.restrictScalars ℝ
  have ht (a : ∀ j, V j) : t a = a₀ (PiTensorProduct.tprod ℂ a) := ht₀ a
  let F : (∀ j, G j) → W := fun y ↦ a₀ (PiTensorProduct.tprod ℂ (fun j ↦ f j (y j)))
  have hF : ContMDiff I 𝓘(ℝ, W) ∞ F := by
    have h := t.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr (fun j ↦ (hf j).comp (hproj j)))
    convert h using 1
    funext y
    exact (ht _).symm
  let a : ∀ j, V j := fun j ↦ f j (x j)
  let L : V i →L[ℝ] W := t.toContinuousLinearMap a i
  let R : G i → V i := fun y ↦ f i (x i * y)
  let P : (∀ j, G j) → W := fun y ↦ F (x * y)
  let s := MonoidHom.mulSingle G i
  have hR : ContMDiff (I' i) 𝓘(ℝ, V i) ∞ R := (hf i).comp contMDiff_mul_left
  have hP : ContMDiff I 𝓘(ℝ, W) ∞ P := hF.comp contMDiff_mul_left
  have hfun : P ∘ s = (L : V i → W) ∘ R := by
    funext y
    change F (x * s y) = t (Function.update a i (R y))
    rw [ht]
    apply congrArg (fun z ↦ a₀ (PiTensorProduct.tprod ℂ z))
    funext j
    change f j (x j * Pi.mulSingle i y j) = Function.update a i (R y) j
    by_cases hji : j = i
    · subst j
      rw [Pi.mulSingle_eq_same, Function.update_self]
    · rw [Pi.mulSingle_eq_of_ne hji, mul_one, Function.update_of_ne hji]
  have hleft := mfderiv_comp_apply_of_eq
    (I := I' i) (I' := I) (I'' := 𝓘(ℝ, W))
    (x := (1 : G i)) (f := fun y ↦ s y) (g := P) (hP.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp)) s.map_one Y
  have hright := mfderiv_comp_apply_of_eq
    (I := I' i) (I' := 𝓘(ℝ, V i)) (I'' := 𝓘(ℝ, W))
    (x := (1 : G i)) (f := R) (g := fun y ↦ L y) L.mdifferentiableAt
    (hR.mdifferentiableAt (by simp)) (rfl : R 1 = R 1) Y
  let v : V i := mfderiv (I' i) 𝓘(ℝ, V i) R 1 Y
  have hL : (mfderiv 𝓘(ℝ, V i) 𝓘(ℝ, W) (fun y ↦ L y) (R 1) : V i →L[ℝ] W) = L :=
    L.hasFDerivAt.hasMFDerivAt.mfderiv
  change mfderiv I 𝓘(ℝ, W) P 1 (LieGroups.homLieDifferential (I := I' i) (J := I) s Y) =
    a₀ (PiTensorProduct.tprod ℂ (Function.update a i v))
  calc
    _ = mfderiv (I' i) 𝓘(ℝ, W) (P ∘ s) 1 Y := hleft.symm
    _ = mfderiv (I' i) 𝓘(ℝ, W) ((L : V i → W) ∘ R) 1 Y :=
      congrArg (fun e : G i → W ↦ mfderiv (I' i) 𝓘(ℝ, W) e 1 Y) hfun
    _ = L v := hright.trans (congrArg (fun D : V i →L[ℝ] W ↦ D v) hL)
    _ = _ := ht _

/-- The right derivative in the sum of the separate infinitesimal
directions is the sum obtained by differentiating each factor.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem rightTranslationDerivative_pointwisePiTensor_sum
    (hi : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (Y : ∀ i, GroupLieAlgebra (I' i) (G i)) (x : ∀ j, G j) :
    rightTranslationDerivative I
        (∑ i, LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i) (Y i))
        (fun y ↦ a₀ (PiTensorProduct.tprod ℂ (fun j ↦ f j (y j)))) x =
      ∑ i, a₀ (PiTensorProduct.tprod ℂ
        (Function.update (fun j ↦ f j (x j)) i
          (rightTranslationDerivative (I' i) (Y i) (f i) (x i)))) := by
  unfold rightTranslationDerivative at *
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact rightTranslationDerivative_pointwisePiTensor_singleFactor I I' a₀ hproj f hf i (hi i) (Y i) x

set_option maxHeartbeats 600000 in
/-- Right differentiation on the entire product is the sum of the
factor differentials evaluated on the actual tangent projections.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem rightTranslationDerivative_pointwisePiTensor
    (hi : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (X : GroupLieAlgebra I (∀ j, G j)) (x : ∀ j, G j) :
    rightTranslationDerivative I X (fun y ↦ a₀ (PiTensorProduct.tprod ℂ (fun j ↦ f j (y j)))) x =
      ∑ i, a₀ (PiTensorProduct.tprod ℂ
        (Function.update (fun j ↦ f j (x j)) i
          (rightTranslationDerivative (I' i)
            (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X)
            (f i) (x i)))) := by
  let Y (i : ι) : GroupLieAlgebra (I' i) (G i) :=
    LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X
  let T : GroupLieAlgebra I (∀ j, G j) → W := fun Z ↦
    rightTranslationDerivative I Z
      (fun y ↦ a₀ (PiTensorProduct.tprod ℂ (fun j ↦ f j (y j)))) x
  have hX : (∑ i, LieGroups.homLieDifferential (I := I' i) (J := I)
      (MonoidHom.mulSingle G i) (Y i)) = X :=
    sum_factorLieDifferential_eq_self (G := G) I I' hproj hi X
  have hsum := rightTranslationDerivative_pointwisePiTensor_sum
    (G := G) (V := V) I I' a₀ hproj f hf hi Y x
  exact (congrArg T hX.symm).trans hsum

end Differential

end Langlands.RealCoveringGroups
