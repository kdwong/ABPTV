import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductDifferential

/-! # Complexified right differentiation on a finite tensor of principal series -/

noncomputable section

open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

section TensorDifferential

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid L] [Module ℂ L]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)]

/-- The sum of the infinitesimal operators acting separately on the tensor factors.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
def piTensorProductDifferential (d : ∀ i, L →ₗ[ℂ] Module.End ℂ (M i)) :
    L →ₗ[ℂ] Module.End ℂ (⨂[ℂ] i, M i) :=
  ∑ i, ((PiTensorProduct.mapMultilinear ℂ M M).toLinearMap (fun _ ↦ LinearMap.id) i).comp
    (d i)

/-- Each summand of the differential changes one argument of a pure tensor.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem piTensorProductDifferential_tprod (d : ∀ i, L →ₗ[ℂ] Module.End ℂ (M i))
    (Z : L) (m : ∀ i, M i) :
    piTensorProductDifferential d Z (PiTensorProduct.tprod ℂ m) =
      ∑ i, PiTensorProduct.tprod ℂ (Function.update m i (d i Z (m i))) := by
  unfold piTensorProductDifferential
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  change PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i (d i Z))
      (PiTensorProduct.tprod ℂ m) = _
  rw [PiTensorProduct.map_tprod]
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext j
  exact Function.apply_update (fun j A ↦ A (m j)) (fun _ ↦ LinearMap.id) i (d i Z) j

end TensorDifferential

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance inducedAddCommGroup
    {E H G K B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [Monoid K] [Monoid B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (k : K →* G) (φ : B →* G) (σ : Representation ℂ B V) :
    AddCommGroup (smoothFiniteCoinducedSubrepresentation I k φ σ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) _

open Representation in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The injective pointwise tensor map for the finite product intertwines both
compact translation and the complexified infinitesimal action.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_differentiatedCoinduced_piProduct_intertwiner
    {ι E H W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {E' H' G K B V : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    [∀ i, Group (B i)] [∀ i, Group (K i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, IsScalarTower ℝ ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (hproj : ∀ i, ContMDiff I (I' i) ∞ (fun g : (∀ j, G j) ↦ g i))
    (hinc : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (φ : ∀ i, B i →* G i) (k : ∀ i, K i →* G i) (σ : ∀ i, Representation ℂ (B i) (V i))
    (τ : Representation ℂ (∀ i, B i) W) (a : Representation.Equiv (externalPiTensorProduct σ) τ) :
    let P (i : ι) := smoothFiniteCoinducedSubrepresentation (I' i) (k i) (φ i) (σ i)
    let Q := smoothFiniteCoinducedSubrepresentation I (MonoidHom.piMap k) (MonoidHom.piMap φ) τ
    let ρ := externalPiTensorProduct (fun i ↦ (P i).toRepresentation)
    let p (i : ι) : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ[ℂ]
        (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i))
    let d (i : ι) := (differentiatedInducedAction (I := I' i) (k i) (φ i) (σ i)).toLinearMap
    let D := (differentiatedInducedAction (I := I)
      (MonoidHom.piMap k) (MonoidHom.piMap φ) τ).toLinearMap
    ∃ T : ρ.IntertwiningMap Q.toRepresentation, Function.Injective T ∧
      (∀ (f : ∀ i, (P i).toSubmodule) (g : ∀ i, G i),
        (T (PiTensorProduct.tprod ℂ f)).val.val g =
          a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val.val (g i)))) ∧
      ∀ Z u, T (piTensorProductDifferential (fun i ↦ (d i).comp (p i)) Z u) = D Z (T u) := by
  intro P Q ρ p d D
  obtain ⟨T, hT, hval⟩ :=
    exists_smoothFiniteCoinduced_piProduct_intertwiner I I' hproj φ k σ τ a
  refine ⟨T, hT, hval, ?_⟩
  let S := piTensorProductDifferential (fun i ↦ (d i).comp (p i))
  change ∀ Z u, T (S Z u) = D Z (T u)
  intro Z
  induction Z using TensorProduct.induction_on with
  | zero =>
    intro u
    simp only [map_zero, LinearMap.zero_apply]
  | add Z Z' hZ hZ' =>
    intro u
    simp only [map_add, LinearMap.add_apply, hZ, hZ']
  | tmul z X =>
    let Z := z ⊗ₜ[ℝ] X
    have hLinear : T.toLinearMap.comp (S Z) = (D Z).comp T.toLinearMap := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      change T (S Z (PiTensorProduct.tprod ℂ f)) = D Z (T (PiTensorProduct.tprod ℂ f))
      apply Subtype.ext
      apply Subtype.ext
      funext x
      let ev : Q.toSubmodule →ₗ[ℂ] W := ⟨⟨fun g ↦ g.val.val x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      let A (i : ι) := LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X
      let v (j : ι) := (f j).val.val (x j)
      let w (i : ι) := rightTranslationDerivative (I' i) (A i) (f i).val.val (x i)
      have hpi (i : ι) : p i Z = z ⊗ₜ[ℝ] A i :=
        TensorProduct.AlgebraTensorModule.map_tmul _ _ _ _
      have hdi (i : ι) : ((d i (p i Z) (f i)).val.val) (x i) = z • w i := by
        rw [hpi]
        exact differentiatedInducedAction_tmul_apply (I := I' i) (k i) (φ i) (σ i)
          z (A i) (f i) (x i)
      have hv (i : ι) :
          (fun j ↦ (Function.update f i (d i (p i Z) (f i)) j).val.val (x j)) =
            Function.update v i (z • w i) := by
        funext j
        exact (Function.apply_update (fun j (g : (P j).toSubmodule) ↦ g.val.val (x j))
          f i (d i (p i Z) (f i)) j).trans
          (congrArg (fun b ↦ Function.update v i b j) (hdi i))
      have heval : (T (PiTensorProduct.tprod ℂ f)).val.val =
          fun y ↦ a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val.val (y i))) :=
        funext (hval f)
      change ev (T (S Z (PiTensorProduct.tprod ℂ f))) = _
      simp only [S, piTensorProductDifferential_tprod, LinearMap.comp_apply, map_sum]
      calc
        _ = ∑ i, a (PiTensorProduct.tprod ℂ (Function.update v i (z • w i))) := by
          apply Finset.sum_congr rfl
          intro i _
          change (T (PiTensorProduct.tprod ℂ (Function.update f i (d i (p i Z) (f i))))).val.val x = _
          rw [hval, hv]
        _ = z • ∑ i, a (PiTensorProduct.tprod ℂ (Function.update v i (w i))) := by
          simp only [(PiTensorProduct.tprod ℂ).map_update_smul, map_smul, Finset.smul_sum]
        _ = _ := by
          change _ = (D (z ⊗ₜ[ℝ] X) (T (PiTensorProduct.tprod ℂ f))).val.val x
          rw [show (D (z ⊗ₜ[ℝ] X) (T (PiTensorProduct.tprod ℂ f))).val.val x =
            z • rightTranslationDerivative I X (T (PiTensorProduct.tprod ℂ f)).val.val x from
              differentiatedInducedAction_tmul_apply (I := I) (MonoidHom.piMap k)
                (MonoidHom.piMap φ) τ z X (T (PiTensorProduct.tprod ℂ f)) x, heval]
          exact congrArg (fun y : W ↦ z • y)
            (rightTranslationDerivative_pointwisePiTensor I I' a.toLinearEquiv.toLinearMap
              hproj (fun i ↦ (f i).val.val) (fun i ↦ (f i).property.1) hinc X x).symm
    exact fun u ↦ DFunLike.congr_fun hLinear u

end Langlands.RealCoveringGroups
