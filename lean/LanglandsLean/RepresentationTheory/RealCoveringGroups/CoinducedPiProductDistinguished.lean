import LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductJointSubquotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieProjections

/-! # Distinguished constituents in coinduction on a finite product -/

noncomputable section

open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance coinducedPiProductDistinguishedAddCommGroup
    {E H G K B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [Monoid K] [Monoid B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (k : K →* G) (φ : B →* G) (σ : Representation ℂ B V) :
    AddCommGroup (smoothFiniteCoinducedSubrepresentation I k φ σ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The tensor of the specified simple factor constituents occurs in the
smooth compact-finite principal series of the finite product, with the
product compact type and the actual differential of right translation.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem isSimpleJointTypeSubquotient_coinducedPiProduct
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
    (τ : Representation ℂ (∀ i, B i) W) (a : Representation.Equiv (externalPiTensorProduct σ) τ)
    {S Q U : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Module ℂ (Q i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (η : ∀ i, Representation ℂ (K i) (S i)) (π : ∀ i, Representation ℂ (K i) (Q i))
    (c : ∀ i, (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) →ₗ⁅ℂ⁆ Module.End ℂ (S i))
    (d : ∀ i, (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) →ₗ⁅ℂ⁆ Module.End ℂ (Q i))
    [∀ i, IsSimpleModule (jointActionAlgebra (π i) (d i)) (Q i)]
    (μ : ∀ i, Representation ℂ (K i) (U i)) (f : ∀ i, (μ i).IntertwiningMap (π i))
    (hf : ∀ i, f i ≠ 0) (hm : ∀ i, Module.finrank ℂ ((μ i).IntertwiningMap (π i)) = 1) :
    let P (i : ι) := smoothFiniteCoinducedSubrepresentation (I' i) (k i) (φ i) (σ i)
    let F := smoothFiniteCoinducedSubrepresentation I (MonoidHom.piMap k) (MonoidHom.piMap φ) τ
    let b (i : ι) := differentiatedInducedAction (I := I' i) (k i) (φ i) (σ i)
    let B₀ := differentiatedInducedAction (I := I) (MonoidHom.piMap k) (MonoidHom.piMap φ) τ
    let p (i : ι) : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ[ℂ]
        (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i))
    ∀ (j : ∀ i, (η i).IntertwiningMap (P i).toRepresentation)
      (q : ∀ i, (η i).IntertwiningMap (π i)),
      (∀ i, Function.Injective (j i)) → (∀ i, Function.Surjective (q i)) →
      (∀ i X v, j i (c i X v) = b i X (j i v)) →
      (∀ i X v, q i (c i X v) = d i X (q i v)) →
      ∃ D : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] i, Q i),
        D.toLinearMap = piTensorProductDifferential (fun i ↦ (d i).toLinearMap.comp (p i)) ∧
        IsSimpleJointTypeSubquotient F.toRepresentation B₀
          (externalPiTensorProduct μ) (externalPiTensorProduct π) D := by
  intro P F b B₀ p j q hj hq hjL hqL
  obtain ⟨T, hT, _, hTL⟩ :=
    exists_differentiatedCoinduced_piProduct_intertwiner I I' hproj hinc φ k σ τ a
  have hp : Function.Surjective (fun X i ↦ p i X) :=
    surjective_complexifiedPiFactorProjections I I' hproj hinc
  exact exists_jointAction_simpleSubquotient_of_externalPiTensorProduct_embedding
    (fun i ↦ (P i).toRepresentation) η π b c d j q hj hq hjL hqL μ f hf hm p hp
    F.toRepresentation B₀ T hT hTL

end Langlands.RealCoveringGroups
