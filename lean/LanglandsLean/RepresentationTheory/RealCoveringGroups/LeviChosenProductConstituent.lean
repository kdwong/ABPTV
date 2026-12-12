import LanglandsLean.RepresentationTheory.RealCoveringGroups.ChosenDistinguishedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductLieAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieProjections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedFiniteIndexEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductUnitarity

/-! # The tensor of the distinguished constituents of the Levi factors -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing


local instance chosenProductInducedAddCommGroup
    {E H G K B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [Monoid K] [Monoid B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (k : K →* G) (φ : B →* G) (σ : Representation ℂ B V) :
    AddCommGroup (smoothFiniteCoinducedSubrepresentation I k φ σ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) _

private theorem transport_chosenCompactOccurrence
    {C g E F U U' : Type*} [Group C] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    {ρ : Representation ℂ C E} {d : g →ₗ⁅ℂ⁆ Module.End ℂ E}
    {π : Representation ℂ C F} {s : g →ₗ⁅ℂ⁆ Module.End ℂ F}
    {μ : Representation ℂ C U} {μ' : Representation ℂ C U'}
    (eμ : Representation.Equiv μ μ') (h : IsSimpleJointTypeSubquotient ρ d μ π s) :
    IsSimpleJointTypeSubquotient ρ d μ' π s := by
  obtain ⟨S, N, e, hs, he, f, hf⟩ := h
  refine ⟨S, N, e, hs, he, f.comp eμ.symm.toIntertwiningMap, fun h₀ ↦ hf ?_⟩
  apply DFunLike.ext
  intro v
  obtain ⟨w, rfl⟩ := eμ.symm.surjective v
  exact DFunLike.congr_fun h₀ w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 65000 in
/-- The distinguished simple constituents of the factors give a simple
subquotient of the smooth product induction. Its unitarizability is
equivalent to the unitarizability of all the factor constituents.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_distinguishedPiProduct_constituent_with_unitarity_iff.{uG, uV}
    {ι E H W U₀ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {E' H' K B U : ι → Type*} {G : ι → Type uG} {V : ι → Type uV}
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
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [AddCommGroup U₀] [Module ℂ U₀]
    (hproj : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hinc : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (φ : ∀ i, B i →* G i) (k : ∀ i, K i →* G i)
    (σ : ∀ i, Representation ℂ (B i) (V i))
    (τ : Representation ℂ (∀ i, B i) W) (a : Representation.Equiv (externalPiTensorProduct σ) τ)
    (μ : ∀ i, Representation ℂ (K i) (U i))
    (μ₀ : Representation ℂ (∀ i, K i) U₀)
    (eμ : Representation.Equiv (externalPiTensorProduct μ) μ₀) :
    let P i := smoothFiniteCoinducedSubrepresentation (I' i) (k i) (φ i) (σ i)
    let ρ i := (P i).toRepresentation
    let b i := differentiatedInducedAction (I := I' i) (k i) (φ i) (σ i)
    let F := smoothFiniteCoinducedSubrepresentation I (MonoidHom.piMap k) (MonoidHom.piMap φ) τ
    let B₀ := differentiatedInducedAction (I := I) (MonoidHom.piMap k) (MonoidHom.piMap φ) τ
    (∀ i, HasDistinguishedJointTypeSubquotient (μ i) (ρ i) (b i)) →
    ∃ (J : ι → Type (max uG uV)) (add : ∀ i, AddCommGroup (J i)),
      letI := add
      ∃ scalar : ∀ i, Module ℂ (J i),
      letI := scalar
      letI : Module ℝ (⨂[ℂ] i, J i) := Module.restrictScalars ℝ ℂ _
      letI : IsScalarTower ℝ ℂ (⨂[ℂ] i, J i) := IsScalarTower.restrictScalars ℝ ℂ _
      ∃ (π : ∀ i, Representation ℂ (K i) (J i))
        (d : ∀ i, (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) →ₗ⁅ℂ⁆ Module.End ℂ (J i))
        (D : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] i, J i)),
        (∀ i, IsSimpleJointTypeSubquotient (ρ i) (b i) (μ i) (π i) (d i)) ∧
        IsSimpleJointTypeSubquotient F.toRepresentation B₀ μ₀ (externalPiTensorProduct π) D ∧
        (IsUnitarizable (externalPiTensorProduct π) (realLieAction D) ↔
          ∀ i, IsUnitarizableDistinguishedConstituent (ρ i) (b i) (μ i)) := by
  intro P ρ b F B₀ hD
  let R (i : ι) := jointActionAlgebra (ρ i) (b i)
  let (i : ι) : SMul (R i) (P i).toSubmodule := ⟨fun a x ↦ a.1 x⟩
  let (i : ι) : Module (R i) (P i).toSubmodule := (R i).moduleLeft
  let (i : ι) : IsScalarTower ℂ (R i) (P i).toSubmodule := Subalgebra.isScalarTower_mid (R i)
  let κ (i : ι) := jointActionCompactHom (ρ i) (b i)
  have Q := hD
  simp only [HasDistinguishedJointTypeSubquotient, HasDistinguishedTypeSubquotient] at Q
  choose S N hs hm _huniq using Q
  let (i : ι) : AddCommGroup (S i) := Submodule.addCommGroup (R := R i) (S i)
  let (i : ι) : SMul (R i) (S i) := ⟨fun a x ↦ ⟨a • x.1, (S i).smul_mem a x.2⟩⟩
  let (i : ι) : Module (R i) (S i) := (S i).module
  let (i : ι) : Module ℂ (S i) := Submodule.module' (S i)
  let (i : ι) : IsScalarTower ℂ (R i) (S i) := Submodule.isScalarTower (S i)
  let J (i : ι) := S i ⧸ N i
  let (i : ι) : AddCommGroup (J i) := Submodule.Quotient.addCommGroup (N i)
  let (i : ι) : SMul (R i) (J i) := Submodule.Quotient.instSMul (N i)
  let (i : ι) : SMul ℂ (J i) := Submodule.Quotient.instSMul' (S := ℂ) (N i)
  let (i : ι) : Module ℂ (J i) := Submodule.Quotient.module' (N i)
  let (i : ι) : IsScalarTower ℂ (R i) (J i) := Submodule.Quotient.isScalarTower (S := ℂ) (T := R i) (P := N i)
  let η (i : ι) := algebraActionRepresentation (κ i) (S i)
  let π (i : ι) := algebraActionRepresentation (κ i) (J i)
  let c (i : ι) := jointActionModuleLieHom (ρ i) (b i) (S i)
  let d (i : ι) := jointActionModuleLieHom (ρ i) (b i) (J i)
  let j (i : ι) : (η i).IntertwiningMap (ρ i) :=
    ⟨(S i).subtype.restrictScalars ℂ, fun _ ↦ rfl⟩
  let q (i : ι) : (η i).IntertwiningMap (π i) :=
    algebraActionIntertwiner (κ i) (N i).mkQ
  have hocc (i : ι) : ∃ f : (μ i).IntertwiningMap (π i), f ≠ 0 := by
    have hp : 0 < Module.finrank ℂ ((μ i).IntertwiningMap (π i)) := (hm i).symm ▸ Nat.zero_lt_one
    let : Module.Finite ℂ ((μ i).IntertwiningMap (π i)) := Module.finite_of_finrank_pos hp
    exact Module.finrank_pos_iff_exists_ne_zero.mp hp
  choose f hf using hocc
  let (i : ι) : IsSimpleModule (jointActionAlgebra (π i) (d i)) (J i) :=
    isSimpleModule_of_simple_action_module (ρ i) (b i) (hs i)
  let (i : ι) : Nontrivial (J i) :=
    IsSimpleModule.nontrivial (jointActionAlgebra (π i) (d i)) (J i)
  obtain ⟨T, hT, hTL⟩ :=
    exists_differentiatedCoinduced_piProduct_embedding I I' hproj φ k σ τ a
  let 𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)
  let ℓ (i : ι) := ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)
  let p (i : ι) : 𝔤 →ₗ[ℂ] ℓ i :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i))
  obtain ⟨D, hDlin, hsub⟩ := @exists_jointAction_simpleSubquotient_of_externalPiTensorProduct_embedding
    ι 𝔤 F.toSubmodule inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    K ℓ (fun i ↦ (P i).toSubmodule) (fun i ↦ S i) J U inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    ρ η π b c d inferInstance j q (fun _ ↦ Subtype.val_injective) (fun i ↦ (N i).mkQ_surjective)
    (fun _ _ _ ↦ rfl) (fun i _ v ↦ (N i).mkQ.map_smul _ v) μ f hf hm p
    (surjective_complexifiedPiFactorProjections I I' hproj hinc) F.toRepresentation B₀ T hT hTL
  let (i : ι) : SMul ℝ (J i) := ⟨fun r v ↦ (r : ℂ) • v⟩
  let (i : ι) : Module ℝ (J i) := Module.restrictScalars ℝ ℂ (J i)
  let (i : ι) : IsScalarTower ℝ ℂ (J i) := IsScalarTower.restrictScalars ℝ ℂ (J i)
  let : Module ℝ (⨂[ℂ] i, J i) := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (⨂[ℂ] i, J i) := IsScalarTower.restrictScalars ℝ ℂ _
  let pR i := (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)).toLinearMap
  have htensor := isUnitarizable_externalPiTensorProduct_iff π (fun i ↦ realLieAction (d i))
    pR (surjective_realPiFactorProjections I I' hproj hinc) (realLieAction D) (by
      intro X
      change D.toLinearMap (1 ⊗ₜ[ℝ] X) = _
      rw [hDlin]
      simp only [piTensorProductDifferential, LinearMap.sum_apply, LinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun Y ↦ piTensorFactorAlgHom i (d i Y))
        (TensorProduct.AlgebraTensorModule.map_tmul _ _ _ _))
  refine ⟨J, inferInstance, inferInstance, π, d, D,
    (fun i ↦ ⟨S i, N i, Representation.Equiv.refl _, hs i, fun _ _ ↦ rfl, f i, hf i⟩), ?_,
    htensor.trans (forall_congr' fun i ↦
        (isUnitarizableDistinguishedConstituent_iff (ρ i) (b i) (μ i) (hD i)
          (S i) (N i) (hs i) (f i) (hf i)).symm)⟩
  exact transport_chosenCompactOccurrence
    (ρ := F.toRepresentation) (d := B₀) (π := externalPiTensorProduct π) (s := D) eμ hsub

end Langlands.RealCoveringGroups
