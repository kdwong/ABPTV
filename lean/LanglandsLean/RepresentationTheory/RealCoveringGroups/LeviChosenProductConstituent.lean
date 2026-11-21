import LanglandsLean.RepresentationTheory.RealCoveringGroups.ChosenDistinguishedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductDistinguished
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedFiniteIndexEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiTensorProductUnitarity

/-! # The tensor of the distinguished constituents of the Levi factors -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance chosenProductInducedAddCommGroup
    {E H G K B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [Monoid K] [Monoid B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (k : K →* G) (φ : B →* G) (σ : Representation ℂ B V) :
    AddCommGroup (smoothFiniteCoinducedSubrepresentation I k φ σ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) _

section FactorPresentation

local instance chosenProductModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance chosenProductModuleScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private structure FactorQuotientPresentation.{uV} {K L U : Type*} {V : Type uV}
    [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K U) where
  numerator : Type uV
  quotient : Type uV
  [numeratorAdd : AddCommGroup numerator]
  [numeratorModule : Module ℂ numerator]
  [quotientAdd : AddCommGroup quotient]
  [quotientModule : Module ℂ quotient]
  compactNumerator : Representation ℂ K numerator
  compactQuotient : Representation ℂ K quotient
  lieNumerator : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ numerator
  lieQuotient : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ quotient
  inclusion : compactNumerator.IntertwiningMap ρ
  projection : compactNumerator.IntertwiningMap compactQuotient
  inclusion_injective : Function.Injective inclusion
  projection_surjective : Function.Surjective projection
  inclusion_lie : ∀ X v, inclusion (lieNumerator X v) = d X (inclusion v)
  projection_lie : ∀ X v, projection (lieNumerator X v) = lieQuotient X (projection v)
  occurrence : μ.IntertwiningMap compactQuotient
  occurrence_ne_zero : occurrence ≠ 0
  multiplicity : Module.finrank ℂ (μ.IntertwiningMap compactQuotient) = 1
  simple : IsSimpleModule (jointActionAlgebra compactQuotient lieQuotient) quotient
  subquotient : IsSimpleJointTypeSubquotient ρ d μ compactQuotient lieQuotient
  unitary_iff : IsUnitarizable compactQuotient (realLieAction lieQuotient) ↔
    IsUnitarizableDistinguishedConstituent ρ d μ

private theorem nonempty_factorQuotientPresentation.{uV}
    {K L U : Type*} {V : Type uV}
    [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K U) (hD : HasDistinguishedJointTypeSubquotient μ ρ d) :
    Nonempty (FactorQuotientPresentation ρ d μ) := by
  let R := jointActionAlgebra ρ d
  let κ := jointActionCompactHom ρ d
  let h : HasDistinguishedTypeSubquotient (V := V) κ μ := hD
  let S := h.numerator
  let : AddCommGroup S := Submodule.addCommGroup (R := R) S
  let N := h.denominator
  let Q := S ⧸ N
  let η := algebraActionRepresentation κ S
  let π := algebraActionRepresentation κ Q
  let c := jointActionModuleLieHom ρ d S
  let s := jointActionModuleLieHom ρ d Q
  let j : η.IntertwiningMap ρ := ⟨S.subtype.restrictScalars ℂ, fun _ ↦ rfl⟩
  let q : η.IntertwiningMap π := algebraActionIntertwiner κ N.mkQ
  have hs : IsSimpleModule R Q := h.constituent_isSimple
  have hm : Module.finrank ℂ (μ.IntertwiningMap π) = 1 := h.constituent_multiplicity
  have hpos : 0 < Module.finrank ℂ (μ.IntertwiningMap π) := hm.symm ▸ Nat.zero_lt_one
  let : Module.Finite ℂ (μ.IntertwiningMap π) := Module.finite_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact ⟨{
    numerator := S
    quotient := Q
    compactNumerator := η
    compactQuotient := π
    lieNumerator := c
    lieQuotient := s
    inclusion := j
    projection := q
    inclusion_injective := Subtype.val_injective
    projection_surjective := N.mkQ_surjective
    inclusion_lie := fun _ _ ↦ rfl
    projection_lie := fun _ v ↦ N.mkQ.map_smul _ v
    occurrence := f
    occurrence_ne_zero := hf
    multiplicity := hm
    simple := isSimpleModule_of_simple_action_module ρ d hs
    subquotient := ⟨S, N, Representation.Equiv.refl _, hs, fun _ _ ↦ rfl, f, hf⟩
    unitary_iff := (isUnitarizableDistinguishedConstituent_iff ρ d μ hD S N hs f hf).symm
  }⟩

end FactorPresentation

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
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
  let Q (i : ι) := Classical.choice (nonempty_factorQuotientPresentation (ρ i) (b i) (μ i) (hD i))
  let S (i : ι) := (Q i).numerator
  let J (i : ι) := (Q i).quotient
  let (i : ι) : AddCommGroup (S i) := (Q i).numeratorAdd
  let (i : ι) : Module ℂ (S i) := (Q i).numeratorModule
  let (i : ι) : AddCommGroup (J i) := (Q i).quotientAdd
  let (i : ι) : Module ℂ (J i) := (Q i).quotientModule
  let (i : ι) : Module ℝ (J i) := Module.restrictScalars ℝ ℂ _
  let (i : ι) : IsScalarTower ℝ ℂ (J i) := IsScalarTower.restrictScalars ℝ ℂ _
  let : Module ℝ (⨂[ℂ] i, J i) := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (⨂[ℂ] i, J i) := IsScalarTower.restrictScalars ℝ ℂ _
  let π (i : ι) := (Q i).compactQuotient
  let d (i : ι) := (Q i).lieQuotient
  let (i : ι) : IsSimpleModule (jointActionAlgebra (π i) (d i)) (J i) := (Q i).simple
  let (i : ι) : Nontrivial (J i) := IsSimpleModule.nontrivial (jointActionAlgebra (π i) (d i)) (J i)
  obtain ⟨D, hDlin, hsub⟩ := isSimpleJointTypeSubquotient_coinducedPiProduct
    I I' hproj hinc φ k σ τ a (fun i ↦ (Q i).compactNumerator) π
    (fun i ↦ (Q i).lieNumerator) d μ (fun i ↦ (Q i).occurrence)
    (fun i ↦ (Q i).occurrence_ne_zero) (fun i ↦ (Q i).multiplicity)
    (fun i ↦ (Q i).inclusion) (fun i ↦ (Q i).projection)
    (fun i ↦ (Q i).inclusion_injective) (fun i ↦ (Q i).projection_surjective)
    (fun i ↦ (Q i).inclusion_lie) (fun i ↦ (Q i).projection_lie)
  refine ⟨J, inferInstance, inferInstance, π, d, D, (fun i ↦ (Q i).subquotient), ?_,
    (isUnitarizable_realAction_externalPiTensorProduct_iff
      I I' hproj hinc π d D hDlin).trans (forall_congr' fun i ↦ (Q i).unitary_iff)⟩
  obtain ⟨S₀, N₀, e, hs₀, he, f₀, hf₀⟩ := hsub
  refine ⟨S₀, N₀, e, hs₀, he, f₀.comp eμ.symm.toIntertwiningMap, ?_⟩
  intro hz
  apply hf₀
  apply DFunLike.ext
  intro v
  change f₀ v = 0
  have hezero := DFunLike.congr_fun hz (eμ v)
  change f₀ (eμ.symm (eμ v)) = 0 at hezero
  rwa [eμ.symm_apply_apply] at hezero

end Langlands.RealCoveringGroups
