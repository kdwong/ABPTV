import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedInducingUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviChosenProductConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPrincipalSeriesPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothInducedCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRestrictionAlong
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAction

/-! # The distinguished Levi constituent compared with all of its selected factors -/

noncomputable section

open Representation
open scoped ContDiff Manifold LieGroup TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance selectedProductCoindModuleReal
    {C K V : Type*} [Group C] [Group K] [AddCommGroup V] [Module ℂ V]
    (i : C →* K) (σ : Representation ℂ C V) : Module ℝ (coindV i σ) :=
  Module.restrictScalars ℝ ℂ _

local instance selectedProductCoindModuleScalarTower
    {C K V : Type*} [Group C] [Group K] [AddCommGroup V] [Module ℂ V]
    (i : C →* K) (σ : Representation ℂ C V) : IsScalarTower ℝ ℂ (coindV i σ) :=
  IsScalarTower.restrictScalars ℝ ℂ _

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance selectedProductInducedAddCommGroup
    {E H G K B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [Monoid K] [Monoid B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (k : K →* G) (φ : B →* G) (σ : Representation ℂ B V) :
    AddCommGroup (smoothFiniteCoinducedSubrepresentation I k φ σ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) _

set_option backward.isDefEq.respectTransparency false in
private theorem nontrivial_of_product_simple_subquotient
    {K g V U W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K V} {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    {μ : Representation ℂ K U} {π : Representation ℂ K W} {s : g →ₗ⁅ℂ⁆ Module.End ℂ W}
    (h : IsSimpleJointTypeSubquotient ρ d μ π s) : Nontrivial W := by
  obtain ⟨S, N, q, hs, _⟩ := h
  let : AddCommGroup S := Submodule.addCommGroup (R := jointActionAlgebra ρ d) S
  let : IsSimpleModule (jointActionAlgebra ρ d) (S ⧸ N) := hs
  let : Nontrivial (S ⧸ N) := IsSimpleModule.nontrivial (jointActionAlgebra ρ d) (S ⧸ N)
  exact q.injective.nontrivial

private theorem smoothFiniteRepresentation_restrict_real_scalars
    {E F K W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
    [Group K] [TopologicalSpace K] [ChartedSpace F K]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    [Module.Finite ℂ W] (μ : Representation ℂ K W)
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ) :
    letI : Module ℝ W := complexModuleReal W
    letI : IsScalarTower ℝ ℂ W := complexModuleScalarTower W
    IsSmoothFiniteRepresentation (I := I) inferInstance μ := by
  let t := (Module.finBasis ℂ W).equivFun
  have ht := (isSmoothFiniteRepresentation_iff_contMDiff _ μ t).mp hμ
  let : Module ℝ W := complexModuleReal W
  let : IsScalarTower ℝ ℂ W := complexModuleScalarTower W
  exact (isSmoothFiniteRepresentation_iff_contMDiff _ μ t).mpr ht

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- The finite-index criterion for the selected normalized inducing summand,
applied to the tensor of the specified distinguished factor constituents.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_selected_product_factors
    {ι E F E₀ F₀ Eₖ Fₖ K₀ Mₚ L V₀ U₀ W : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace F] (I : ModelWithCorners ℝ E F)
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace F₀]
    (I₀ : ModelWithCorners ℝ E₀ F₀)
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [TopologicalSpace Fₖ]
    (Iₖ : ModelWithCorners ℝ Eₖ Fₖ)
    [Group K₀] [TopologicalSpace K₀] [ChartedSpace F₀ K₀] [IsTopologicalGroup K₀]
    [T2Space K₀] [CompactSpace K₀] [Group Mₚ] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V₀] [Module ℂ V₀] [Module ℝ V₀] [IsScalarTower ℝ ℂ V₀]
    [NormedAddCommGroup U₀] [NormedSpace ℂ U₀] [NormedSpace ℝ U₀]
    [IsScalarTower ℝ ℂ U₀] [Module.Finite ℂ U₀]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [Nontrivial W]
    {E' F' G K B V U : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, TopologicalSpace (F' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (F' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (F' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace F (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    [∀ i, Group (K i)] [∀ i, Group (B i)]
    [TopologicalSpace (∀ i, K i)] [ChartedSpace Fₖ (∀ i, K i)]
    [IsTopologicalGroup (∀ i, K i)] [T2Space (∀ i, K i)] [CompactSpace (∀ i, K i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, IsScalarTower ℝ ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (hproj : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hinc : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (φ : ∀ i, B i →* G i) (k : ∀ i, K i →* G i)
    (hBK : ∀ g : ∀ i, G i, ∃ b u, MonoidHom.piMap φ b * MonoidHom.piMap k u = g)
    (mK : Mₚ →* (∀ i, K i)) (mB : Mₚ →* (∀ i, B i))
    (σ : ∀ i, Representation ℂ (B i) (V i))
    (τ : Representation ℂ (∀ i, B i) U₀)
    (σₚ : Representation ℂ (∀ i, B i) W) (a : Representation.Equiv (externalPiTensorProduct σ) σₚ)
    (F₁ : σₚ.IntertwiningMap τ) (R : τ.IntertwiningMap σₚ) (hRF : Function.LeftInverse R F₁)
    (ρ : Representation ℂ K₀ V₀) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V₀)
    (adj : K₀ → L →ₗ[ℝ] L)
    (hcov : ∀ k₀ X v, ρ k₀ (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k₀) X) (ρ k₀ v))
    (H : Subgroup K₀) [H.FiniteIndex] (p : (∀ i, K i) →* H) (hp : Function.Surjective p)
    (r : GroupLieAlgebra I (∀ i, G i) ≃ₗ⁅ℝ⁆ L)
    (t : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ i, G i)) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (ht : ∀ X, t (1 ⊗ₜ[ℝ] X) = 1 ⊗ₜ[ℝ] r X)
    (κ : Representation ℂ K₀ U₀) [IsIrreducible κ]
    (hκ : IsSmoothFiniteRepresentation (I := I₀) inferInstance κ)
    (hρ : IsSmoothLocallyFinite (I := I₀) ρ)
    (hD : HasDistinguishedJointTypeSubquotient κ ρ d)
    (A : κ.IntertwiningMap ρ) (hm : Module.finrank ℂ (κ.IntertwiningMap ρ) = 1)
    (μ : ∀ i, Representation ℂ (K i) (U i))
    (μₚ : Representation ℂ (∀ i, K i) W) [IsIrreducible (μₚ.comp mK)]
    (eμ : Representation.Equiv (externalPiTensorProduct μ) μₚ)
    (hμ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance μₚ)
    (hC : σₚ.comp mB = μₚ.comp mK)
    (b : μₚ.IntertwiningMap (κ.comp (H.subtype.comp p))) (hb : Function.Injective b)
    (hFb : F₁.toLinearMap = b.toLinearMap) :
    let P i := smoothFiniteCoinducedSubrepresentation (I' i) (k i) (φ i) (σ i)
    let dF i := differentiatedInducedAction (I := I' i) (k i) (φ i) (σ i)
    let iG := MonoidHom.piMap k
    let jG := MonoidHom.piMap φ
    let Pₚ := smoothFiniteCoinducedSubrepresentation I iG jG σₚ
    let Q := smoothFiniteCoinducedSubrepresentation I iG jG τ
    let C := smoothLocallyFinitePart Iₖ (coind mK (σₚ.comp mB))
    let dQ := differentiatedInducedAction (I := I) iG jG τ
    ∀ (e : Representation.Equiv (ρ.comp (H.subtype.comp p)) Q.toRepresentation)
      (eC : Representation.Equiv Pₚ.toRepresentation C.toRepresentation),
      (∀ X v, e (d (t X) v) = dQ X (e v)) →
      (∀ v, (e (A v)).val.val 1 = v) →
      (∀ w k', (eC w).val.val k' = w.val.val (iG k')) →
      (∀ i, HasDistinguishedJointTypeSubquotient (μ i) (P i).toRepresentation (dF i)) →
      (IsUnitarizableDistinguishedConstituent ρ d κ ↔
        ∀ i, IsUnitarizableDistinguishedConstituent (P i).toRepresentation (dF i) (μ i)) := by
  intro P dF iG jG Pₚ Q C dQ e eC he hAeval heC hFactor
  obtain ⟨J, add, mod, π, ds, D, _, hsub, hU⟩ :=
    exists_distinguishedPiProduct_constituent_with_unitarity_iff
      I I' hproj hinc φ k σ σₚ a μ μₚ eμ hFactor
  let : ∀ i, AddCommGroup (J i) := add
  let : ∀ i, Module ℂ (J i) := mod
  let : Module ℝ (⨂[ℂ] i, J i) := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (⨂[ℂ] i, J i) := IsScalarTower.restrictScalars ℝ ℂ _
  let : Nontrivial (⨂[ℂ] i, J i) := nontrivial_of_product_simple_subquotient hsub
  exact (isUnitarizableDistinguishedConstituent_iff_of_compatible_compact_orbits
    I I₀ Iₖ iG jG hBK mK mB τ σₚ F₁ R hRF ρ d adj hcov H p hp r t ht
    κ (smoothFiniteRepresentation_restrict_real_scalars κ hκ) hρ hD A hm
    μₚ (smoothFiniteRepresentation_restrict_real_scalars μₚ hμ) hC b hb hFb
    (externalPiTensorProduct π) D e eC
    he hAeval heC hsub).trans hU

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- For the actual pullback along a Levi covering product, the compact
and differentiated actions and the evaluation at the identity agree.
The Lie structures on the three products are pulled back along the
covering and its subgroup maps. Smooth factorization on the individual
factors and the product Cartan intersections give compact restriction.
Compatible normalized inducing and compact inclusions identify
unitarizability of the distinguished Levi constituent with that of
all selected factor constituents.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
    {ι E₀ Eₖ Eᵦ G₀ U₀ W : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [NormedAddCommGroup Eᵦ] [NormedSpace ℝ Eᵦ] [FiniteDimensional ℝ Eᵦ]
    [Group G₀] [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
    [NormedAddCommGroup U₀] [NormedSpace ℂ U₀] [NormedSpace ℝ U₀]
    [IsScalarTower ℝ ℂ U₀] [Module.Finite ℂ U₀]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [Nontrivial W]
    {E' Eᵦ' Eₖ' G V U : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, NormedAddCommGroup (Eᵦ' i)] [∀ i, NormedSpace ℝ (Eᵦ' i)]
    [∀ i, FiniteDimensional ℝ (Eᵦ' i)]
    [∀ i, NormedAddCommGroup (Eₖ' i)] [∀ i, NormedSpace ℝ (Eₖ' i)]
    [∀ i, FiniteDimensional ℝ (Eₖ' i)]
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, ChartedSpace (E' i) (G i)] [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (G i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, IsScalarTower ℝ ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (B₀ K₀ S : Subgroup G₀)
    [ChartedSpace Eᵦ B₀] [LieGroup 𝓘(ℝ, Eᵦ) ∞ B₀]
    [ChartedSpace Eₖ K₀] [LieGroup 𝓘(ℝ, Eₖ) ∞ K₀] [IsTopologicalGroup K₀]
    [T2Space K₀] [CompactSpace K₀] [hS : Fact (IsOpen (S : Set G₀))]
    (hK₀ : ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, E₀) ∞ K₀.subtype)
    (hBS : ∀ g : G₀, ∃ b : B₀, ∃ s : S, (b : G₀) * (s : G₀) = g)
    (p : (∀ i, G i) →* S) (hp : Function.Surjective p)
    (hcover : IsCoveringMap (p : (∀ i, G i) → S))
    (B K M : ∀ i, Subgroup (G i)) (hM : ∀ i, M i = B i ⊓ K i)
    [∀ i, ChartedSpace (Eᵦ' i) (B i)] [∀ i, LieGroup 𝓘(ℝ, Eᵦ' i) ∞ (B i)]
    [∀ i, ChartedSpace (Eₖ' i) (K i)] [∀ i, LieGroup 𝓘(ℝ, Eₖ' i) ∞ (K i)]
    [IsTopologicalGroup (∀ i, K i)]
    [T2Space (∀ i, K i)] [CompactSpace (∀ i, K i)]
    (hB : (B₀.comap S.subtype).comap p = Subgroup.pi Set.univ B)
    (hK : (K₀.comap S.subtype).comap p = Subgroup.pi Set.univ K)
    (bF : ∀ i, G i → B i) (kF : ∀ i, G i → K i)
    (hBK : ∀ i (g : G i), (bF i g : G i) * (kF i g : G i) = g)
    (hbF : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eᵦ' i) ∞ (bF i))
    (hkF : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eₖ' i) ∞ (kF i))
    (σ₀ : Representation ℂ B₀ U₀) (κ : Representation ℂ K₀ U₀) [IsIrreducible κ]
    (hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance κ)
    (σ : ∀ i, Representation ℂ (B i) (V i))
    (μ : ∀ i, Representation ℂ (K i) (U i))
    (σₚ : Representation ℂ (∀ i, B i) W)
    (a : Representation.Equiv (externalPiTensorProduct σ) σₚ)
    (μₚ : Representation ℂ (∀ i, K i) W)
    (eμ : Representation.Equiv (externalPiTensorProduct μ) μₚ) :
    let mB := MonoidHom.piMap (fun i ↦ Subgroup.inclusion
      (show M i ≤ B i by rw [hM i]; exact inf_le_left))
    let mK := MonoidHom.piMap (fun i ↦ Subgroup.inclusion
      (show M i ≤ K i by rw [hM i]; exact inf_le_right))
    let pB := factorProductSubgroupMap S B₀ p B hB
    let pK := factorProductSubgroupMap S K₀ p K hK
    let hlocB := isLocalHomeomorph_factorProductSubgroupMap S B₀ p B hB hS.out hcover
    let hlocK := isLocalHomeomorph_factorProductSubgroupMap S K₀ p K hK hS.out hcover
    let := localHomeomorphPullbackChartedSpace (V := Eᵦ) hlocB
    let := localHomeomorphPullbackChartedSpace (V := Eₖ) hlocK
    let τ : Representation ℂ (∀ i, B i) U₀ := σ₀.comp pB
    let P₀ := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, E₀) K₀.subtype B₀.subtype σ₀
    let d₀ := differentiatedInducedAction (I := 𝓘(ℝ, E₀)) K₀.subtype B₀.subtype σ₀
    let P i := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, E' i) (K i).subtype (B i).subtype (σ i)
    let dF i := differentiatedInducedAction (I := 𝓘(ℝ, E' i)) (K i).subtype (B i).subtype (σ i)
    ∀ [IsIrreducible (μₚ.comp mK)]
      (F₁ : σₚ.IntertwiningMap τ) (R : Representation.IntertwiningMap τ σₚ)
      (b : μₚ.IntertwiningMap (κ.comp pK)) (A : κ.IntertwiningMap P₀.toRepresentation),
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eᵦ)) inferInstance σₚ →
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance μₚ →
      σₚ.comp mB = μₚ.comp mK →
      Function.LeftInverse R F₁ → Function.Injective b → F₁.toLinearMap = b.toLinearMap →
      (∀ v, (A v).val.val 1 = v) →
      HasDistinguishedJointTypeSubquotient κ P₀.toRepresentation d₀ →
      Module.finrank ℂ (κ.IntertwiningMap P₀.toRepresentation) = 1 →
      (∀ i, HasDistinguishedJointTypeSubquotient (μ i) (P i).toRepresentation (dF i)) →
      (IsUnitarizableDistinguishedConstituent P₀.toRepresentation d₀ κ ↔
        ∀ i, IsUnitarizableDistinguishedConstituent (P i).toRepresentation (dF i) (μ i)) := by
  intro mB mK pB pK hlocB hlocK CB CK τ P₀ d₀ P dF hIrr F₁ R b A
    hσₚ hμ hC hRF hb hFb hA hD hm hFactor
  let := CB
  let := CK
  let := localHomeomorphPullbackChartedSpace (V := E₀) hcover.isLocalHomeomorph
  let := localHomeomorphPullback_lieGroup (V := E₀) p hcover.isLocalHomeomorph
  let := localHomeomorphPullback_lieGroup (V := Eₖ) pK hlocK
  let iG := MonoidHom.piMap (fun i ↦ (K i).subtype)
  obtain ⟨hd, hproj, hinc⟩ := factorProduct_smooth_coordinates_of_localHomeomorph
    (E := E₀) (E' := E') p hcover.isLocalHomeomorph
  obtain ⟨_, _, _, _, hbP⟩ := covering_product_subgroup_smooth_factor_maps
    (E := E₀) (ED := Eᵦ) (E' := E') (ED' := Eᵦ') S B₀ p hcover B hB bF hbF
  obtain ⟨_, _, _, hiG, hkP⟩ := covering_product_subgroup_smooth_factor_maps
    (E := E₀) (ED := Eₖ) (E' := E') (ED' := Eₖ') S K₀ p hcover K hK kF hkF
  let bP (g : ∀ i, G i) (i : ι) := bF i (g i)
  let kP (g : ∀ i, G i) (i : ι) := kF i (g i)
  have hBKp (g : ∀ i, G i) (i : ι) : (bP g i : G i) * (kP g i : G i) = g i :=
    hBK i (g i)
  have hσjoint := contMDiff_finiteRepresentation_action σₚ
    ((isSmoothFiniteRepresentation_iff_contMDiff _ σₚ (LinearEquiv.refl ℂ W)).mp hσₚ)
  obtain ⟨eC, heC⟩ :=
    exists_equiv_smoothCompactRestriction_piSubgroups 𝓘(ℝ, E₀) 𝓘(ℝ, Eᵦ) 𝓘(ℝ, Eₖ)
      B K M hM σₚ bP kP hBKp hbP hkP hσjoint hiG
  obtain ⟨hL, q, r, t, hq, hqval, _, ht, e, hepoint, heLie⟩ :=
    exists_equiv_differentiatedInduction_factorProduct_pullback 𝓘(ℝ, E₀) 𝓘(ℝ, E₀)
      B₀ K₀ S hBS σ₀ p hp hd B K hB hK
  let H := S.comap K₀.subtype
  let : H.FiniteIndex := hL
  have hqK : H.subtype.comp q = pK := by
    apply MonoidHom.ext
    intro k
    apply Subtype.ext
    exact (hqval k).trans (factorProductSubgroupMap_coe S K₀ p K hK k).symm
  let b' : μₚ.IntertwiningMap (κ.comp (H.subtype.comp q)) :=
    ⟨b.toLinearMap, fun k ↦ by rw [hqK]; exact b.isIntertwining' k⟩
  have hprod (g : ∀ i, G i) :
      ∃ b k, MonoidHom.piMap (fun i ↦ (B i).subtype) b * iG k = g :=
    ⟨bP g, kP g, funext (hBKp g)⟩
  have hEval : ∀ v, (e (A v)).val.val 1 = v := by
    intro v
    rw [hepoint, map_one]
    exact hA v
  let : Module ℝ (coindV B₀.subtype σ₀) := (coindV B₀.subtype σ₀).module'
  let : IsScalarTower ℝ ℂ (coindV B₀.subtype σ₀) := (coindV B₀.subtype σ₀).isScalarTower
  exact isUnitarizableDistinguishedConstituent_iff_of_selected_product_factors
    𝓘(ℝ, E₀) 𝓘(ℝ, Eₖ) 𝓘(ℝ, Eₖ) (fun i ↦ 𝓘(ℝ, E' i))
    hproj hinc (fun i ↦ (B i).subtype) (fun i ↦ (K i).subtype)
    hprod mK mB σ τ σₚ a F₁ R hRF P₀.toRepresentation d₀
    (fun k ↦ (LieGroups.lieAdjoint (I := 𝓘(ℝ, E₀)) (k : G₀)).toLinearMap)
    (differentiatedInducedAction_covariant K₀.subtype B₀.subtype σ₀)
    H q hq r t (ht 1) κ hκ
    (isSmoothLocallyFinite_smoothFiniteCoinduced 𝓘(ℝ, E₀) 𝓘(ℝ, Eₖ) K₀.subtype B₀.subtype σ₀ hK₀)
    hD A hm μ μₚ eμ hμ hC b' hb hFb e eC heLie hEval heC hFactor

end Langlands.RealCoveringGroups
