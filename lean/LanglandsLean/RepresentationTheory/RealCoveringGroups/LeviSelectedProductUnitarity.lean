import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeriesInducingEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointSubquotientDescent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRestrictionAlong
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviChosenProductConstituent

/-! # The distinguished Levi constituent compared with all of its selected factors -/

noncomputable section

open Representation
open scoped ContDiff Manifold LieGroup TensorProduct PiTensorProduct MonoidAlgebra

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


local instance selectedProductInducedAddCommGroup
    {E H G K B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [Monoid K] [Monoid B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (k : K →* G) (φ : B →* G) (σ : Representation ℂ B V) :
    AddCommGroup (smoothFiniteCoinducedSubrepresentation I k φ σ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) _

local instance selectedInducingNumeratorAddCommGroup
    {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} (S : Submodule (jointActionAlgebra ρ d) V) :
    AddCommGroup S := Submodule.addCommGroup (R := jointActionAlgebra ρ d) S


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

private theorem submodule_eq_bot_or_top_of_real_jointAction
    {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℝ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Module.End ℂ V)
    [Module (jointActionAlgebra ρ d) W] [IsScalarTower ℂ (jointActionAlgebra ρ d) W]
    (hs : IsSimpleModule (jointActionAlgebra ρ d) W) (A : Submodule ℂ W)
    (hK : ∀ k w, w ∈ A → algebraActionRepresentation (jointActionCompactHom ρ d) W k w ∈ A)
    (hL : ∀ X w, w ∈ A → realLieAction (jointActionModuleLieHom ρ d W) X w ∈ A) :
    A = ⊥ ∨ A = ⊤ := by
  refine (isSimpleModule_jointActionModule_iff (W := W) ρ d).mp hs A hK ?_
  intro X w hw
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul z X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
    exact A.smul_mem z (hL X w hw)
  | add X Y hX hY =>
    rw [map_add, LinearMap.add_apply]
    exact A.add_mem hX hY

private theorem isUnitarizable_iff_of_selectedJointSummand
    {K K' g g' V W : Type*} [Group K] [Group K']
    [LieRing g] [LieAlgebra ℝ g] [LieRing g'] [LieAlgebra ℝ g']
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : Subgroup K) [Finite (K ⧸ H)]
    (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (realLieAction d X v) = realLieAction d (adj k X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → realLieAction d X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (q : K' →* H) (hq : Function.Surjective q) (r : g' ≃ₗ⁅ℝ⁆ g)
    (π : Representation ℂ K' W) (d' : (ℂ ⊗[ℝ] g') →ₗ⁅ℂ⁆ Module.End ℂ W) :
    let ρH := ρ.comp H.subtype
    let B := jointActionAlgebra ρH d
    ∀ (P : Submodule B V) (proj : V →ₗ[B] P) (incl : P →ₗ[B] V),
      let : AddCommGroup P := Submodule.addCommGroup (R := B) P
      let τ := algebraActionRepresentation (A := B) (jointActionCompactHom ρH d) P
      let σ := realLieAction (jointActionModuleLieHom ρH d P)
      ∀ e : Representation.Equiv π (τ.comp q),
        Function.LeftInverse proj incl →
        (∀ X v, e (realLieAction d' X v) = σ (r X) (e v)) →
        (IsUnitarizable ρ (realLieAction d) ↔ IsUnitarizable π (realLieAction d')) := by
  intro ρH B P proj incl _ τ σ e hsplit he
  let : Nontrivial P := e.injective.nontrivial
  let κ := jointActionCompactHom ρH d
  let dH := jointActionLieHom ρH d
  have hproj : proj.restrictScalars ℂ ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : P)
    intro hz
    exact hv ((hsplit v).symm.trans (DFunLike.congr_fun hz (incl v)))
  have hQ := isUnitarizable_iff_of_finiteIndex_equivariant_summand H ρ (realLieAction d) adj hcov hirr τ σ
    (proj.restrictScalars ℂ) hproj (fun k v ↦ proj.map_smul (κ k) v)
    (fun X v ↦ proj.map_smul (dH (1 ⊗ₜ[ℝ] X)) v)
    (incl.restrictScalars ℂ) hsplit.injective (fun k v ↦ incl.map_smul (κ k) v)
    (fun X v ↦ incl.map_smul (dH (1 ⊗ₜ[ℝ] X)) v)
  exact hQ.trans ((isUnitarizable_comp_iff_of_surjective q hq τ σ).symm.trans
    ((isUnitarizable_comp_lieHom_iff_of_surjective r.toLieHom r.surjective (τ.comp q) σ).symm.trans
      (isUnitarizable_iff_of_intertwining_equiv e he).symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 250000 in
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
  obtain ⟨Vq, add, mod, π, _, D, _, hsub, hU⟩ :=
    exists_distinguishedPiProduct_constituent_with_unitarity_iff
      𝓘(ℝ, E₀) (fun i ↦ 𝓘(ℝ, E' i)) hproj hinc
      (fun i ↦ (B i).subtype) (fun i ↦ (K i).subtype) σ σₚ a μ μₚ eμ hFactor
  let : ∀ i, AddCommGroup (Vq i) := add
  let : ∀ i, Module ℂ (Vq i) := mod
  let : Module ℝ (⨂[ℂ] i, Vq i) := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (⨂[ℂ] i, Vq i) := IsScalarTower.restrictScalars ℝ ℂ _
  let : Nontrivial (⨂[ℂ] i, Vq i) := nontrivial_of_product_simple_subquotient hsub
  let jG := MonoidHom.piMap (fun i ↦ (B i).subtype)
  let productSeries := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, E₀) iG jG σₚ
  let pullbackSeries := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, E₀) iG jG τ
  let compactOrbit := smoothLocallyFinitePart 𝓘(ℝ, Eₖ) (coind mK (σₚ.comp mB))
  let productAction := differentiatedInducedAction (I := 𝓘(ℝ, E₀)) iG jG σₚ
  let ambientAction := P₀.toRepresentation
  let tensorAction := externalPiTensorProduct π
  let adj (k : K₀) := (LieGroups.lieAdjoint (I := 𝓘(ℝ, E₀)) (k : G₀)).toLinearMap
  have hcov := differentiatedInducedAction_covariant (I := 𝓘(ℝ, E₀)) K₀.subtype B₀.subtype σ₀
  have hκReal := smoothFiniteRepresentation_restrict_real_scalars κ hκ
  have hμReal := smoothFiniteRepresentation_restrict_real_scalars μₚ hμ
  let : Module ℝ U₀ := complexModuleReal U₀
  let : IsScalarTower ℝ ℂ U₀ := complexModuleScalarTower U₀
  let : Module ℝ W := complexModuleReal W
  let : IsScalarTower ℝ ℂ W := complexModuleScalarTower W
  have hρSmooth := isSmoothLocallyFinite_smoothFiniteCoinduced
    𝓘(ℝ, E₀) 𝓘(ℝ, Eₖ) K₀.subtype B₀.subtype σ₀ hK₀
  let : Nontrivial κ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K₀) κ.asModule
  let : Nontrivial U₀ := κ.asModuleEquiv.symm.toEquiv.nontrivial
  have hAne : A ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : U₀)
    have hzv : A v = 0 := DFunLike.congr_fun hz v
    have hz' : (e (A v)).val.val 1 = 0 := by rw [hzv, map_zero]; rfl
    exact hv ((hEval v).symm.trans hz')
  obtain ⟨numerator, relations, f, hs, hfA, hf⟩ :=
    exists_distinguishedJointNumerator_lift_of_occurrence ambientAction d₀ κ hκReal hρSmooth hD A hAne hm
  let T := smoothCompactCoinducedIntertwiningEquiv mK μₚ (σₚ.comp mB) inferInstance hμReal
  have hfin : Module.finrank ℂ (μₚ.IntertwiningMap compactOrbit.toRepresentation) = 1 := by
    refine T.finrank_eq.trans ?_
    rw [hC]
    exact IsIrreducible.finrank_intertwiningMap_self _
  have hDP : HasDistinguishedJointTypeSubquotient μₚ productSeries.toRepresentation productAction :=
    hasDistinguishedJointTypeSubquotient_of_compact_equiv productAction eC.symm hμReal
      (isSmoothLocallyFinite_smoothLocallyFinitePart _) hfin
  let c : IntertwiningMap (μₚ.comp mK) (σₚ.comp mB) :=
    ⟨LinearMap.id, fun x ↦ by rw [hC, LinearMap.id_comp, LinearMap.comp_id]⟩
  obtain ⟨A', _, hA'⟩ := exists_inducedCompactOrbit_of_restriction_equiv
    (IG := 𝓘(ℝ, E₀)) (IK := 𝓘(ℝ, Eₖ)) jG iG mK mB σₚ μₚ hμReal c eC heC
  have hfEval (v : U₀) : (e ((f v : numerator) : P₀.toSubmodule)).val.val 1 = v := by
    rw [hfA]
    exact hEval v
  have hFEval (v : W) : F₁ ((A' v).val.val 1) = b' v := by
    rw [hA']
    exact LinearMap.congr_fun hFb v
  have hCompare : IsUnitarizableDistinguishedConstituent ambientAction d₀ κ ↔
      IsUnitarizable tensorAction (realLieAction D) := by
    obtain ⟨i, R', hRi, hi, _, hiL, hRL⟩ := exists_split_differentiatedInduction_over_equiv
      𝓘(ℝ, E₀) iG jG ambientAction d₀ (H.subtype.comp q) t.toLieHom F₁ R hRF e heLie
    let κS := algebraActionRepresentation (A := jointActionAlgebra ambientAction d₀)
      (K := K₀) (jointActionCompactHom ambientAction d₀) numerator
    let f' : IntertwiningMap (κ.comp (H.subtype.comp q)) (κS.comp (H.subtype.comp q)) :=
      ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (H.subtype (q k))⟩
    let a := f'.comp b'
    let n : IntertwiningMap (κS.comp (H.subtype.comp q)) (ambientAction.comp (H.subtype.comp q)) :=
      ⟨numerator.subtype.restrictScalars ℂ, fun _ ↦ rfl⟩
    let liftToInduction := e.toIntertwiningMap.comp (n.comp a)
    let liftFromSummand := e.toIntertwiningMap.comp (i.comp A')
    have h₁ (x : W) : (liftToInduction x).val.val 1 = (liftFromSummand x).val.val 1 :=
      (hfEval (b' x)).trans ((hi (A' x) 1).trans (hFEval x)).symm
    have eval (A : μₚ.IntertwiningMap pullbackSeries.toRepresentation) (x : W) (k : (∀ i, K i)) :
        (A (μₚ k x)).val.val 1 = (A x).val.val (iG k) := by
      have h := congrArg (fun y : pullbackSeries.toSubmodule ↦ y.val.val 1) (A.isIntertwining _ _ k x)
      change (A (μₚ k x)).val.val 1 = (A x).val.val (1 * iG k) at h
      simpa only [one_mul] using h
    have hEq (x : W) : liftToInduction x = liftFromSummand x := by
      apply Subtype.ext
      apply Subtype.ext
      funext g
      obtain ⟨c, k, rfl⟩ := hprod g
      rw [(liftToInduction x).val.property c (iG k), (liftFromSummand x).val.property c (iG k),
        ← eval liftToInduction x k, ← eval liftFromSummand x k, h₁]
    have hmem (x : W) : ((a x : numerator) : P₀.toSubmodule) ∈ i.toLinearMap.range := by
      exact ⟨A' x, (e.injective (hEq x)).symm⟩
    let R := jointActionAlgebra ambientAction d₀
    let : AddCommGroup numerator := Submodule.addCommGroup (R := R) numerator
    let Q := Quotient (Submodule.quotientRel (R := R) (M := numerator) relations)
    let : AddCommGroup Q := Submodule.Quotient.addCommGroup (R := R) (M := numerator) relations
    let : Module ℂ Q := Submodule.Quotient.module' (R := R) (M := numerator) (S := ℂ) relations
    let : Module R Q := Submodule.Quotient.module (R := R) (M := numerator) relations
    let : IsScalarTower ℂ R Q := Submodule.Quotient.isScalarTower (R := R) (M := numerator) (S := ℂ) relations R
    let ρQ : Representation ℂ K₀ Q :=
      algebraActionRepresentation (A := R) (jointActionCompactHom ambientAction d₀) Q
    let qN := Submodule.mkQ (R := R) relations
    have ha : ∃ x, qN (a x) ≠ 0 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : W)
      exact ⟨x, fun hz ↦ hx (hb (hf (show qN (f (b x)) = qN (f (b 0)) from
        hz.trans (by simp only [map_zero]))))⟩
    have hSummand := exists_selected_constituent_equiv_finiteIndex_summand (V' := productSeries.toSubmodule)
      ambientAction d₀ H (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k)) hcov numerator relations hs
      q hq t.toLieHom t.surjective productSeries.toRepresentation productAction i R' hRi hiL hRL μₚ a ha hmem hDP tensorAction D hsub
    obtain ⟨P, proj, incl, eP, hsplit, heP⟩ := hSummand
    let fQ : κ.IntertwiningMap ρQ :=
      (algebraActionIntertwiner (A := R) (jointActionCompactHom ambientAction d₀) qN).comp f
    have hfQ : fQ ≠ 0 := by
      obtain ⟨x, hx⟩ := ha
      intro h
      exact hx (DFunLike.congr_fun h (b' x))
    let dQ := jointActionModuleLieHom ambientAction d₀ Q
    let : Nontrivial Q := IsSimpleModule.nontrivial (jointActionAlgebra ambientAction d₀) Q
    have hcovQ := jointActionModuleLieHom_covariant (W := Q) ambientAction d₀
      (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k)) hcov
    have hirr := submodule_eq_bot_or_top_of_real_jointAction (W := Q) ambientAction d₀ hs
    refine (isUnitarizableDistinguishedConstituent_iff ambientAction d₀ κ hD
      numerator relations hs fQ hfQ).trans
      (isUnitarizable_iff_of_selectedJointSummand ρQ dQ H (fun k X ↦ adj k X)
        ?_ hirr q hq r tensorAction D P proj incl eP hsplit ?_)
    · intro k X v
      simpa only [realLieAction_apply, TensorProduct.map_tmul, LinearMap.id_apply] using
        hcovQ k (1 ⊗ₜ[ℝ] X) v
    · intro X x
      have htX : t.toLieHom (1 ⊗ₜ[ℝ] X) = 1 ⊗ₜ[ℝ] r X := ht 1 X
      simpa only [realLieAction_apply, htX] using! heP (1 ⊗ₜ[ℝ] X) x
  exact hCompare.trans hU

end Langlands.RealCoveringGroups
