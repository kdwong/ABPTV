import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteLeviBorelNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCartanSummandLifts

/-! # Unitarizability of the normalized Levi series and of its factors -/

noncomputable section

open Representation
open scoped ContDiff Manifold LieGroup TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
private theorem cartanRetraction_comp_product_of_connected_kernels
    {ι B₀ M₀ : Type*} [Group B₀] [TopologicalSpace B₀]
    [Group M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    {B M : ι → Type*} [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, Group (M i)]
    (m₀ : B₀ →* M₀) (hm₀ : Continuous m₀) (j₀ : M₀ →* B₀)
    (hret₀ : ∀ x, m₀ (j₀ x) = x)
    (m : ∀ i, B i →* M i) [∀ i, ConnectedSpace (m i).ker]
    (j : ∀ i, M i →* B i) (hret : ∀ i, (m i).comp (j i) = MonoidHom.id (M i))
    (p : (∀ i, B i) →* B₀) (hp : Continuous p)
    (q : (∀ i, M i) →* M₀) (hq : j₀.comp q = p.comp (MonoidHom.piMap j)) :
    ∀ b, m₀ (p b) = q (fun i ↦ m i (b i)) := by
  intro b
  let y (i : ι) := m i (b i)
  let x (i : ι) : (m i).ker := ⟨b i * (j i (y i))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show m i (j i (y i)) = y i from
      DFunLike.congr_fun (hret i) (y i)]
    exact mul_inv_cancel _⟩
  let pker := MonoidHom.piMap (fun i ↦ (m i).ker.subtype)
  let u := (m₀.comp p).comp pker
  have hu : Continuous u :=
    (hm₀.comp hp).comp (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))
  have hux : u x = 1 :=
    (TotallyDisconnectedSpace.eq_of_continuous u hu x 1).trans (map_one u)
  have hxy : pker x * (MonoidHom.piMap j) y = b := by
    funext i
    change b i * (j i (y i))⁻¹ * j i (y i) = b i
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hy : m₀ (p ((MonoidHom.piMap j) y)) = q y := by
    rw [show p ((MonoidHom.piMap j) y) = j₀ (q y) from
      (DFunLike.congr_fun hq y).symm, hret₀]
  calc
    m₀ (p b) = u x * m₀ (p ((MonoidHom.piMap j) y)) := by
      rw [← hxy, map_mul, map_mul]
      rfl
    _ = q y := by rw [hux, hy, one_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On a Levi covering product with the specified subgroup preimages,
the logarithm comparisons and Borel adjoint traces give the scalar
normalization on each factor. Together with the compact rotation
conditions this lifts a common Cartan inclusion. The distinguished
constituent of the original normalized series is unitarizable
precisely when those of all normalized factor series are unitarizable.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_normalized_levi_product
    {ι E₀ Eᵦ Eₖ G₀ U₀ L J : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Eᵦ] [NormedSpace ℝ Eᵦ] [FiniteDimensional ℝ Eᵦ]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [Group G₀] [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
    [NormedAddCommGroup U₀] [NormedSpace ℂ U₀] [NormedSpace ℝ U₀]
    [IsScalarTower ℝ ℂ U₀] [Module.Finite ℂ U₀]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {E' Eᵦ' Eₖ' G V U L' A : ι → Type*}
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
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, Module.Finite ℂ (U i)]
    [∀ i, NormedAddCommGroup (L' i)] [∀ i, NormedSpace ℝ (L' i)]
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
    [IsTopologicalGroup (∀ i, K i)] [T2Space (∀ i, K i)] [CompactSpace (∀ i, K i)]
    (hB : (B₀.comap S.subtype).comap p = Subgroup.pi Set.univ B)
    (hK : (K₀.comap S.subtype).comap p = Subgroup.pi Set.univ K)
    (bF : ∀ i, G i → B i) (kF : ∀ i, G i → K i)
    (hBK : ∀ i (g : G i), (bF i g : G i) * (kF i g : G i) = g)
    (hbF : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eᵦ' i) ∞ (bF i))
    (hkF : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eₖ' i) ∞ (kF i))
    [DiscreteTopology ↥(B₀ ⊓ K₀)]
    (m₀ : B₀ →* ↥(B₀ ⊓ K₀)) (hm₀ : Continuous m₀)
    (hret₀ : ∀ x, m₀ (Subgroup.inclusion inf_le_left x) = x)
    (m : ∀ i, B i →* M i) [∀ i, ConnectedSpace (m i).ker]
    (ℓ₀ : B₀ →* Multiplicative L) (ℓ : ∀ i, B i →* Multiplicative (L' i))
    (hℓ₀ : ContMDiff 𝓘(ℝ, Eᵦ) 𝓘(ℝ, L) ∞ (fun b ↦ (ℓ₀ b).toAdd))
    (hℓF : ∀ i, ContMDiff 𝓘(ℝ, Eᵦ' i) 𝓘(ℝ, L' i) ∞ (fun b ↦ (ℓ i b).toAdd))
    (r₀ : Finset (L →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (L' i →ₗ[ℝ] ℝ))
    (ν : L →ₗ[ℝ] ℂ) (d : ∀ i, L' i →L[ℝ] L)
    (κ : Representation ℂ K₀ U₀) [IsIrreducible κ]
    (hκ : letI := complexModuleReal U₀; letI := complexModuleScalarTower U₀
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance κ)
    (δ : ∀ i, Representation ℂ (M i) (V i)) (μ : ∀ i, Representation ℂ (K i) (U i))
    (hμ : ∀ i, letI := complexModuleReal (U i); letI := complexModuleScalarTower (U i)
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ' i)) inferInstance (μ i))
    (γ : ∀ i, A i → ℝ → K i) (ξ : J → ℝ → K₀) (s : (Σ i, A i) → J)
    (hsγ : ∀ i x, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ' i) ∞ (γ i x))
    (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ) ∞ (ξ j))
    (hγ₀ : ∀ i x, γ i x 0 = 1) (hξ₀ : ∀ j, ξ j 0 = 1)
    (hγmul : ∀ i x t z, γ i x (t + z) = γ i x t * γ i x z)
    (hγperiod : ∀ i x, γ i x (4 * Real.pi) = 1)
    (hγgen : ∀ i, Subgroup.closure (Set.range fun z : A i × ℝ ↦ γ i z.1 z.2) = ⊤)
    (hκlevel : letI := complexModuleReal U₀; letI := complexModuleScalarTower U₀
      HasRepresentationLevelAtMost inferInstance κ hκ
        (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ)) (ξ j) (hξ₀ j)) (1 / 2))
    (hμlevel : ∀ i, letI := complexModuleReal (U i); letI := complexModuleScalarTower (U i)
      HasRepresentationLevelAtMost inferInstance (μ i) (hμ i)
        (fun x ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ' i)) (γ i x) (hγ₀ i x)) (1 / 2)) :
    let jB (i : ι) := Subgroup.inclusion (show M i ≤ B i by rw [hM i]; exact inf_le_left)
    let iK (i : ι) := Subgroup.inclusion (show M i ≤ K i by rw [hM i]; exact inf_le_right)
    let i₀ : ↥(B₀ ⊓ K₀) →* K₀ := Subgroup.inclusion inf_le_right
    let pB := factorProductSubgroupMap S B₀ p B hB
    let pK := factorProductSubgroupMap S K₀ p K hK
    let hI := (exists_factorProductCartanMap S B₀ K₀ p B K M hM hB hK).choose
    let q := factorProductSubgroupMap S (B₀ ⊓ K₀) p M hI
    let σ₀ := normalizedInducingRepresentation m₀ ℓ₀ (κ.comp i₀) r₀ ν
    let σ i := normalizedInducingRepresentation (m i) (ℓ i) (δ i) (r i) (ν.comp (d i).toLinearMap)
    let P₀ := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, E₀) K₀.subtype B₀.subtype σ₀
    let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
    let d₀ := differentiatedInducedAction (I := 𝓘(ℝ, E₀)) K₀.subtype B₀.subtype σ₀
    let P i := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, E' i) (K i).subtype (B i).subtype (σ i)
    let : ∀ i, AddCommGroup (P i).toSubmodule :=
      fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
    let dF i := differentiatedInducedAction (I := 𝓘(ℝ, E' i)) (K i).subtype (B i).subtype (σ i)
    let 𝔟₀ := GroupLieAlgebra 𝓘(ℝ, Eᵦ) B₀
    let 𝔟 i := GroupLieAlgebra 𝓘(ℝ, Eᵦ' i) (B i)
    let D₀ := mfderiv 𝓘(ℝ, Eᵦ) 𝓘(ℝ, L) (fun b ↦ (ℓ₀ b).toAdd) 1
    let D i := mfderiv 𝓘(ℝ, Eᵦ' i) 𝓘(ℝ, L' i) (fun b ↦ (ℓ i b).toAdd) 1
    (∀ i (b : B i), (ℓ₀ (pB (MonoidHom.mulSingle (fun j ↦ ↥(B j)) i b))).toAdd =
      d i (ℓ i b).toAdd) →
    (∀ i, Function.Surjective (D i)) →
    (∀ X : 𝔟₀, (∑ α ∈ r₀, α) (D₀ X) = LinearMap.trace ℝ 𝔟₀ (LieAlgebra.ad ℝ 𝔟₀ X)) →
    (∀ i (X : 𝔟 i), (∑ α ∈ r i, α) (D i X) = LinearMap.trace ℝ (𝔟 i) (LieAlgebra.ad ℝ (𝔟 i) X)) →
    (∀ i, (m i).comp (jB i) = MonoidHom.id (M i)) →
    (∀ i, (ℓ i).comp (jB i) = 1) →
    (∀ i x, γ i x Real.pi ∈ (iK i).range) →
    (∀ j : Σ i, A i,
      (∀ t, pK (MonoidHom.mulSingle (fun i ↦ ↥(K i)) j.1 (γ j.1 j.2 t)) = ξ (s j) t) ∨
      (∀ t, pK (MonoidHom.mulSingle (fun i ↦ ↥(K i)) j.1 (γ j.1 j.2 t)) = ξ (s j) (-t))) →
    (∀ i, letI := complexModuleReal (V i); letI := complexModuleScalarTower (V i)
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eᵦ' i)) inferInstance (σ i)) →
    IsIrreducible (externalPiTensorProduct δ) →
    ∀ (u : (externalPiTensorProduct δ).IntertwiningMap ((κ.comp i₀).comp q))
      (v : IntertwiningMap ((κ.comp i₀).comp q) (externalPiTensorProduct δ))
      (O : κ.IntertwiningMap P₀.toRepresentation),
      (∀ i, Representation.Equiv ((μ i).comp (iK i)) (δ i)) →
      Function.LeftInverse v u →
      (∀ x, (O x).val.val 1 = x) →
      HasDistinguishedJointTypeSubquotient κ P₀.toRepresentation d₀ →
      Module.finrank ℂ (κ.IntertwiningMap P₀.toRepresentation) = 1 →
      (∀ i, HasDistinguishedJointTypeSubquotient (μ i) (P i).toRepresentation (dF i)) →
      (IsUnitarizableDistinguishedConstituent P₀.toRepresentation d₀ κ ↔
        ∀ i, IsUnitarizableDistinguishedConstituent (P i).toRepresentation (dF i) (μ i)) := by
  intro jB iK i₀ pB pK hI q σ₀ σ P₀ add₀ d₀ P addF dF 𝔟₀ 𝔟 D₀ D
    hlogF hsurj htrace htraceF hm' hℓ' hend hrot hσ hδ u v O c hvu hO hD hmult hF
  let := add₀
  let := addF
  have hc : pK.comp (MonoidHom.piMap iK) = i₀.comp q :=
    ((exists_factorProductCartanMap S B₀ K₀ p B K M hM hB hK).choose_spec.2).symm
  let hlocB := isLocalHomeomorph_factorProductSubgroupMap S B₀ p B hB hS.out hcover
  let hlocK := isLocalHomeomorph_factorProductSubgroupMap S K₀ p K hK hS.out hcover
  have hqB : (Subgroup.inclusion inf_le_left).comp q = pB.comp (MonoidHom.piMap jB) :=
    (exists_factorProductCartanMap S B₀ K₀ p B K M hM hB hK).choose_spec.1
  have hm := cartanRetraction_comp_product_of_connected_kernels
    m₀ hm₀ (Subgroup.inclusion inf_le_left) hret₀ m jB hm' pB hlocB.continuous q hqB
  let fB (i : ι) := pB.comp (MonoidHom.mulSingle (fun j ↦ ↥(B j)) i)
  have hfB : Pairwise fun i j ↦ ∀ x y, Commute (fB i x) (fB j y) := by
    intro i j hij x y
    change Commute (pB (Pi.mulSingle (M := fun k ↦ ↥(B k)) i x))
      (pB (Pi.mulSingle (M := fun k ↦ ↥(B k)) j y))
    exact (Pi.mulSingle_commute (f := fun k ↦ ↥(B k)) hij x y).map pB
  have hfBprod : MonoidHom.noncommPiCoprod fB hfB = pB := by
    apply MonoidHom.pi_ext
    intro i x
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    rfl
  have hℓ (b : ∀ i, B i) : (ℓ₀ (pB b)).toAdd = ∑ i, d i (ℓ i (b i)).toAdd := by
    rw [← hfBprod]
    simp only [MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd, Finset.noncommProd_eq_prod,
      toAdd_prod]
    exact Finset.sum_congr rfl (fun i _ ↦ hlogF i (b i))
  let := localHomeomorphPullbackChartedSpace (V := Eᵦ) hlocB
  let := localHomeomorphPullback_lieGroup (V := Eᵦ) pB hlocB
  let := localHomeomorphPullbackChartedSpace (V := Eₖ) hlocK
  obtain ⟨hdB, hprojB, hincB, _, _⟩ := covering_product_subgroup_smooth_factor_maps
    (E := E₀) (ED := Eᵦ) (E' := E') (ED' := Eᵦ') S B₀ p hcover B hB bF hbF
  have hr := positiveRootSum_restrict_of_product_covering_logarithmic_traces
    pB hdB hprojB hincB (fun b ↦ (ℓ₀ b).toAdd) (fun i b ↦ (ℓ i b).toAdd)
    hℓ₀ hℓF d hlogF r₀ r hsurj htrace htraceF
  obtain ⟨hdK, hprojK, hincK, _, _⟩ := covering_product_subgroup_smooth_factor_maps
    (E := E₀) (ED := Eₖ) (E' := E') (ED' := Eₖ') S K₀ p hcover K hK kF hkF
  let Q := externalPiTensorProduct δ
  let : IsSimpleModule ℂ[∀ i, M i] Q.asModule := (irreducible_iff_isSimpleModule_asModule Q).mp hδ
  let : Nontrivial Q.asModule := IsSimpleModule.nontrivial ℂ[∀ i, M i] Q.asModule
  let : Nontrivial (⨂[ℂ] i, V i) := Q.asModuleEquiv.symm.toEquiv.nontrivial
  let W := Fin (Module.finrank ℂ (⨂[ℂ] i, V i)) → ℂ
  let T : (⨂[ℂ] i, V i) ≃ₗ[ℂ] W := (Module.finBasis ℂ (⨂[ℂ] i, V i)).equivFun
  let : Nontrivial W := T.symm.toEquiv.nontrivial
  obtain ⟨σₚ, μₚ, F, R, b, ⟨a⟩, ⟨eμ⟩, hσₚ, hμₚ, hIrr, hC, hRF, hb, hFb⟩ :=
    exists_compatible_normalizedPiProduct_lifts_of_cartan_summand
      𝓘(ℝ, Eₖ) 𝓘(ℝ, Eᵦ) 𝓘(ℝ, Eₖ)
      (fun i ↦ 𝓘(ℝ, Eᵦ' i)) (fun i ↦ 𝓘(ℝ, Eₖ' i))
      i₀ iK jB hprojB hprojK hincK pK hdK.contMDiff q hc pB
      m₀ m ℓ₀ ℓ κ hκ δ r₀ r ν (fun i ↦ (d i).toLinearMap) hm hℓ hr hm' hℓ' u v hvu hδ μ hμ c T
      γ ξ s hsγ hsξ hγ₀ hξ₀ hγmul hγperiod hγgen hend hκlevel hμlevel hrot hσ
  let : IsIrreducible (μₚ.comp (MonoidHom.piMap iK)) := hIrr
  exact isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
    (E₀ := E₀) (Eᵦ := Eᵦ) (Eₖ := Eₖ) (E' := E') (Eᵦ' := Eᵦ') (Eₖ' := Eₖ')
    B₀ K₀ S hK₀ hBS p hp hcover B K M hM hB hK bF kF hBK hbF hkF
    σ₀ κ (smoothFiniteRepresentation_change_realScalars inferInstance κ hκ) σ μ σₚ a μₚ eμ
    F R b O (smoothFiniteRepresentation_change_realScalars inferInstance σₚ hσₚ)
    (smoothFiniteRepresentation_change_realScalars inferInstance μₚ hμₚ)
    hC hRF hb hFb hO hD hmult hF

end Langlands.RealCoveringGroups
