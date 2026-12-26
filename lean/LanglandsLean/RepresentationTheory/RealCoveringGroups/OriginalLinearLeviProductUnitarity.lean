import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation84
import Mathlib.RingTheory.PiTensorProduct

/-! # The spherical product criterion on a linear Levi subgroup -/

noncomputable section

open LieAlgebra LieGroups Representation Topology
open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional

local notation "ChartV" E:arg => 𝓘(ℝ, E)
local notation "TangentV" E:arg G:arg => GroupLieAlgebra (ChartV E) G

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The original restricted pseudospherical constituent has the same unitarity
criterion as the spherical constituents of a prescribed covering product of the
identity component. The Borel logarithms are compared along its coordinate maps.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_linearLevi_of_fixed_product
    {ι G LeviModel LeviBorelModel LeviCompactModel V : Type} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup LeviModel] [NormedSpace ℝ LeviModel] [CompleteSpace LeviModel] [FiniteDimensional ℝ LeviModel]
    [NormedAddCommGroup LeviBorelModel] [NormedSpace ℝ LeviBorelModel] [FiniteDimensional ℝ LeviBorelModel]
    [CompleteSpace LeviBorelModel]
    [NormedAddCommGroup LeviCompactModel] [NormedSpace ℝ LeviCompactModel] [FiniteDimensional ℝ LeviCompactModel]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B K L : Subgroup G) [ChartedSpace LeviModel L] [LieGroup (ChartV LeviModel) ∞ L]
    [Finite ↥(B ⊓ K)] (hsq : ∀ x : ↥(B ⊓ K), x ^ 2 = 1)
    (κ : Representation ℂ K ℂ)
    (hκ : ∀ x : (Subgroup.connectedComponentOfOne G).comap K.subtype, κ (x : K) = 1)
    {E_F J_F W_F H_F A_F : ι → Type}
    [∀ i, NormedAddCommGroup (E_F i)] [∀ i, NormedSpace ℝ (E_F i)]
    [∀ i, CompleteSpace (E_F i)] [∀ i, FiniteDimensional ℝ (E_F i)]
    [∀ i, NormedAddCommGroup (J_F i)] [∀ i, NormedSpace ℝ (J_F i)] [∀ i, FiniteDimensional ℝ (J_F i)]
    [∀ i, CompleteSpace (J_F i)]
    [∀ i, NormedAddCommGroup (W_F i)] [∀ i, NormedSpace ℝ (W_F i)] [∀ i, FiniteDimensional ℝ (W_F i)]
    [∀ i, NormedAddCommGroup (A_F i)] [∀ i, NormedSpace ℝ (A_F i)] [∀ i, FiniteDimensional ℝ (A_F i)]
    [∀ i, Group (H_F i)] [∀ i, TopologicalSpace (H_F i)] [∀ i, IsTopologicalGroup (H_F i)]
    [∀ i, ChartedSpace (E_F i) (H_F i)] [∀ i, LieGroup (ChartV (E_F i)) ∞ (H_F i)]
    [∀ i, T2Space (H_F i)]
    (B_F K_F : ∀ i, Subgroup (H_F i))
    [∀ i, ChartedSpace (J_F i) (B_F i)] [∀ i, LieGroup (ChartV (J_F i)) ∞ (B_F i)]
    [∀ i, ChartedSpace (W_F i) (K_F i)] [∀ i, LieGroup (ChartV (W_F i)) ∞ (K_F i)]
    [∀ i, CompactSpace (K_F i)] [∀ i, Finite ↥(B_F i ⊓ K_F i)]
    [∀ i, DiscreteTopology ↥(B_F i ⊓ K_F i)]
    (m_F : ∀ i, B_F i →* ↥(B_F i ⊓ K_F i)) [∀ i, ConnectedSpace (m_F i).ker]
    (hm_F : ∀ i, Continuous (m_F i))
    (hret_F : ∀ i (z : ↥(B_F i ⊓ K_F i)), m_F i (Subgroup.inclusion inf_le_left z) = z)
    (b_F : ∀ i, H_F i → B_F i) (k_F : ∀ i, H_F i → K_F i)
    (hb_F : ∀ i, ContMDiff (ChartV (E_F i)) (ChartV (J_F i)) ∞ (b_F i))
    (hk_F : ∀ i, ContMDiff (ChartV (E_F i)) (ChartV (W_F i)) ∞ (k_F i))
    (hfactorization : ∀ i (x : H_F i), (b_F i x : H_F i) * (k_F i x : H_F i) = x)
    (ℓ_F : ∀ i, B_F i →* Multiplicative (A_F i))
    (hℓ_F : ∀ i, ContMDiff (ChartV (J_F i)) (ChartV (A_F i)) ∞ (fun x ↦ (ℓ_F i x).toAdd))
    (hCartanLog : ∀ i, (ℓ_F i).comp
      (Subgroup.inclusion (show B_F i ⊓ K_F i ≤ B_F i from inf_le_left)) = 1)
    (r_F : ∀ i, Finset (A_F i →ₗ[ℝ] ℝ)) (c_F : ∀ i, A_F i →L[ℝ] V) :
    let BL := B.comap L.subtype
    let KL := K.comap L.subtype
    let L₀ := Subgroup.connectedComponentOfOne L
    let D i := mfderiv (ChartV (J_F i)) (ChartV (A_F i)) (fun x ↦ (ℓ_F i x).toAdd) 1
    ∀ [Fact (IsOpen (L₀ : Set L))] (q : (∀ i, H_F i) →* L₀),
    Function.Surjective q → IsCoveringMap (q : (∀ i, H_F i) → L₀) →
    ∀ (hqB : (BL.comap L₀.subtype).comap q = Subgroup.pi Set.univ B_F),
    (KL.comap L₀.subtype).comap q = Subgroup.pi Set.univ K_F →
    (∀ i, Function.Surjective (D i)) →
    (∀ i (X : TangentV (J_F i) (B_F i)), (∑ α ∈ r_F i, α) (D i X) =
      LinearMap.trace ℝ (TangentV (J_F i) (B_F i)) (LieAlgebra.ad ℝ (TangentV (J_F i) (B_F i)) X)) →
    ∀ [ChartedSpace LeviBorelModel BL] [LieGroup (ChartV LeviBorelModel) ∞ BL]
      [ChartedSpace LeviCompactModel KL] [LieGroup (ChartV LeviCompactModel) ∞ KL] [CompactSpace KL] [Finite ↥(BL ⊓ KL)],
    (∀ l : L, ∃ b : BL, ∃ s : L₀, (b : L) * (s : L) = l) →
    ∀ (m_L : BL →* ↥(BL ⊓ KL)) [SimplyConnectedSpace m_L.ker]
      [LocallyPathConnectedSpace m_L.ker],
    Continuous m_L → (∀ z, m_L (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (ℓ₀ : BL →* Multiplicative V),
    ContMDiff (ChartV LeviBorelModel) (ChartV V) ∞ (fun x ↦ (ℓ₀ x).toAdd) →
    ℓ₀.comp (Subgroup.inclusion (show BL ⊓ KL ≤ BL from inf_le_left)) = 1 →
    (∀ i (x : B_F i), (ℓ₀ (factorProductSubgroupMap L₀ BL q B_F hqB (Pi.mulSingle i x))).toAdd =
      c_F i (ℓ_F i x).toAdd) →
    ∀ (b_L : L → BL) (k_L : L → KL),
    ContMDiff (ChartV LeviModel) (ChartV LeviBorelModel) ∞ b_L → ContMDiff (ChartV LeviModel) (ChartV LeviCompactModel) ∞ k_L →
    (∀ l, (b_L l : L) * (k_L l : L) = l) →
    ∀ (roots₀ : Finset (V →ₗ[ℝ] ℝ)),
    (∀ X : TangentV LeviBorelModel BL, (∑ α ∈ roots₀, α)
      (mfderiv (ChartV LeviBorelModel) (ChartV V) (fun y ↦ (ℓ₀ y).toAdd) 1 X) =
      LinearMap.trace ℝ (TangentV LeviBorelModel BL) (LieAlgebra.ad ℝ (TangentV LeviBorelModel BL) X)) →
    ∀ (νV : V →ₗ[ℝ] ℂ),
      let κ₀ := κ.comp (L.subtype.subgroupComap K)
      let δ₀ := κ₀.comp (Subgroup.inclusion (show BL ⊓ KL ≤ KL from inf_le_right))
      normalizedPrincipalSeriesUnitarizable (F := LeviModel) BL KL m_L ℓ₀ δ₀ roots₀ νV κ₀ ↔
        ∀ i, SphericalPrincipalSeriesUnitarizable (F := E_F i) (B_F i) (K_F i)
          (m_F i) (ℓ_F i) (r_F i) (νV.comp (c_F i).toLinearMap) := by
  intro BL KL L₀ D _ q hqs hqcover hqB hqK hsurj_F htrace_F
    _ _ _ _ _ _ hBS m_L _ _ hm_L hret_L ℓ₀ hlogSmooth hlogTrivial hlog_F b_L k_L hb_L hk_L hBK_L roots₀ htrace₀ νV κ₀ δ₀
  let : DiscreteTopology ↥(BL ⊓ KL) := Finite.instDiscreteTopology
  let p_B := factorProductSubgroupMap L₀ BL q B_F hqB
  let δ i := Representation.trivial ℂ ↥(B_F i ⊓ K_F i) ℂ
  let μ i := Representation.trivial ℂ (K_F i) ℂ
  let P i := normalizedPrincipalSeries (ChartV (E_F i)) (B_F i) (K_F i)
    (m_F i) (ℓ_F i) (δ i) (r_F i) (νV.comp (c_F i).toLinearMap)
  let : ∀ i, AddCommGroup (P i).toSubmodule :=
    fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
  have hKi : ContMDiff (ChartV LeviCompactModel) (ChartV LeviModel) ∞ KL.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom KL.subtype continuous_subtype_val
  let hOpen := (inferInstance : Fact (IsOpen (L₀ : Set L))).out
  let hlocB := isLocalHomeomorph_factorProductSubgroupMap L₀ BL q B_F hqB hOpen hqcover
  let := localHomeomorphPullbackChartedSpace (V := LeviBorelModel) hlocB
  let := localHomeomorphPullback_lieGroup (V := LeviBorelModel) p_B hlocB
  obtain ⟨hdB, hprojB, hincB, _, _⟩ := covering_product_subgroup_smooth_factor_maps
    (E := LeviModel) (ED := LeviBorelModel) (E' := E_F) (ED' := J_F) L₀ BL q hqcover B_F hqB b_F hb_F
  have hroots := positiveRootSum_restrict_of_product_covering_logarithmic_traces
    p_B hdB hprojB hincB (fun b ↦ (ℓ₀ b).toAdd) (fun i b ↦ (ℓ_F i b).toAdd)
    hlogSmooth hℓ_F c_F hlog_F roots₀ r_F hsurj_F htrace₀ htrace_F
  have hsum (b : ∀ i, B_F i) : (ℓ₀ (p_B b)).toAdd = ∑ i, c_F i (ℓ_F i (b i)).toAdd :=
    (vectorCharacter_pi_toAdd (ℓ₀.comp p_B) b).trans
      (Finset.sum_congr rfl fun i _ ↦ hlog_F i (b i))
  have hχ := linearLevi_sphericalRestriction_and_complementarySeries_eq
    B K L hsq κ hκ hBS m_L hm_L hret_L ℓ₀ hlogSmooth b_L k_L hb_L hk_L hBK_L roots₀
  refine ((Set.ext_iff.mp hχ.2) νV).trans ?_
  let M i := B_F i ⊓ K_F i
  have hM (i : ι) : M i = B_F i ⊓ K_F i := rfl
  let dF₀ i := (c_F i).toLinearMap
  let δs := Representation.trivial ℂ ↥(BL ⊓ KL) ℂ
  let κs := Representation.trivial ℂ KL ℂ
  let σ₀ := normalizedInducingRepresentation m_L ℓ₀ δs roots₀ νV
  let σ i := normalizedInducingRepresentation (m_F i) (ℓ_F i) (δ i) (r_F i) (νV.comp (dF₀ i))
  let dF i := normalizedPrincipalSeriesLieAction (ChartV (E_F i)) (B_F i) (K_F i)
    (m_F i) (ℓ_F i) (δ i) (r_F i) (νV.comp (dF₀ i))
  let : IsIrreducible δs := trivialComplexRepresentation_irreducible
  let : IsIrreducible κs := trivialComplexRepresentation_irreducible
  let (i : ι) : IsIrreducible (δ i) := trivialComplexRepresentation_irreducible
  have hκs : IsSmoothFiniteRepresentation (I := ChartV LeviCompactModel) inferInstance κs :=
    trivialComplexRepresentation_smooth
  obtain ⟨_, _, hmult, hDs⟩ := normalizedPrincipalSeries_properties_of_cartan_retraction
    BL KL (BL ⊓ KL) rfl m_L ℓ₀ hm_L hlogSmooth hret_L hlogTrivial b_L k_L hBK_L hb_L hk_L
    δs κs (fun v ↦ contMDiff_const (c := v)) rfl roots₀ νV
  obtain ⟨O, _, hO⟩ := exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
    BL KL (BL ⊓ KL) rfl m_L ℓ₀ hm_L hlogSmooth hret_L hlogTrivial b_L k_L hBK_L hb_L hk_L
    δs κs hκs rfl roots₀ νV
  have hF (i : ι) : HasDistinguishedJointTypeSubquotient (μ i) (P i).toRepresentation (dF i) := by
    have hμi : ∀ v : ℂ, ContMDiff (ChartV (W_F i)) (ChartV ℂ) ∞ (fun g ↦ μ i g v) :=
      fun v ↦ contMDiff_const (c := v)
    exact (normalizedPrincipalSeries_properties_of_cartan_retraction
      (B_F i) (K_F i) (M i) (hM i) (m_F i) (ℓ_F i) (hm_F i) (hℓ_F i) (hret_F i) (hCartanLog i)
      (b_F i) (k_F i) (hfactorization i) (hb_F i) (hk_F i) (δ i) (μ i) hμi rfl
      (r_F i) (νV.comp (dF₀ i))).2.2.2
  let hlocK := isLocalHomeomorph_factorProductSubgroupMap L₀ KL q K_F hqK hOpen hqcover
  let := localHomeomorphPullbackChartedSpace (V := LeviCompactModel) hlocK
  let τ : Representation ℂ (∀ i, B_F i) ℂ := σ₀.comp p_B
  let μₚ := Representation.trivial ℂ (∀ i, K_F i) ℂ
  let scalarTensor := (PiTensorProduct.constantBaseRingEquiv ι ℂ).toLinearEquiv
  let scalarEquiv {G : ι → Type} [∀ i, Group (G i)] :
      Representation.Equiv
        (externalPiTensorProduct (fun i ↦ Representation.trivial ℂ (G i) ℂ))
        (Representation.trivial ℂ (∀ i, G i) ℂ) :=
    Representation.Equiv.mk scalarTensor (fun g ↦ by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      change scalarTensor (PiTensorProduct.map (fun i ↦ Representation.trivial ℂ (G i) ℂ (g i))
        (PiTensorProduct.tprod ℂ x)) = scalarTensor (PiTensorProduct.tprod ℂ x)
      rw [PiTensorProduct.map_tprod]
      rfl)
  let eμ : Representation.Equiv (externalPiTensorProduct μ) μₚ := scalarEquiv
  let q₁ : (∀ i, M i) →* ↥(BL ⊓ KL) := 1
  let eδ : Representation.Equiv (externalPiTensorProduct δ) (δs.comp q₁) := scalarEquiv
  obtain ⟨u, _, hu, _, _⟩ := exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
    (1 : BL →* ↥(BL ⊓ KL)) (fun i ↦ (1 : B_F i →* M i)) ℓ₀ ℓ_F δs δ roots₀ r_F νV p_B
    q₁ dF₀ (fun _ ↦ rfl) hsum hroots eδ.toIntertwiningMap eδ.symm.toIntertwiningMap eδ.symm_apply_apply
  let a : Representation.Equiv (externalPiTensorProduct σ) τ :=
    Representation.Equiv.mk scalarTensor (fun g ↦ by
      change eδ.toIntertwiningMap.toLinearMap.comp (externalPiTensorProduct σ g) =
        (τ g).comp eδ.toIntertwiningMap.toLinearMap
      rw [← hu]
      exact u.isIntertwining' g)
  have hpBs : ContMDiff (ChartV LeviBorelModel) (ChartV LeviBorelModel) ∞ p_B :=
    (localHomeomorphPullback_isLocalDiffeomorph hlocB).contMDiff
  have hτs : IsSmoothFiniteRepresentation (I := ChartV LeviBorelModel) inferInstance τ := by
    apply (isSmoothFiniteRepresentation_iff_contMDiff _ τ
      (LinearEquiv.refl ℂ ℂ)).mpr
    intro v
    exact (contMDiff_normalizedInducingRepresentation (ChartV LeviBorelModel)
      m_L ℓ₀ δs roots₀ νV hm_L hlogSmooth v).comp hpBs
  have hμₚ : IsSmoothFiniteRepresentation (I := ChartV LeviCompactModel) inferInstance μₚ :=
    trivialComplexRepresentation_smooth
  let mB := MonoidHom.piMap (fun i ↦ Subgroup.inclusion ((hM i).le.trans inf_le_left))
  let mK := MonoidHom.piMap (fun i ↦ Subgroup.inclusion ((hM i).le.trans inf_le_right))
  obtain ⟨hI, hCartanB, _⟩ := exists_factorProductCartanMap L₀ BL KL q B_F K_F M hM hqB hqK
  let qCartan := factorProductSubgroupMap L₀ (BL ⊓ KL) q M hI
  have hCartanMap : p_B.comp mB = (Subgroup.inclusion inf_le_left).comp qCartan := hCartanB.symm
  have hlogM : ℓ₀.comp (p_B.comp mB) = 1 := by
    rw [hCartanMap, ← MonoidHom.comp_assoc, hlogTrivial]
    rfl
  have hC : τ.comp mB = μₚ.comp mK :=
    (normalizedInducingRepresentation_comp m_L ℓ₀ δs roots₀ νV (p_B.comp mB) hlogM).trans rfl
  let : IsIrreducible (μₚ.comp mK) := trivialComplexRepresentation_irreducible
  exact isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
    BL KL L₀ hKi hBS q hqs hqcover B_F K_F M hM hqB hqK b_F k_F hfactorization hb_F hk_F
    σ₀ κs hκs σ μ τ a μₚ eμ (IntertwiningMap.id τ) (IntertwiningMap.id τ)
    (IntertwiningMap.id μₚ) O hτs hμₚ hC (fun _ ↦ rfl) (fun _ _ h ↦ h) rfl hO hDs hmult hF

end Langlands.RealCoveringGroups
