import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSphericalProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteLeviBorelNormalization

/-! # Logarithmic traces in the spherical Levi product comparison -/

noncomputable section

open Representation
open scoped ContDiff Manifold LieGroup TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local notation "Chart" E:arg => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The coordinate logarithm identities and the Borel adjoint traces
give the normalization in the spherical Levi product criterion on the
same covering multiplication. The factors use the parameters induced
by the specified Cartan maps.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_spherical_levi_product_of_logarithmic_traces
    {ι E₀ Eᵦ Eₖ A₀ G₀ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Eᵦ] [NormedSpace ℝ Eᵦ] [FiniteDimensional ℝ Eᵦ]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀]
    [ChartedSpace E₀ G₀] [LieGroup (Chart E₀) ∞ G₀]
    {E' Eᵦ' Eₖ' G A : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, NormedAddCommGroup (Eᵦ' i)] [∀ i, NormedSpace ℝ (Eᵦ' i)]
    [∀ i, FiniteDimensional ℝ (Eᵦ' i)]
    [∀ i, NormedAddCommGroup (Eₖ' i)] [∀ i, NormedSpace ℝ (Eₖ' i)]
    [∀ i, FiniteDimensional ℝ (Eₖ' i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)]
    [∀ i, FiniteDimensional ℝ (A i)]
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, T2Space (G i)] [∀ i, ChartedSpace (E' i) (G i)]
    [∀ i, LieGroup (Chart (E' i)) ∞ (G i)]
    (B₀ K₀ S : Subgroup G₀)
    [ChartedSpace Eᵦ B₀] [LieGroup (Chart Eᵦ) ∞ B₀]
    [ChartedSpace Eₖ K₀] [LieGroup (Chart Eₖ) ∞ K₀] [IsTopologicalGroup K₀]
    [CompactSpace K₀] [hS : Fact (IsOpen (S : Set G₀))]
    (hK₀ : ContMDiff (Chart Eₖ) (Chart E₀) ∞ K₀.subtype)
    (hBS : ∀ g : G₀, ∃ b : B₀, ∃ s : S, (b : G₀) * (s : G₀) = g)
    (p : (∀ i, G i) →* S) (hp : Function.Surjective p)
    (hcover : IsCoveringMap (p : (∀ i, G i) → S))
    (B K M : ∀ i, Subgroup (G i)) (hM : ∀ i, M i = B i ⊓ K i)
    [∀ i, ChartedSpace (Eᵦ' i) (B i)] [∀ i, LieGroup (Chart (Eᵦ' i)) ∞ (B i)]
    [∀ i, ChartedSpace (Eₖ' i) (K i)] [∀ i, LieGroup (Chart (Eₖ' i)) ∞ (K i)]
    [∀ i, CompactSpace (K i)] [IsTopologicalGroup (∀ i, K i)]
    (hB : (B₀.comap S.subtype).comap p = Subgroup.pi Set.univ B)
    (hK : (K₀.comap S.subtype).comap p = Subgroup.pi Set.univ K)
    (b₀ : G₀ → B₀) (k₀ : G₀ → K₀) (hBK₀ : ∀ g, (b₀ g : G₀) * (k₀ g : G₀) = g)
    (hb₀ : ContMDiff (Chart E₀) (Chart Eᵦ) ∞ b₀)
    (hk₀ : ContMDiff (Chart E₀) (Chart Eₖ) ∞ k₀)
    (bF : ∀ i, G i → B i) (kF : ∀ i, G i → K i)
    (hBK : ∀ i (g : G i), (bF i g : G i) * (kF i g : G i) = g)
    (hbF : ∀ i, ContMDiff (Chart (E' i)) (Chart (Eᵦ' i)) ∞ (bF i))
    (hkF : ∀ i, ContMDiff (Chart (E' i)) (Chart (Eₖ' i)) ∞ (kF i))
    [Finite ↥(B₀ ⊓ K₀)] [∀ i, Finite (M i)]
    (m₀ : B₀ →* ↥(B₀ ⊓ K₀)) (hm₀ : Continuous m₀)
    (hret₀ : ∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z)
    (m : ∀ i, B i →* M i) (hm : ∀ i, Continuous (m i))
    (hret : ∀ i z, m i (Subgroup.inclusion ((hM i).le.trans inf_le_left) z) = z)
    (ℓ₀ : B₀ →* Multiplicative A₀) (ℓ : ∀ i, B i →* Multiplicative (A i))
    (hℓ₀ : ContMDiff (Chart Eᵦ) (Chart A₀) ∞ (fun x ↦ (ℓ₀ x).toAdd))
    (hℓ : ∀ i, ContMDiff (Chart (Eᵦ' i)) (Chart (A i)) ∞ (fun x ↦ (ℓ i x).toAdd))
    (hℓM₀ : ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1)
    (hℓM : ∀ i, (ℓ i).comp (Subgroup.inclusion ((hM i).le.trans inf_le_left)) = 1)
    (r₀ : Finset (A₀ →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (A i →ₗ[ℝ] ℝ))
    (ν : A₀ →ₗ[ℝ] ℂ) (d : ∀ i, A i →L[ℝ] A₀) :
    let pB := factorProductSubgroupMap S B₀ p B hB
    let δ₀ := Representation.trivial ℂ ↥(B₀ ⊓ K₀) ℂ
    let δ i := Representation.trivial ℂ (M i) ℂ
    let κ := Representation.trivial ℂ K₀ ℂ
    let μ i := Representation.trivial ℂ (K i) ℂ
    let σ₀ := normalizedInducingRepresentation m₀ ℓ₀ δ₀ r₀ ν
    let σ i := normalizedInducingRepresentation (m i) (ℓ i) (δ i) (r i) (ν.comp (d i).toLinearMap)
    let P₀ := smoothFiniteCoinducedSubrepresentation (Chart E₀) K₀.subtype B₀.subtype σ₀
    let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
    let d₀ := differentiatedInducedAction (I := Chart E₀) K₀.subtype B₀.subtype σ₀
    let P i := smoothFiniteCoinducedSubrepresentation (Chart (E' i)) (K i).subtype (B i).subtype (σ i)
    let : ∀ i, AddCommGroup (P i).toSubmodule :=
      fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
    let dF i := differentiatedInducedAction (I := Chart (E' i)) (K i).subtype (B i).subtype (σ i)
    let 𝔟₀ := GroupLieAlgebra (Chart Eᵦ) B₀
    let 𝔟 i := GroupLieAlgebra (Chart (Eᵦ' i)) (B i)
    let D₀ := mfderiv (Chart Eᵦ) (Chart A₀) (fun b ↦ (ℓ₀ b).toAdd) 1
    let D i := mfderiv (Chart (Eᵦ' i)) (Chart (A i)) (fun b ↦ (ℓ i b).toAdd) 1
    (∀ i (b : B i), (ℓ₀ (pB (Pi.mulSingle i b))).toAdd = d i (ℓ i b).toAdd) →
    (∀ i, Function.Surjective (D i)) →
    (∀ X : 𝔟₀, (∑ α ∈ r₀, α) (D₀ X) = LinearMap.trace ℝ 𝔟₀ (LieAlgebra.ad ℝ 𝔟₀ X)) →
    (∀ i (X : 𝔟 i), (∑ α ∈ r i, α) (D i X) = LinearMap.trace ℝ (𝔟 i) (LieAlgebra.ad ℝ (𝔟 i) X)) →
      (IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra (Chart E₀) G₀)
        P₀.toRepresentation d₀ κ ↔
        ∀ i, IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra (Chart (E' i)) (G i))
          (P i).toRepresentation (dF i) (μ i)) := by
  intro pB δ₀ δ κ μ σ₀ σ P₀ add₀ d₀ P addF dF 𝔟₀ 𝔟 D₀ D hlog hsurj htrace htraceF
  let := add₀
  let := addF
  let hlocB := isLocalHomeomorph_factorProductSubgroupMap S B₀ p B hB hS.out hcover
  let := localHomeomorphPullbackChartedSpace (V := Eᵦ) hlocB
  let := localHomeomorphPullback_lieGroup (V := Eᵦ) pB hlocB
  obtain ⟨hdB, hprojB, hincB, _, _⟩ := covering_product_subgroup_smooth_factor_maps
    (E := E₀) (ED := Eᵦ) (E' := E') (ED' := Eᵦ') S B₀ p hcover B hB bF hbF
  have hroots := positiveRootSum_restrict_of_product_covering_logarithmic_traces
    pB hdB hprojB hincB (fun b ↦ (ℓ₀ b).toAdd) (fun i b ↦ (ℓ i b).toAdd)
    hℓ₀ hℓ d hlog r₀ r hsurj htrace htraceF
  let fB (i : ι) := pB.comp (MonoidHom.mulSingle (fun j ↦ ↥(B j)) i)
  have hfB : Pairwise fun i j ↦ ∀ x y, Commute (fB i x) (fB j y) := by
    intro i j hij x y
    exact (Pi.mulSingle_commute (f := fun k ↦ ↥(B k)) hij x y).map pB
  have hprod : MonoidHom.noncommPiCoprod fB hfB = pB := by
    apply MonoidHom.pi_ext
    intro i x
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    rfl
  have hsum (b : ∀ i, B i) : (ℓ₀ (pB b)).toAdd = ∑ i, d i (ℓ i (b i)).toAdd := by
    rw [← hprod]
    simp only [MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd, Finset.noncommProd_eq_prod,
      toAdd_prod]
    exact Finset.sum_congr rfl (fun i _ ↦ hlog i (b i))
  exact isUnitarizableDistinguishedConstituent_iff_spherical_levi_covering_product
    B₀ K₀ S hK₀ hBS p hp hcover B K M hM hB hK b₀ k₀ hBK₀ hb₀ hk₀ bF kF hBK hbF hkF
    m₀ hm₀ hret₀ m hm hret ℓ₀ ℓ hℓ₀ hℓ hℓM₀ hℓM r₀ r ν
    (fun i ↦ (d i).toLinearMap) hroots hsum

end Langlands.RealCoveringGroups
