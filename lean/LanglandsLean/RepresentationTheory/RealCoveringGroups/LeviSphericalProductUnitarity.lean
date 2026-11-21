import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSphericalProductCoefficients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType

/-! # The distinguished spherical constituent of a Levi product -/

noncomputable section

open Representation
open scoped ContDiff Manifold LieGroup TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local notation "Chart" E:arg => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- The spherical normalized series on a Levi is unitarizable precisely
when the spherical normalized series on all the factors of its covering
product are unitarizable, under the stated original Iwasawa and
logarithmic normalization hypotheses.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_spherical_levi_covering_product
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
    (ν : A₀ →ₗ[ℝ] ℂ) (d : ∀ i, A i →ₗ[ℝ] A₀)
    (hr : ∀ i x, (∑ α ∈ r₀, α) (d i x) = (∑ α ∈ r i, α) x) :
    let pB := factorProductSubgroupMap S B₀ p B hB
    let δ₀ := Representation.trivial ℂ ↥(B₀ ⊓ K₀) ℂ
    let δ i := Representation.trivial ℂ (M i) ℂ
    let κ := Representation.trivial ℂ K₀ ℂ
    let μ i := Representation.trivial ℂ (K i) ℂ
    let σ₀ := normalizedInducingRepresentation m₀ ℓ₀ δ₀ r₀ ν
    let σ i := normalizedInducingRepresentation (m i) (ℓ i) (δ i) (r i) (ν.comp (d i))
    let P₀ := smoothFiniteCoinducedSubrepresentation (Chart E₀) K₀.subtype B₀.subtype σ₀
    let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
    let d₀ := differentiatedInducedAction (I := Chart E₀) K₀.subtype B₀.subtype σ₀
    let P i := smoothFiniteCoinducedSubrepresentation (Chart (E' i)) (K i).subtype (B i).subtype (σ i)
    let : ∀ i, AddCommGroup (P i).toSubmodule :=
      fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
    let dF i := differentiatedInducedAction (I := Chart (E' i)) (K i).subtype (B i).subtype (σ i)
    (∀ b, (ℓ₀ (pB b)).toAdd = ∑ i, d i (ℓ i (b i)).toAdd) →
      (IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra (Chart E₀) G₀)
        P₀.toRepresentation d₀ κ ↔
        ∀ i, IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra (Chart (E' i)) (G i))
          (P i).toRepresentation (dF i) (μ i)) := by
  intro pB δ₀ δ κ μ σ₀ σ P₀ add₀ d₀ P addF dF hlog
  let := add₀
  let := addF
  let : IsIrreducible δ₀ := trivialComplexRepresentation_irreducible
  let : IsIrreducible κ := trivialComplexRepresentation_irreducible
  let (i : ι) : IsIrreducible (δ i) := trivialComplexRepresentation_irreducible
  have hκ : IsSmoothFiniteRepresentation (I := Chart Eₖ) inferInstance κ :=
    trivialComplexRepresentation_smooth
  have hκv := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance κ
    (LinearEquiv.refl ℂ ℂ)).mp hκ
  obtain ⟨_, _, hmult, hD⟩ := normalizedPrincipalSeries_properties_of_cartan_retraction
    B₀ K₀ (B₀ ⊓ K₀) rfl m₀ ℓ₀ hm₀ hℓ₀ hret₀ hℓM₀ b₀ k₀ hBK₀ hb₀ hk₀
    δ₀ κ hκv rfl r₀ ν
  obtain ⟨O, _, hO⟩ := exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
    B₀ K₀ (B₀ ⊓ K₀) rfl m₀ ℓ₀ hm₀ hℓ₀ hret₀ hℓM₀ b₀ k₀ hBK₀ hb₀ hk₀
    δ₀ κ hκ rfl r₀ ν
  have hF (i : ι) : HasDistinguishedJointTypeSubquotient (μ i) (P i).toRepresentation (dF i) := by
    have hμi : ∀ v : ℂ, ContMDiff (Chart (Eₖ' i)) (Chart ℂ) ∞ (fun g ↦ μ i g v) :=
      fun v ↦ contMDiff_const (c := v)
    exact (normalizedPrincipalSeries_properties_of_cartan_retraction
      (B i) (K i) (M i) (hM i) (m i) (ℓ i) (hm i) (hℓ i) (hret i) (hℓM i)
      (bF i) (kF i) (hBK i) (hbF i) (hkF i) (δ i) (μ i) hμi rfl
      (r i) (ν.comp (d i))).2.2.2
  let pK := factorProductSubgroupMap S K₀ p K hK
  let hlocB := isLocalHomeomorph_factorProductSubgroupMap S B₀ p B hB hS.out hcover
  let hlocK := isLocalHomeomorph_factorProductSubgroupMap S K₀ p K hK hS.out hcover
  let := localHomeomorphPullbackChartedSpace (V := Eᵦ) hlocB
  let := localHomeomorphPullbackChartedSpace (V := Eₖ) hlocK
  let τ : Representation ℂ (∀ i, B i) ℂ := σ₀.comp pB
  let μₚ := Representation.trivial ℂ (∀ i, K i) ℂ
  let eμ : Representation.Equiv (externalPiTensorProduct μ) μₚ :=
    externalPiTensorProduct_trivial_scalarEquiv
  obtain ⟨a, _⟩ : ∃ a : Representation.Equiv (externalPiTensorProduct σ) τ,
      a.toLinearEquiv = (PiTensorProduct.constantBaseRingEquiv ι ℂ).toLinearEquiv :=
    exists_sphericalLeviProduct_inducing_scalarEquiv (1 : B₀ →* ↥(B₀ ⊓ K₀))
      (fun i ↦ (1 : B i →* M i)) ℓ₀ ℓ r₀ r ν pB (1 : (∀ i, M i) →* ↥(B₀ ⊓ K₀))
      d (fun _ ↦ rfl) hlog hr
  have hpBs : ContMDiff (Chart Eᵦ) (Chart Eᵦ) ∞ pB :=
    (localHomeomorphPullback_isLocalDiffeomorph hlocB).contMDiff
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := Finite.instDiscreteTopology
  have hτ : IsSmoothFiniteRepresentation (I := Chart Eᵦ) inferInstance τ := by
    apply (isSmoothFiniteRepresentation_iff_contMDiff _ τ
      (LinearEquiv.refl ℂ ℂ)).mpr
    intro v
    exact (contMDiff_normalizedInducingRepresentation (Chart Eᵦ)
      m₀ ℓ₀ δ₀ r₀ ν hm₀ hℓ₀ v).comp hpBs
  have hμₚ : IsSmoothFiniteRepresentation (I := Chart Eₖ) inferInstance μₚ :=
    trivialComplexRepresentation_smooth
  let mB := MonoidHom.piMap (fun i ↦ Subgroup.inclusion ((hM i).le.trans inf_le_left))
  let mK := MonoidHom.piMap (fun i ↦ Subgroup.inclusion ((hM i).le.trans inf_le_right))
  obtain ⟨hI, hqB, _⟩ := exists_factorProductCartanMap S B₀ K₀ p B K M hM hB hK
  let q := factorProductSubgroupMap S (B₀ ⊓ K₀) p M hI
  have hq : pB.comp mB = (Subgroup.inclusion inf_le_left).comp q := hqB.symm
  have hlogM : ℓ₀.comp (pB.comp mB) = 1 := by
    rw [hq, ← MonoidHom.comp_assoc, hℓM₀]
    rfl
  have hC : τ.comp mB = μₚ.comp mK :=
    (normalizedInducingRepresentation_comp m₀ ℓ₀ δ₀ r₀ ν (pB.comp mB) hlogM).trans rfl
  let : IsIrreducible (μₚ.comp mK) := trivialComplexRepresentation_irreducible
  let b : μₚ.IntertwiningMap (κ.comp pK) := IntertwiningMap.id μₚ
  let j : τ.IntertwiningMap τ := IntertwiningMap.id τ
  exact isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
    B₀ K₀ S hK₀ hBS p hp hcover B K M hM hB hK bF kF hBK hbF hkF
    σ₀ κ hκ σ μ τ a μₚ eμ j j b O hτ hμₚ hC (fun _ ↦ rfl)
    (fun _ _ h ↦ h) rfl hO hD hmult hF

end Langlands.RealCoveringGroups
