import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCompactExtensionUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCartanSelection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport

/-! # Unitarizability from the chosen Cartan tensor of the Levi product -/

noncomputable section

open Representation
open scoped ContDiff Manifold LieGroup TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance {M : Type*} [Group M] (V : FDRep ℂ M) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance {M : Type*} [Group M] (V : FDRep ℂ M) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

local instance {M : Type*} [Group M] (V : FDRep ℂ M) : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Fin (Module.finrank ℂ V) → ℂ)
    (Module.finBasis ℂ V).equivFun.toAddMonoidHom (Module.finBasis ℂ V).equivFun.injective

local instance {M : Type*} [Group M] (V : FDRep ℂ M) : NormedSpace ℂ V :=
  NormedSpace.induced ℂ V (Fin (Module.finrank ℂ V) → ℂ)
    (Module.finBasis ℂ V).equivFun.toLinearMap

local instance {M : Type*} [Group M] (V : FDRep ℂ M) : NormedSpace ℝ V :=
  NormedSpace.induced ℝ V (Fin (Module.finrank ℂ V) → ℂ)
    ((Module.finBasis ℂ V).equivFun.toLinearMap.restrictScalars ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The Cartan tensor is selected on the original Levi multiplication map.
If each selected irreducible coefficient admits a compact extension and
the stated comparison of its distinguished constituent, the original
normalized Levi constituent is unitarizable precisely when all the
factor predicates hold. The Cartan embeddings and half-turn conditions
are derived from the same signed rotation comparison as the product
criterion.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem leviProduct_unitarizable_iff_of_factor_comparisons
    {ι E₀ Eᵦ Eₖ G₀ U₀ L J : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Eᵦ] [NormedSpace ℝ Eᵦ] [FiniteDimensional ℝ Eᵦ]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace E₀ G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
    [NormedAddCommGroup U₀] [NormedSpace ℂ U₀] [NormedSpace ℝ U₀]
    [IsScalarTower ℝ ℂ U₀] [Module.Finite ℂ U₀]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {E' Eᵦ' Eₖ' G L' A : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, NormedAddCommGroup (Eᵦ' i)] [∀ i, NormedSpace ℝ (Eᵦ' i)]
    [∀ i, FiniteDimensional ℝ (Eᵦ' i)]
    [∀ i, NormedAddCommGroup (Eₖ' i)] [∀ i, NormedSpace ℝ (Eₖ' i)]
    [∀ i, FiniteDimensional ℝ (Eₖ' i)]
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    [∀ i, ChartedSpace (E' i) (G i)] [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (G i)]
    [∀ i, NormedAddCommGroup (L' i)] [∀ i, NormedSpace ℝ (L' i)]
    [∀ i, FiniteDimensional ℝ (L' i)]
    (B₀ K₀ S : Subgroup G₀)
    [ChartedSpace Eᵦ B₀] [LieGroup 𝓘(ℝ, Eᵦ) ∞ B₀]
    [ChartedSpace Eₖ K₀] [LieGroup 𝓘(ℝ, Eₖ) ∞ K₀] [IsTopologicalGroup K₀]
    [T2Space K₀] [CompactSpace K₀] [Fact (IsOpen (S : Set G₀))]
    (hK₀ : ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, E₀) ∞ K₀.subtype)
    (hBS : ∀ g : G₀, ∃ b : B₀, ∃ s : S, (b : G₀) * (s : G₀) = g)
    (b₀ : G₀ → B₀) (k₀ : G₀ → K₀)
    (hBK₀ : ∀ g : G₀, (b₀ g : G₀) * (k₀ g : G₀) = g)
    (hb₀ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, Eᵦ) ∞ b₀)
    (hk₀ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, Eₖ) ∞ k₀)
    (p : (∀ i, G i) →* S) (hp : Function.Surjective p)
    (hcover : IsCoveringMap (p : (∀ i, G i) → S))
    (B K : ∀ i, Subgroup (G i)) [∀ i, Finite ↥(B i ⊓ K i)]
    [∀ i, ChartedSpace (Eᵦ' i) (B i)] [∀ i, LieGroup 𝓘(ℝ, Eᵦ' i) ∞ (B i)]
    [∀ i, ChartedSpace (Eₖ' i) (K i)] [∀ i, LieGroup 𝓘(ℝ, Eₖ' i) ∞ (K i)]
    [IsTopologicalGroup (∀ i, K i)] [T2Space (∀ i, K i)] [∀ i, CompactSpace (K i)]
    (hB : (B₀.comap S.subtype).comap p = Subgroup.pi Set.univ B)
    (hK : (K₀.comap S.subtype).comap p = Subgroup.pi Set.univ K)
    (bF : ∀ i, G i → B i) (kF : ∀ i, G i → K i)
    (hBK : ∀ i (g : G i), (bF i g : G i) * (kF i g : G i) = g)
    (hbF : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eᵦ' i) ∞ (bF i))
    (hkF : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eₖ' i) ∞ (kF i))
    [Finite ↥(B₀ ⊓ K₀)]
    (m₀ : B₀ →* ↥(B₀ ⊓ K₀)) (hm₀ : Continuous m₀)
    (hret₀ : ∀ x, m₀ (Subgroup.inclusion inf_le_left x) = x)
    (m : ∀ i, B i →* ↥(B i ⊓ K i)) [∀ i, ConnectedSpace (m i).ker] (hm : ∀ i, Continuous (m i))
    (ℓ₀ : B₀ →* Multiplicative L) (ℓ : ∀ i, B i →* Multiplicative (L' i))
    (hℓ₀ : ContMDiff 𝓘(ℝ, Eᵦ) 𝓘(ℝ, L) ∞ (fun b ↦ (ℓ₀ b).toAdd))
    (hℓF : ∀ i, ContMDiff 𝓘(ℝ, Eᵦ' i) 𝓘(ℝ, L' i) ∞ (fun b ↦ (ℓ i b).toAdd))
    (r₀ : Finset (L →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (L' i →ₗ[ℝ] ℝ))
    (ν : L →ₗ[ℝ] ℂ) (d : ∀ i, L' i →L[ℝ] L)
    (κ : Representation ℂ K₀ U₀) [IsIrreducible κ]
    (hκ : letI := complexModuleReal U₀; letI := complexModuleScalarTower U₀
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance κ)
    (γ : ∀ i, A i → ℝ → K i) (ξ : J → ℝ → K₀)
    (hsγ : ∀ i x, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ' i) ∞ (γ i x))
    (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ) ∞ (ξ j))
    (hγ₀ : ∀ i x, γ i x 0 = 1) (hξ₀ : ∀ j, ξ j 0 = 1)
    (hγmul : ∀ i x t z, γ i x (t + z) = γ i x t * γ i x z)
    (hγperiod : ∀ i x, γ i x (4 * Real.pi) = 1)
    (hγgen : ∀ i, Subgroup.closure (Set.range fun z : A i × ℝ ↦ γ i z.1 z.2) = ⊤)
    (hξneg : ∀ j t, ξ j (-t) = (ξ j t)⁻¹)
    (hκlevel : letI := complexModuleReal U₀; letI := complexModuleScalarTower U₀
      HasRepresentationLevelAtMost inferInstance κ hκ
        (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ)) (ξ j) (hξ₀ j)) (1 / 2))
    (hκend : ∀ j, ¬ Module.End.HasEigenvalue (κ (ξ j Real.pi)) (-1))
    (endF : ∀ i, A i → ↥(B i ⊓ K i)) (FactorUnitary : ι → Prop) :
    let M (i : ι) := B i ⊓ K i
    let jB (i : ι) : M i →* B i := Subgroup.inclusion inf_le_left
    let iK (i : ι) : M i →* K i := Subgroup.inclusion inf_le_right
    let i₀ : ↥(B₀ ⊓ K₀) →* K₀ := Subgroup.inclusion inf_le_right
    let pB := factorProductSubgroupMap S B₀ p B hB
    let pK := factorProductSubgroupMap S K₀ p K hK
    let hI := (exists_factorProductCartanMap S B₀ K₀ p B K M (fun _ ↦ rfl) hB hK).choose
    let q := factorProductSubgroupMap S (B₀ ⊓ K₀) p M hI
    let qi (i : ι) := q.comp (MonoidHom.mulSingle (fun j ↦ ↥(M j)) i)
    let ρ := κ.comp i₀
    let P₀ := normalizedPrincipalSeries 𝓘(ℝ, E₀) B₀ K₀ m₀ ℓ₀ ρ r₀ ν
    let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
    let d₀ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E₀) B₀ K₀ m₀ ℓ₀ ρ r₀ ν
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
    (∀ i x, iK i (endF i x) = γ i x Real.pi) →
    (∀ i (x : A i), ∃ j : J,
      (∀ t, pK (Pi.mulSingle i (γ i x t)) = ξ j t) ∨
      (∀ t, pK (Pi.mulSingle i (γ i x t)) = ξ j (-t))) →
    ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 →
    IsIrreducible ρ →
    (∀ (i : ι) (τ : FDRep ℂ (M i)), IsIrreducible τ.ρ →
      (∃ e : IntertwiningMap τ.ρ (ρ.comp (qi i)), Function.Injective e) →
      (∀ a, ¬ Module.End.HasEigenvalue (τ.ρ (endF i a)) (-1)) →
      (∀ z : M i, ρ (qi i z) = -1 → τ.ρ z = -1) →
      (Subgroup.closure (Set.range (endF i)) = ⊤ → (∀ a, endF i a ^ 2 = 1) →
        ∀ x, (ρ.comp (qi i)) x = 1) →
      ∃ (μ : Representation ℂ (K i) τ)
        (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ' i)) inferInstance μ),
        μ.comp (iK i) = τ.ρ ∧
        HasRepresentationLevelAtMost inferInstance μ hμ
          (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ' i)) (γ i a) (hγ₀ i a)) (1 / 2) ∧
        let η := ν.comp (d i).toLinearMap
        let P := normalizedPrincipalSeries 𝓘(ℝ, E' i) (B i) (K i) (m i) (ℓ i) τ.ρ (r i) η
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E' i)
          (B i) (K i) (m i) (ℓ i) τ.ρ (r i) η
        (IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔ FactorUnitary i)) →
    (IsUnitarizableDistinguishedConstituent P₀.toRepresentation d₀ κ ↔ ∀ i, FactorUnitary i) := by
  intro M jB iK i₀ pB pK hI q qi ρ P₀ add₀ d₀ 𝔟₀ 𝔟 D₀ D
    hlogF hsurj htrace htraceF hm' hℓ' hend hmatch hℓM hκCartan hExt
  let := add₀
  let : Nontrivial κ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K₀) κ.asModule
  let : Nontrivial U₀ := κ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨s, hrot, hhalf⟩ :=
    exists_factorProduct_rotationIndices_and_halfTurns S K₀ p K hK γ ξ hξneg hmatch
  have hhalf' (i : ι) (a : A i) : ∃ j : J,
      pK (Pi.mulSingle i (iK i (endF i a))) = ξ j Real.pi ∨
      pK (Pi.mulSingle i (iK i (endF i a))) = (ξ j Real.pi)⁻¹ := by
    refine ⟨s ⟨i, a⟩, ?_⟩
    rw [hend]
    exact hhalf i a
  obtain ⟨δ, hδ, hemb, hspec, hsign, htriv, hπ, u, v, hvu⟩ :=
    exists_selectedCartanTensor_of_levi_product S B₀ K₀ p B K hB hK κ endF
      (fun j ↦ ξ j Real.pi) hκend hhalf'
  choose μ hμ hres hlevel hFactor using fun i ↦
    hExt i (δ i) (hδ i) (hemb i) (hspec i) (hsign i) (htriv i)
  have hU := isUnitarizableDistinguishedConstituent_iff_of_levi_compact_extensions
    (V := fun i ↦ δ i) B₀ K₀ S hK₀ hBS b₀ k₀ hBK₀ hb₀ hk₀
    p hp hcover B K M (fun _ ↦ rfl) hB hK bF kF hBK hbF hkF
    m₀ hm₀ hret₀ m hm ℓ₀ ℓ hℓ₀ hℓF r₀ r ν d κ hκ (fun i ↦ (δ i).ρ) μ hμ
    γ ξ s hsγ hsξ hγ₀ hξ₀ hγmul hγperiod hγgen hκlevel hlevel
    hlogF hsurj htrace htraceF hm' hℓ' (fun i a ↦ ⟨endF i a, hend i a⟩)
    hrot hℓM hκCartan hδ hπ u v hres hvu
  exact hU.trans ⟨fun h i ↦ (hFactor i).mp (h i), fun h i ↦ (hFactor i).mpr (h i)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- On the Levi covering product with its central coordinate, the chosen
Cartan tensor gives the imaginary central-parameter condition and the
unitarizability tests of the specified full simple factors. The full
factor tests use their given compact types, Borel logarithms, and the same
restricted parameters as the product coordinates. The simple coordinate
comparisons are supplied on the selected Cartan coefficients.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem leviProduct_unitarizable_iff_splitCenter_and_full_factors
    {ι E₀ Eᵦ Eₖ G₀ U₀ L J : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Eᵦ] [NormedSpace ℝ Eᵦ] [FiniteDimensional ℝ Eᵦ]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace E₀ G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
    [NormedAddCommGroup U₀] [NormedSpace ℂ U₀] [NormedSpace ℝ U₀]
    [IsScalarTower ℝ ℂ U₀] [Module.Finite ℂ U₀]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {E' Eᵦ' Eₖ' G L' A : Option ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, NormedAddCommGroup (Eᵦ' i)] [∀ i, NormedSpace ℝ (Eᵦ' i)]
    [∀ i, FiniteDimensional ℝ (Eᵦ' i)]
    [∀ i, NormedAddCommGroup (Eₖ' i)] [∀ i, NormedSpace ℝ (Eₖ' i)]
    [∀ i, FiniteDimensional ℝ (Eₖ' i)]
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    [∀ i, ChartedSpace (E' i) (G i)] [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (G i)]
    [∀ i, NormedAddCommGroup (L' i)] [∀ i, NormedSpace ℝ (L' i)]
    [∀ i, FiniteDimensional ℝ (L' i)]
    (B₀ K₀ S : Subgroup G₀)
    [ChartedSpace Eᵦ B₀] [LieGroup 𝓘(ℝ, Eᵦ) ∞ B₀]
    [ChartedSpace Eₖ K₀] [LieGroup 𝓘(ℝ, Eₖ) ∞ K₀] [IsTopologicalGroup K₀]
    [T2Space K₀] [CompactSpace K₀] [Fact (IsOpen (S : Set G₀))]
    (hK₀ : ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, E₀) ∞ K₀.subtype)
    (hBS : ∀ g : G₀, ∃ b : B₀, ∃ s : S, (b : G₀) * (s : G₀) = g)
    (b₀ : G₀ → B₀) (k₀ : G₀ → K₀)
    (hBK₀ : ∀ g : G₀, (b₀ g : G₀) * (k₀ g : G₀) = g)
    (hb₀ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, Eᵦ) ∞ b₀)
    (hk₀ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, Eₖ) ∞ k₀)
    (p : (∀ i : Option ι, G i) →* S) (hp : Function.Surjective p)
    (hcover : IsCoveringMap (p : (∀ i : Option ι, G i) → S))
    (B K : ∀ i, Subgroup (G i)) [∀ i, Finite ↥(B i ⊓ K i)]
    [∀ i, ChartedSpace (Eᵦ' i) (B i)] [∀ i, LieGroup 𝓘(ℝ, Eᵦ' i) ∞ (B i)]
    [∀ i, ChartedSpace (Eₖ' i) (K i)] [∀ i, LieGroup 𝓘(ℝ, Eₖ' i) ∞ (K i)]
    [IsTopologicalGroup (∀ i : Option ι, K i)] [T2Space (∀ i : Option ι, K i)] [∀ i, CompactSpace (K i)]
    (hB : (B₀.comap S.subtype).comap p = Subgroup.pi Set.univ B)
    (hK : (K₀.comap S.subtype).comap p = Subgroup.pi Set.univ K)
    (bF : ∀ i, G i → B i) (kF : ∀ i, G i → K i)
    (hBK : ∀ i (g : G i), (bF i g : G i) * (kF i g : G i) = g)
    (hbF : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eᵦ' i) ∞ (bF i))
    (hkF : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eₖ' i) ∞ (kF i))
    [Finite ↥(B₀ ⊓ K₀)]
    (m₀ : B₀ →* ↥(B₀ ⊓ K₀)) (hm₀ : Continuous m₀)
    (hret₀ : ∀ x, m₀ (Subgroup.inclusion inf_le_left x) = x)
    (m : ∀ i, B i →* ↥(B i ⊓ K i)) [∀ i, ConnectedSpace (m i).ker] (hm : ∀ i, Continuous (m i))
    (ℓ₀ : B₀ →* Multiplicative L) (ℓ : ∀ i, B i →* Multiplicative (L' i))
    (hℓ₀ : ContMDiff 𝓘(ℝ, Eᵦ) 𝓘(ℝ, L) ∞ (fun b ↦ (ℓ₀ b).toAdd))
    (hℓF : ∀ i, ContMDiff 𝓘(ℝ, Eᵦ' i) 𝓘(ℝ, L' i) ∞ (fun b ↦ (ℓ i b).toAdd))
    (r₀ : Finset (L →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (L' i →ₗ[ℝ] ℝ))
    (ν : L →ₗ[ℝ] ℂ) (d : ∀ i, L' i →L[ℝ] L)
    (κ : Representation ℂ K₀ U₀) [IsIrreducible κ]
    (hκ : letI := complexModuleReal U₀; letI := complexModuleScalarTower U₀
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance κ)
    (γ : ∀ i, A i → ℝ → K i) (ξ : J → ℝ → K₀)
    (hsγ : ∀ i x, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ' i) ∞ (γ i x))
    (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ) ∞ (ξ j))
    (hγ₀ : ∀ i x, γ i x 0 = 1) (hξ₀ : ∀ j, ξ j 0 = 1)
    (hγmul : ∀ i x t z, γ i x (t + z) = γ i x t * γ i x z)
    (hγperiod : ∀ i x, γ i x (4 * Real.pi) = 1)
    (hγgen : ∀ i, Subgroup.closure (Set.range fun z : A i × ℝ ↦ γ i z.1 z.2) = ⊤)
    (hξneg : ∀ j t, ξ j (-t) = (ξ j t)⁻¹)
    (hκlevel : letI := complexModuleReal U₀; letI := complexModuleScalarTower U₀
      HasRepresentationLevelAtMost inferInstance κ hκ
        (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ)) (ξ j) (hξ₀ j)) (1 / 2))
    (hκend : ∀ j, ¬ Module.End.HasEigenvalue (κ (ξ j Real.pi)) (-1))
    (endF : ∀ i, A i → ↥(B i ⊓ K i))
    (hBZ : B none = ⊤) (hKZ : K none = ⊥) (hrZ : r none = ∅)
    (Z : Submodule ℝ L) (hdZ : (d none).toLinearMap.range = Z)
    {E_H H V_H U_H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, NormedAddCommGroup (E_H i)] [∀ i, NormedSpace ℝ (E_H i)]
    [∀ i, CompleteSpace (E_H i)] [∀ i, FiniteDimensional ℝ (E_H i)]
    [∀ i, ChartedSpace (E_H i) (H i)] [∀ i, LieGroup 𝓘(ℝ, E_H i) ∞ (H i)]
    [∀ i, NormedAddCommGroup (V_H i)] [∀ i, NormedSpace ℂ (V_H i)]
    [∀ i, NormedSpace ℝ (V_H i)] [∀ i, IsScalarTower ℝ ℂ (V_H i)]
    [∀ i, Module.Finite ℂ (V_H i)]
    [∀ i, AddCommGroup (U_H i)] [∀ i, Module ℂ (U_H i)]
    (B_H K_H : ∀ i, Subgroup (H i))
    (m_H : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
    (ℓ_H : ∀ i, B_H i →* Multiplicative (L' (some i)))
    (δ_H : ∀ i, Representation ℂ ↥(B_H i ⊓ K_H i) (V_H i))
    (κ_H : ∀ i, Representation ℂ (K_H i) (U_H i)) :
    let FullUnitary (i : ι) : Prop :=
      let η := ν.comp (d (some i)).toLinearMap
      let P := normalizedPrincipalSeries 𝓘(ℝ, E_H i) (B_H i) (K_H i)
        (m_H i) (ℓ_H i) (δ_H i) (r (some i)) η
      let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
      IsUnitarizableDistinguishedConstituent P.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, E_H i) (B_H i) (K_H i)
          (m_H i) (ℓ_H i) (δ_H i) (r (some i)) η) (κ_H i)
    let M (i : Option ι) := B i ⊓ K i
    let jB (i : Option ι) : M i →* B i := Subgroup.inclusion inf_le_left
    let iK (i : Option ι) : M i →* K i := Subgroup.inclusion inf_le_right
    let i₀ : ↥(B₀ ⊓ K₀) →* K₀ := Subgroup.inclusion inf_le_right
    let pB := factorProductSubgroupMap S B₀ p B hB
    let pK := factorProductSubgroupMap S K₀ p K hK
    let hI := (exists_factorProductCartanMap S B₀ K₀ p B K M (fun _ ↦ rfl) hB hK).choose
    let q := factorProductSubgroupMap S (B₀ ⊓ K₀) p M hI
    let qi (i : Option ι) := q.comp (MonoidHom.mulSingle (fun j ↦ ↥(M j)) i)
    let ρ := κ.comp i₀
    let P₀ := normalizedPrincipalSeries 𝓘(ℝ, E₀) B₀ K₀ m₀ ℓ₀ ρ r₀ ν
    let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
    let d₀ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E₀) B₀ K₀ m₀ ℓ₀ ρ r₀ ν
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
    (∀ i x, iK i (endF i x) = γ i x Real.pi) →
    (∀ i (x : A i), ∃ j : J,
      (∀ t, pK (Pi.mulSingle i (γ i x t)) = ξ j t) ∨
      (∀ t, pK (Pi.mulSingle i (γ i x t)) = ξ j (-t))) →
    ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 →
    IsIrreducible ρ →
    (∀ (i : ι) (τ : FDRep ℂ (M (some i))), IsIrreducible τ.ρ →
      (∃ e : IntertwiningMap τ.ρ (ρ.comp (qi (some i))), Function.Injective e) →
      (∀ a, ¬ Module.End.HasEigenvalue (τ.ρ (endF (some i) a)) (-1)) →
      (∀ z : M (some i), ρ (qi (some i) z) = -1 → τ.ρ z = -1) →
      (Subgroup.closure (Set.range (endF (some i))) = ⊤ → (∀ a, endF (some i) a ^ 2 = 1) →
        ∀ x, (ρ.comp (qi (some i))) x = 1) →
      ∀ (μ : Representation ℂ (K (some i)) τ)
        (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ' (some i))) inferInstance μ),
        μ.comp (iK (some i)) = τ.ρ →
        HasRepresentationLevelAtMost inferInstance μ hμ
          (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ' (some i)))
            (γ (some i) a) (hγ₀ (some i) a)) (1 / 2) →
        let η := ν.comp (d (some i)).toLinearMap
        let P := normalizedPrincipalSeries 𝓘(ℝ, E' (some i))
          (B (some i)) (K (some i)) (m (some i)) (ℓ (some i)) τ.ρ (r (some i)) η
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E' (some i))
          (B (some i)) (K (some i)) (m (some i)) (ℓ (some i)) τ.ρ (r (some i)) η
        (IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔ FullUnitary i)) →
    (IsUnitarizableDistinguishedConstituent P₀.toRepresentation d₀ κ ↔
      (∀ X : Z, (ν (X : L)).re = 0) ∧ ∀ i, FullUnitary i) := by
  intro FullUnitary M jB iK i₀ pB pK hI q qi ρ P₀ add₀ d₀ 𝔟₀ 𝔟 D₀ D
    hlogF hsurj htrace htraceF hm' hℓ' hend hmatch hℓM hκCartan hExt
  let := add₀
  let FactorUnitary : Option ι → Prop :=
    fun i ↦ i.elim (∀ X : Z, (ν (X : L)).re = 0) FullUnitary
  have hparam : (∀ X : L' none, (ν (d none X)).re = 0) ↔
      (∀ X : Z, (ν (X : L)).re = 0) := by
    constructor
    · intro h X
      have hx : (X : L) ∈ (d none).toLinearMap.range := hdZ.symm ▸ X.property
      obtain ⟨Y, hY⟩ := LinearMap.mem_range.mp hx
      exact (congrArg (fun x : L ↦ (ν x).re) hY).symm.trans (h Y)
    · intro h X
      exact h ⟨d none X, hdZ ▸ LinearMap.mem_range_self (d none).toLinearMap X⟩
  refine (leviProduct_unitarizable_iff_of_factor_comparisons
    B₀ K₀ S hK₀ hBS b₀ k₀ hBK₀ hb₀ hk₀ p hp hcover B K hB hK bF kF hBK hbF hkF
    m₀ hm₀ hret₀ m hm ℓ₀ ℓ hℓ₀ hℓF r₀ r ν d κ hκ
    γ ξ hsγ hsξ hγ₀ hξ₀ hγmul hγperiod hγgen hξneg hκlevel hκend endF FactorUnitary
    hlogF hsurj htrace htraceF hm' hℓ' hend hmatch hℓM hκCartan ?_).trans ?_
  · intro i τ hτ hemb hspec hsign htriv
    cases i with
    | none =>
      have hk (x : K none) : (x : G none) = 1 := by
        exact Subgroup.mem_bot.mp
          ((congrArg (fun H : Subgroup (G none) ↦ (x : G none) ∈ H) hKZ).mp x.property)
      let : Subsingleton ↥(K none) := ⟨fun x y ↦ Subtype.ext ((hk x).trans (hk y).symm)⟩
      let : IsIrreducible τ.ρ := hτ
      have hBZ' : Function.Surjective (B none).subtype :=
        fun g ↦ ⟨⟨g, hBZ.symm ▸ Subgroup.mem_top g⟩, rfl⟩
      obtain ⟨hμ, hres, hlevel, hunit⟩ :=
        splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff_of_borel_logarithm
          (E := E' none) (B none) (K none) hBZ' (m none) (ℓ none) (hℓF none) (hsurj none) τ.ρ
          (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ' none)) (γ none a) (hγ₀ none a))
          (ν.comp (d none).toLinearMap)
      refine ⟨Representation.trivial ℂ (K none) τ, hμ, hres, hlevel.mono (by norm_num), ?_⟩
      let CenterUnitary (roots : Finset (L' none →ₗ[ℝ] ℝ)) : Prop :=
        let η := ν.comp (d none).toLinearMap
        let P := normalizedPrincipalSeries 𝓘(ℝ, E' none) (B none) (K none)
          (m none) (ℓ none) τ.ρ roots η
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        IsUnitarizableDistinguishedConstituent P.toRepresentation
          (normalizedPrincipalSeriesLieAction 𝓘(ℝ, E' none) (B none) (K none)
            (m none) (ℓ none) τ.ρ roots η) (Representation.trivial ℂ (K none) τ)
      change CenterUnitary (r none) ↔ ∀ X : Z, (ν (X : L)).re = 0
      rw [hrZ]
      exact hunit.trans hparam
    | some i =>
      let : Module ℝ U₀ := complexModuleReal U₀
      let : IsScalarTower ℝ ℂ U₀ := complexModuleScalarTower U₀
      obtain ⟨μ, hμ, hres, hlevel⟩ :=
        exists_compactExtension_of_factorProductCartan_coordinate
          (E := Eₖ) (F := Eₖ' (some i)) (V := τ)
          S B₀ K₀ p hcover.continuous B K hB hK (some i) κ hκ (γ (some i)) ξ
          (hsγ (some i)) hsξ (hγ₀ (some i)) hξ₀
          (hγmul (some i)) (hγperiod (some i)) (hγgen (some i)) hκlevel
          (endF (some i)) τ.ρ (hend (some i)) (hmatch (some i)) hemb
      exact ⟨μ, hμ, hres, hlevel, hExt i τ hτ hemb hspec hsign htriv μ hμ hres hlevel⟩
  · exact ⟨fun h ↦ ⟨h none, fun i ↦ h (some i)⟩,
      fun h i ↦ i.rec h.1 h.2⟩

end Langlands.RealCoveringGroups
