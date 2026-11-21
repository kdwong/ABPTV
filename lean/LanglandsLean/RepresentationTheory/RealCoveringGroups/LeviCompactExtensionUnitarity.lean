import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviNormalizedProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries

/-! # Distinguished Levi occurrences from the factor compact extensions -/

noncomputable section

open Representation
open scoped ContDiff Manifold LieGroup TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- When the selected Cartan coefficients have smooth compact extensions,
the original retractions give their distinguished occurrences on the
normalized Levi series and all normalized factor series. The product
criterion applies to these occurrences with the original compact-orbit
evaluation and multiplicity one.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_levi_compact_extensions
    {ι E₀ Eᵦ Eₖ G₀ U₀ L J : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Eᵦ] [NormedSpace ℝ Eᵦ] [FiniteDimensional ℝ Eᵦ]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace E₀ G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
    [NormedAddCommGroup U₀] [NormedSpace ℂ U₀] [NormedSpace ℝ U₀]
    [IsScalarTower ℝ ℂ U₀] [Module.Finite ℂ U₀]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {E' Eᵦ' Eₖ' G V L' A : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, NormedAddCommGroup (Eᵦ' i)] [∀ i, NormedSpace ℝ (Eᵦ' i)]
    [∀ i, FiniteDimensional ℝ (Eᵦ' i)]
    [∀ i, NormedAddCommGroup (Eₖ' i)] [∀ i, NormedSpace ℝ (Eₖ' i)]
    [∀ i, FiniteDimensional ℝ (Eₖ' i)]
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    [∀ i, ChartedSpace (E' i) (G i)] [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (G i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, IsScalarTower ℝ ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    [∀ i, NormedAddCommGroup (L' i)] [∀ i, NormedSpace ℝ (L' i)] [∀ i, FiniteDimensional ℝ (L' i)]
    (B₀ K₀ S : Subgroup G₀)
    [ChartedSpace Eᵦ B₀] [LieGroup 𝓘(ℝ, Eᵦ) ∞ B₀]
    [ChartedSpace Eₖ K₀] [LieGroup 𝓘(ℝ, Eₖ) ∞ K₀] [IsTopologicalGroup K₀]
    [T2Space K₀] [CompactSpace K₀] [hS : Fact (IsOpen (S : Set G₀))]
    (hK₀ : ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, E₀) ∞ K₀.subtype)
    (hBS : ∀ g : G₀, ∃ b : B₀, ∃ s : S, (b : G₀) * (s : G₀) = g)
    (b₀ : G₀ → B₀) (k₀ : G₀ → K₀)
    (hBK₀ : ∀ g : G₀, (b₀ g : G₀) * (k₀ g : G₀) = g)
    (hb₀ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, Eᵦ) ∞ b₀)
    (hk₀ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, Eₖ) ∞ k₀)
    (p : (∀ i, G i) →* S) (hp : Function.Surjective p)
    (hcover : IsCoveringMap (p : (∀ i, G i) → S))
    (B K M : ∀ i, Subgroup (G i)) [∀ i, Finite (M i)] (hM : ∀ i, M i = B i ⊓ K i)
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
    (m : ∀ i, B i →* M i) [∀ i, ConnectedSpace (m i).ker] (hm : ∀ i, Continuous (m i))
    (ℓ₀ : B₀ →* Multiplicative L) (ℓ : ∀ i, B i →* Multiplicative (L' i))
    (hℓ₀ : ContMDiff 𝓘(ℝ, Eᵦ) 𝓘(ℝ, L) ∞ (fun b ↦ (ℓ₀ b).toAdd))
    (hℓF : ∀ i, ContMDiff 𝓘(ℝ, Eᵦ' i) 𝓘(ℝ, L' i) ∞ (fun b ↦ (ℓ i b).toAdd))
    (r₀ : Finset (L →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (L' i →ₗ[ℝ] ℝ))
    (ν : L →ₗ[ℝ] ℂ) (d : ∀ i, L' i →L[ℝ] L)
    (κ : Representation ℂ K₀ U₀) [IsIrreducible κ]
    (hκ : letI := complexModuleReal U₀; letI := complexModuleScalarTower U₀
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance κ)
    (δ : ∀ i, Representation ℂ (M i) (V i)) (μ : ∀ i, Representation ℂ (K i) (V i))
    (hμ : ∀ i, letI := complexModuleReal (V i); letI := complexModuleScalarTower (V i)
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
    (hμlevel : ∀ i, letI := complexModuleReal (V i); letI := complexModuleScalarTower (V i)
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
    ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 →
    IsIrreducible (κ.comp i₀) → (∀ i, IsIrreducible (δ i)) →
    IsIrreducible (externalPiTensorProduct δ) →
    ∀ (u : (externalPiTensorProduct δ).IntertwiningMap ((κ.comp i₀).comp q))
      (v : IntertwiningMap ((κ.comp i₀).comp q) (externalPiTensorProduct δ)),
      (∀ i, (μ i).comp (iK i) = δ i) → Function.LeftInverse v u →
      (IsUnitarizableDistinguishedConstituent P₀.toRepresentation d₀ κ ↔
        ∀ i, IsUnitarizableDistinguishedConstituent (P i).toRepresentation (dF i) (μ i)) := by
  intro jB iK i₀ pB pK hI q σ₀ σ P₀ add₀ d₀ P addF dF 𝔟₀ 𝔟 D₀ D
    hlogF hsurj htrace htraceF hm' hℓ' hend hrot hℓM hκCartan hδ hπ u v hc hvu
  let := add₀
  let := addF
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := Finite.instDiscreteTopology
  let : IsIrreducible (κ.comp i₀) := hκCartan
  let (i : ι) : IsIrreducible (δ i) := hδ i
  have hκ' : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance κ :=
    smoothFiniteRepresentation_change_realScalars inferInstance κ hκ
  have hκv := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance κ
    (LinearEquiv.refl ℂ U₀)).mp hκ'
  obtain ⟨_, _, hmult, hD⟩ := normalizedPrincipalSeries_properties_of_cartan_retraction
    B₀ K₀ (B₀ ⊓ K₀) rfl m₀ ℓ₀ hm₀ hℓ₀ hret₀ hℓM b₀ k₀ hBK₀ hb₀ hk₀
    (κ.comp i₀) κ hκv rfl r₀ ν
  obtain ⟨O, _, hO⟩ := exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
    B₀ K₀ (B₀ ⊓ K₀) rfl m₀ ℓ₀ hm₀ hℓ₀ hret₀ hℓM b₀ k₀ hBK₀ hb₀ hk₀
    (κ.comp i₀) κ hκ' rfl r₀ ν
  have hF (i : ι) : HasDistinguishedJointTypeSubquotient (μ i) (P i).toRepresentation (dF i) := by
    have hμ' : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ' i)) inferInstance (μ i) :=
      smoothFiniteRepresentation_change_realScalars inferInstance (μ i) (hμ i)
    have hμv := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance (μ i)
      (LinearEquiv.refl ℂ (V i))).mp hμ'
    exact (normalizedPrincipalSeries_properties_of_cartan_retraction
      (B i) (K i) (M i) (hM i) (m i) (ℓ i) (hm i) (hℓF i)
      (DFunLike.congr_fun (hm' i)) (hℓ' i) (bF i) (kF i) (hBK i) (hbF i) (hkF i)
      (δ i) (μ i) hμv (hc i) (r i) (ν.comp (d i).toLinearMap)).2.2.2
  have hσ (i : ι) : letI := complexModuleReal (V i); letI := complexModuleScalarTower (V i)
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eᵦ' i)) inferInstance (σ i) := by
    let : DiscreteTopology (M i) := Finite.instDiscreteTopology
    have hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eᵦ' i)) inferInstance (σ i) :=
      (isSmoothFiniteRepresentation_iff_contMDiff inferInstance (σ i)
        (LinearEquiv.refl ℂ (V i))).mpr
        (contMDiff_normalizedInducingRepresentation 𝓘(ℝ, Eᵦ' i) (m i) (ℓ i) (δ i)
          (r i) (ν.comp (d i).toLinearMap) (hm i) (hℓF i))
    exact smoothFiniteRepresentation_change_realScalars inferInstance (σ i) hs
  have hc' (i : ι) : Representation.Equiv ((μ i).comp (iK i)) (δ i) := by
    rw [hc i]
    exact Representation.Equiv.refl _
  exact isUnitarizableDistinguishedConstituent_iff_of_normalized_levi_product
    B₀ K₀ S hK₀ hBS p hp hcover B K M hM hB hK bF kF hBK hbF hkF
    m₀ hm₀ hret₀ m ℓ₀ ℓ hℓ₀ hℓF r₀ r ν d κ hκ δ μ hμ γ ξ s
    hsγ hsξ hγ₀ hξ₀ hγmul hγperiod hγgen hκlevel hμlevel
    hlogF hsurj htrace htraceF hm' hℓ' hend hrot hσ hπ u v O hc' hvu hO hD hmult hF

end Langlands.RealCoveringGroups
