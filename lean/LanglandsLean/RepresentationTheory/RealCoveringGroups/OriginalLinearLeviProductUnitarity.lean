import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearLeviBorelProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSphericalProductTraces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviSphericalRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms

/-! # The distinguished constituent of the original linear Levi -/

noncomputable section

open LieAlgebra LieGroups Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "Tangent" E:arg G:arg => GroupLieAlgebra (Chart E) G

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The original restricted pseudospherical constituent has the same unitarity
criterion as the spherical constituents of a prescribed covering product of the
identity component. The Borel logarithms are compared along its coordinate maps.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_linearLevi_of_fixed_product
    {ι G E EB EK A₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
    (B K L : Subgroup G) [ChartedSpace E L] [LieGroup (Chart E) ∞ L]
    [Finite ↥(B ⊓ K)] (hsq : ∀ x : ↥(B ⊓ K), x ^ 2 = 1)
    (κ : Representation ℂ K ℂ)
    (hκ : ∀ x : (Subgroup.connectedComponentOfOne G).comap K.subtype, κ (x : K) = 1)
    {F J W H A : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)] [∀ i, FiniteDimensional ℝ (J i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    [∀ i, T2Space (H i)]
    (B_F K_F : ∀ i, Subgroup (H i))
    [∀ i, ChartedSpace (J i) (B_F i)] [∀ i, LieGroup (Chart (J i)) ∞ (B_F i)]
    [∀ i, ChartedSpace (W i) (K_F i)] [∀ i, LieGroup (Chart (W i)) ∞ (K_F i)]
    [∀ i, CompactSpace (K_F i)] [∀ i, Finite ↥(B_F i ⊓ K_F i)]
    (m : ∀ i, B_F i →* ↥(B_F i ⊓ K_F i)) (hm : ∀ i, Continuous (m i))
    (hret : ∀ i (z : ↥(B_F i ⊓ K_F i)), m i (Subgroup.inclusion inf_le_left z) = z)
    (bF : ∀ i, H i → B_F i) (kF : ∀ i, H i → K_F i)
    (hbF : ∀ i, ContMDiff (Chart (F i)) (Chart (J i)) ∞ (bF i))
    (hkF : ∀ i, ContMDiff (Chart (F i)) (Chart (W i)) ∞ (kF i))
    (hBK : ∀ i (x : H i), (bF i x : H i) * (kF i x : H i) = x)
    (ℓ : ∀ i, B_F i →* Multiplicative (A i))
    (hℓ : ∀ i, ContMDiff (Chart (J i)) (Chart (A i)) ∞ (fun x ↦ (ℓ i x).toAdd))
    (hℓM : ∀ i, (ℓ i).comp
      (Subgroup.inclusion (show B_F i ⊓ K_F i ≤ B_F i from inf_le_left)) = 1)
    (roots_F : ∀ i, Finset (A i →ₗ[ℝ] ℝ)) (c : ∀ i, A i →L[ℝ] A₀) :
    let B₀ := B.comap L.subtype
    let K₀ := K.comap L.subtype
    let S := Subgroup.connectedComponentOfOne L
    let D i := mfderiv (Chart (J i)) (Chart (A i)) (fun x ↦ (ℓ i x).toAdd) 1
    ∀ [Fact (IsOpen (S : Set L))] (q : (∀ i, H i) →* S),
    Function.Surjective q → IsCoveringMap (q : (∀ i, H i) → S) →
    ∀ (hpreB : (B₀.comap S.subtype).comap q = Subgroup.pi Set.univ B_F),
    (K₀.comap S.subtype).comap q = Subgroup.pi Set.univ K_F →
    (∀ i, Function.Surjective (D i)) →
    (∀ i (X : Tangent (J i) (B_F i)), (∑ α ∈ roots_F i, α) (D i X) =
      LinearMap.trace ℝ (Tangent (J i) (B_F i)) (LieAlgebra.ad ℝ (Tangent (J i) (B_F i)) X)) →
    ∀ [ChartedSpace EB B₀] [LieGroup (Chart EB) ∞ B₀]
      [ChartedSpace EK K₀] [LieGroup (Chart EK) ∞ K₀] [CompactSpace K₀],
    (∀ l : L, ∃ b : B₀, ∃ s : S, (b : L) * (s : L) = l) →
    ∀ (m₀ : B₀ →* ↥(B₀ ⊓ K₀)) [SimplyConnectedSpace m₀.ker]
      [LocallyPathConnectedSpace m₀.ker],
    Continuous m₀ → (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (ℓ₀ : B₀ →* Multiplicative A₀),
    ContMDiff (Chart EB) (Chart A₀) ∞ (fun x ↦ (ℓ₀ x).toAdd) →
    ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 →
    (∀ i (x : B_F i), (ℓ₀ (factorProductSubgroupMap S B₀ q B_F hpreB (Pi.mulSingle i x))).toAdd =
      c i (ℓ i x).toAdd) →
    ∀ (b₀ : L → B₀) (k₀ : L → K₀),
    ContMDiff (Chart E) (Chart EB) ∞ b₀ → ContMDiff (Chart E) (Chart EK) ∞ k₀ →
    (∀ l, (b₀ l : L) * (k₀ l : L) = l) →
    ∀ (roots₀ : Finset (A₀ →ₗ[ℝ] ℝ)),
    (∀ X : Tangent EB B₀, (∑ α ∈ roots₀, α)
      (mfderiv (Chart EB) (Chart A₀) (fun y ↦ (ℓ₀ y).toAdd) 1 X) =
      LinearMap.trace ℝ (Tangent EB B₀) (LieAlgebra.ad ℝ (Tangent EB B₀) X)) →
    ∀ (ν : A₀ →ₗ[ℝ] ℂ),
      let κ₀ := κ.comp (L.subtype.subgroupComap K)
      let δ₀ := κ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ K₀ from inf_le_right))
      let δ i := Representation.trivial ℂ ↥(B_F i ⊓ K_F i) ℂ
      let μ i := Representation.trivial ℂ (K_F i) ℂ
      let P₀ := normalizedPrincipalSeries (Chart E) B₀ K₀ m₀ ℓ₀ δ₀ roots₀ ν
      let P i := normalizedPrincipalSeries (Chart (F i)) (B_F i) (K_F i)
        (m i) (ℓ i) (δ i) (roots_F i) (ν.comp (c i).toLinearMap)
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      let : ∀ i, AddCommGroup (P i).toSubmodule :=
        fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
      IsUnitarizableDistinguishedConstituent (L := Tangent E L) P₀.toRepresentation
        (normalizedPrincipalSeriesLieAction (Chart E) B₀ K₀ m₀ ℓ₀ δ₀ roots₀ ν) κ₀ ↔
      ∀ i, IsUnitarizableDistinguishedConstituent (L := Tangent (F i) (H i))
        (P i).toRepresentation
        (normalizedPrincipalSeriesLieAction (Chart (F i)) (B_F i) (K_F i)
          (m i) (ℓ i) (δ i) (roots_F i) (ν.comp (c i).toLinearMap)) (μ i) := by
  intro B₀ K₀ S D _ q hqs hcover hpreB hpreK hsurj htraceF
    _ _ _ _ _ hBS m₀ _ _ hm₀ hret₀ ℓ₀ hℓ₀ hℓM₀ hlog b₀ k₀ hb₀ hk₀ hBK₀ roots₀ htrace₀ ν
    κ₀ δ₀ δ μ P₀ P add₀ addF
  let := add₀
  let := addF
  let qM : ↥(B₀ ⊓ K₀) →* ↥(B ⊓ K) := L.subtype.subgroupComap (B ⊓ K)
  have hqi : Function.Injective qM := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥(B ⊓ K) ↦ (z : G)) h
  let : Finite ↥(B₀ ⊓ K₀) := Finite.of_injective qM hqi
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := Finite.instDiscreteTopology
  have hKi : ContMDiff (Chart EK) (Chart E) ∞ K₀.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K₀.subtype continuous_subtype_val
  have hU := isUnitarizableDistinguishedConstituent_iff_spherical_levi_product_of_logarithmic_traces
    B₀ K₀ S hKi hBS q hqs hcover B_F K_F (fun i ↦ B_F i ⊓ K_F i) (fun _ ↦ rfl)
    hpreB hpreK b₀ k₀ hBK₀ hb₀ hk₀ bF kF hBK hbF hkF
    m₀ hm₀ hret₀ m hm hret ℓ₀ ℓ hℓ₀ hℓ hℓM₀ hℓM roots₀ roots_F ν c hlog hsurj htrace₀ htraceF
  have hχ := linearLevi_sphericalRestriction_and_complementarySeries_eq
    B K L hsq κ hκ hBS m₀ hm₀ hret₀ ℓ₀ hℓ₀ b₀ k₀ hb₀ hk₀ hBK₀ roots₀
  exact ((Set.ext_iff.mp hχ.2) ν).trans hU

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- For the original linear Levi inducing maps and a restricted
pseudospherical compact character, unitarizability is equivalent to
unitarizability of the specified spherical constituents of its split
centre and connected simple factors. The multiplication is constructed
from the given factor homomorphisms. The Borel logarithmic identities
are taken along those same homomorphisms.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_linearLevi_connected_factors
    {ι G E EB EK A₀ R : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (B K L : Subgroup G) [ChartedSpace E L] [LieGroup (Chart E) ∞ L]
    [HasCentralRadical ℝ (Tangent E L)]
    [Finite ↥(B ⊓ K)] (hsq : ∀ x : ↥(B ⊓ K), x ^ 2 = 1)
    (κ : Representation ℂ K ℂ)
    (hκ : ∀ x : (Subgroup.connectedComponentOfOne G).comap K.subtype, κ (x : K) = 1)
    (r : L →* Rˣ) (hr : ContMDiff (Chart E) (Chart R) ∞ r) (hri : Function.Injective r)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (Tangent E L) 1) // IsAtom I})
    {F J W H A : Option ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)] [∀ i, FiniteDimensional ℝ (J i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    [∀ i, T2Space (H i)] [∀ i, ConnectedSpace (H i)] [IsMulTorsionFree (H none)]
    (g : ∀ i, H i →* L) (hg : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (g i))
    (hgfin : ∀ i, Finite (g i).ker) (hg0 : Function.Injective (g none))
    (hfin : ∀ i ≠ none, Finite (Subgroup.center (H i)))
    (B_F K_F : ∀ i, Subgroup (H i))
    [∀ i, ChartedSpace (J i) (B_F i)] [∀ i, LieGroup (Chart (J i)) ∞ (B_F i)]
    [∀ i, ChartedSpace (W i) (K_F i)] [∀ i, LieGroup (Chart (W i)) ∞ (K_F i)]
    [∀ i, CompactSpace (K_F i)] [∀ i, Finite ↥(B_F i ⊓ K_F i)]
    (m : ∀ i, B_F i →* ↥(B_F i ⊓ K_F i)) (hm : ∀ i, Continuous (m i))
    (hret : ∀ i (z : ↥(B_F i ⊓ K_F i)), m i (Subgroup.inclusion inf_le_left z) = z)
    [∀ i, SimplyConnectedSpace (m i).ker] [∀ i, LocallyPathConnectedSpace (m i).ker]
    (bF : ∀ i, H i → B_F i) (kF : ∀ i, H i → K_F i)
    (hbF : ∀ i, ContMDiff (Chart (F i)) (Chart (J i)) ∞ (bF i))
    (hkF : ∀ i, ContMDiff (Chart (F i)) (Chart (W i)) ∞ (kF i))
    (hBK : ∀ i (x : H i), (bF i x : H i) * (kF i x : H i) = x ∧ m i (bF i x) = 1)
    (hcent : ∀ i ≠ none, Subgroup.center (H i) ≤ K_F i)
    (a : LieSubalgebra ℝ (Tangent E L))
    (aF : ∀ i, LieSubalgebra ℝ (Tangent (F i) (H i)))
    [∀ i, (aF i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0)
    (ℓ : ∀ i, B_F i →* Multiplicative (A i))
    (hℓ : ∀ i, ContMDiff (Chart (J i)) (Chart (A i)) ∞ (fun x ↦ (ℓ i x).toAdd))
    (hℓM : ∀ i, (ℓ i).comp
      (Subgroup.inclusion (show B_F i ⊓ K_F i ≤ B_F i from inf_le_left)) = 1)
    (roots_F : ∀ i, Finset (A i →ₗ[ℝ] ℝ)) (c : ∀ i, A i →L[ℝ] A₀) :
    let B₀ := B.comap L.subtype
    let K₀ := K.comap L.subtype
    let S := Subgroup.connectedComponentOfOne L
    let d (i : Option ι) := homLieHom (g i) (hg i)
    let 𝔩 := Tangent E L
    let 𝔩' := derivedSeries ℝ 𝔩 1
    let D i := mfderiv (Chart (J i)) (Chart (A i)) (fun x ↦ (ℓ i x).toAdd) 1
    (∀ i, Function.Injective (d i)) →
    (∀ i, (d i).toLinearMap.range = i.elim (center ℝ 𝔩).toSubmodule
      (fun k ↦ (j k).val.toSubmodule.map 𝔩'.incl.toLinearMap)) →
    (∀ i, aF i ≤ a.comap (d i)) →
    (∀ i, B_F i ⊓ K_F i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F i)) (aF i).toSubmodule : Set (H i)) ⊓ K_F i) →
    B₀ ⊓ K₀ = Subgroup.centralizer (exponentialSubgroup (M := Chart E) a.toSubmodule : Set L) ⊓ K₀ →
    (∀ i, ((m i).ker.map (B_F i).subtype).map (g i) ≤ B₀) →
    (∀ i, (K_F i).map (g i) ≤ K₀) →
    (∀ i, Function.Surjective (D i)) →
    (∀ i (X : Tangent (J i) (B_F i)), (∑ α ∈ roots_F i, α) (D i X) =
      LinearMap.trace ℝ (Tangent (J i) (B_F i)) (LieAlgebra.ad ℝ (Tangent (J i) (B_F i)) X)) →
    ∀ [ChartedSpace EB B₀] [LieGroup (Chart EB) ∞ B₀]
      [ChartedSpace EK K₀] [LieGroup (Chart EK) ∞ K₀] [CompactSpace K₀],
    (∀ l : L, ∃ b : B₀, ∃ s : S, (b : L) * (s : L) = l) →
    ∀ (m₀ : B₀ →* ↥(B₀ ⊓ K₀)) [SimplyConnectedSpace m₀.ker]
      [LocallyPathConnectedSpace m₀.ker],
    Continuous m₀ → (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (ℓ₀ : B₀ →* Multiplicative A₀),
    ContMDiff (Chart EB) (Chart A₀) ∞ (fun x ↦ (ℓ₀ x).toAdd) →
    ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 →
    (∀ i (x : B_F i) (y : B₀), (y : L) = g i (x : H i) →
      (ℓ₀ y).toAdd = c i (ℓ i x).toAdd) →
    ∀ (b₀ : L → B₀) (k₀ : L → K₀),
    ContMDiff (Chart E) (Chart EB) ∞ b₀ → ContMDiff (Chart E) (Chart EK) ∞ k₀ →
    (∀ l, (b₀ l : L) * (k₀ l : L) = l) →
    ∀ (roots₀ : Finset (A₀ →ₗ[ℝ] ℝ)),
    (∀ X : Tangent EB B₀, (∑ α ∈ roots₀, α)
      (mfderiv (Chart EB) (Chart A₀) (fun y ↦ (ℓ₀ y).toAdd) 1 X) =
      LinearMap.trace ℝ (Tangent EB B₀) (LieAlgebra.ad ℝ (Tangent EB B₀) X)) →
    ∀ (ν : A₀ →ₗ[ℝ] ℂ),
      let κ₀ := κ.comp (L.subtype.subgroupComap K)
      let δ₀ := κ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ K₀ from inf_le_right))
      let δ i := Representation.trivial ℂ ↥(B_F i ⊓ K_F i) ℂ
      let μ i := Representation.trivial ℂ (K_F i) ℂ
      let P₀ := normalizedPrincipalSeries (Chart E) B₀ K₀ m₀ ℓ₀ δ₀ roots₀ ν
      let P i := normalizedPrincipalSeries (Chart (F i)) (B_F i) (K_F i)
        (m i) (ℓ i) (δ i) (roots_F i) (ν.comp (c i).toLinearMap)
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      let : ∀ i, AddCommGroup (P i).toSubmodule :=
        fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
      IsUnitarizableDistinguishedConstituent (L := Tangent E L) P₀.toRepresentation
        (normalizedPrincipalSeriesLieAction (Chart E) B₀ K₀ m₀ ℓ₀ δ₀ roots₀ ν) κ₀ ↔
      ∀ i, IsUnitarizableDistinguishedConstituent (L := Tangent (F i) (H i))
        (P i).toRepresentation
        (normalizedPrincipalSeriesLieAction (Chart (F i)) (B_F i) (K_F i)
          (m i) (ℓ i) (δ i) (roots_F i) (ν.comp (c i).toLinearMap)) (μ i) := by
  intro B₀ K₀ S d 𝔩 𝔩' D hdi hd haF hMF hM hB hK hsurj htraceF
    _ _ _ _ _ hBS m₀ _ _ hm₀ hret₀ ℓ₀ hℓ₀ hℓM₀ hlog b₀ k₀ hb₀ hk₀ hBK₀ roots₀ htrace₀ ν
  let qM : ↥(B₀ ⊓ K₀) →* ↥(B ⊓ K) := L.subtype.subgroupComap (B ⊓ K)
  let : Finite ↥(B₀ ⊓ K₀) := Finite.of_injective qM (by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥(B ⊓ K) ↦ (z : G)) h)
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := Finite.instDiscreteTopology
  obtain ⟨hc, q, hq, hS, hqs, hcover, _, _, _, hpreB, hpreK⟩ :=
    exists_linearLevi_product_of_borel_factorizations r hr hri j g hg hgfin hg0 hfin
      B₀ K₀ m₀ hm₀ hret₀ B_F K_F m bF kF hBK hB hK hcent a aF ha hdi hd haF hMF hM
  let : Fact (IsOpen (S : Set L)) := ⟨hS⟩
  let pB := factorProductSubgroupMap S B₀ q B_F hpreB
  have hlogF (i : Option ι) (x : B_F i) :
      (ℓ₀ (pB (Pi.mulSingle i x))).toAdd = c i (ℓ i x).toAdd :=
    hlog i x _ (factorProductSubgroupMap_mulSingle_coe S B₀ q B_F hpreB g hc hq i x)
  exact isUnitarizableDistinguishedConstituent_iff_linearLevi_of_fixed_product
    B K L hsq κ hκ B_F K_F m hm hret bF kF hbF hkF (fun i x ↦ (hBK i x).1)
    ℓ hℓ hℓM roots_F c q hqs hcover hpreB hpreK hsurj htraceF
    hBS m₀ hm₀ hret₀ ℓ₀ hℓ₀ hℓM₀ hlogF b₀ k₀ hb₀ hk₀ hBK₀ roots₀ htrace₀ ν

end Langlands.RealCoveringGroups
