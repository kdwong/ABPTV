import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentSphericalMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentPrincipalSeriesRestriction

/-!
# The scalar principal series for the original compact component character

The finite Cartan action is the restriction of the prescribed scalar compact
representation. Triviality on the compact identity-component intersection
implies smoothness. The original Cartan retraction identifies the normalized
compact inducing action at every parameter. The original induced functions
are smooth locally finite, have a one-dimensional fixed space on that
intersection, and have the prescribed distinguished simple subquotient.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The original normalized principal series has smooth locally finite
compact action, a one-dimensional fixed space for the compact intersection
with the actual identity component, and a distinguished simple subquotient
containing its prescribed scalar compact type.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
def HasScalarPrincipalSeriesComponentProperties
    {EG EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [ChartedSpace EK K]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M ℂ) (μ : Representation ℂ K ℂ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) : Prop :=
  let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ positiveRoots ν
  let L := (Subgroup.connectedComponentOfOne G).comap K.subtype
  IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) (K := K) (V := P.toSubmodule)
    P.toRepresentation ∧
  Module.finrank ℂ (Representation.invariants
    (k := ℂ) (G := L) (V := P.toSubmodule) (P.toRepresentation.comp L.subtype)) = 1 ∧
  HasDistinguishedJointTypeSubquotient
    (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G)
    (U := ℂ) (W := P.toSubmodule) μ P.toRepresentation
    (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ positiveRoots ν)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The original scalar normalized principal series has smooth compact
action, a one-dimensional compact identity-component fixed space, and the
distinguished constituent for its prescribed compact component character.
Smoothness and the compact inducing-action comparison are derived from the
original finite Cartan map, logarithm, and retraction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalizedPrincipalSeries_component_character_properties
    {EG EB EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    (hmeet : ∀ g : G, ∃ x : M, (x : G) ∈ connectedComponent g)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (μ : Representation ℂ K ℂ)
    (hμ₀ : ∀ l : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (l : K) = 1)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let δ := μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right))
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ positiveRoots ν
    let L := (Subgroup.connectedComponentOfOne G).comap K.subtype
    IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) (K := K) (V := P.toSubmodule)
      P.toRepresentation ∧
      Module.finrank ℂ (Representation.invariants
        (k := ℂ) (G := L) (V := P.toSubmodule) (P.toRepresentation.comp L.subtype)) = 1 ∧
      HasDistinguishedJointTypeSubquotient
        (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G)
        (U := ℂ) (W := P.toSubmodule) μ P.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ positiveRoots ν) := by
  dsimp only
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
  have hMB : M ≤ B := hM.le.trans inf_le_left
  have hMK : M ≤ K := hM.le.trans inf_le_right
  let δ := μ.comp (Subgroup.inclusion hMK)
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ positiveRoots ν
  let C := B.comap K.subtype
  let L := (Subgroup.connectedComponentOfOne G).comap K.subtype
  let j : C →* B := K.subtype.subgroupComap B
  let iC : C →* M := (K.subtype.comp C.subtype).codRestrict M (fun x ↦ by
    rw [hM]
    exact ⟨x.property, x.val.property⟩)
  have hmc : m.comp j = iC := by
    apply MonoidHom.ext
    intro x
    exact hret (iC x)
  have hsqC : ∀ x : C, x ^ 2 = 1 := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : M ↦ (y : G)) (hsq (iC x))
  have hres : σ.comp j = μ.comp C.subtype := by
    calc
      σ.comp j = δ.comp (m.comp j) :=
        normalizedInducingRepresentation_comp_of_sq_eq_one m logA δ positiveRoots ν j hsqC
      _ = δ.comp iC := congrArg (fun f : C →* M ↦ δ.comp f) hmc
      _ = μ.comp C.subtype := rfl
  have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hσ (v : ℂ) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, ℂ) ∞ (fun y : B ↦ σ y v) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB) m logA δ positiveRoots ν hm hlog v
  have hLopen : IsOpen (L : Set K) :=
    isOpen_connectedComponent.preimage continuous_subtype_val
  have hμ (v : ℂ) : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, ℂ) ∞ (fun y : K ↦ μ y v) :=
    contMDiff_representation_of_trivial_on_open_subgroup 𝓘(ℝ, EK) L hLopen μ hμ₀ v
  have hdim := finrank_invariants_smoothFiniteCoinduced_comp_eq_one_of_components
    𝓘(ℝ, EG) B K M hMB hMK hmeet 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk hσ μ hμ hμ₀ hres
  let : Representation.IsIrreducible (μ.comp C.subtype) :=
    irreducible_complex_line (μ.comp C.subtype)
  refine ⟨isSmoothLocallyFinite_smoothFiniteCoinduced
    𝓘(ℝ, EG) 𝓘(ℝ, EK) K.subtype B.subtype σ hi, hdim, ?_⟩
  exact exists_distinguished_smoothFiniteCoinduced
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk hσ μ hμ hres
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ positiveRoots ν)

/-- The original retraction, logarithm, and smooth product factors give
exactly the three compact conclusions on the original normalized space.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasScalarPrincipalSeriesComponentProperties_of_cartan_retraction
    {EG EB EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    (hmeet : ∀ g : G, ∃ x : M, (x : G) ∈ connectedComponent g)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (μ : Representation ℂ K ℂ)
    (hμ₀ : ∀ l : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (l : K) = 1)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let δ := μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right))
    HasScalarPrincipalSeriesComponentProperties (EG := EG) (EK := EK)
      B K M m logA δ μ positiveRoots ν := by
  exact normalizedPrincipalSeries_component_character_properties
    B K M hM hsq hmeet m logA hm hlog hret b k hBK hb hk μ hμ₀ positiveRoots ν

end Langlands.RealCoveringGroups
