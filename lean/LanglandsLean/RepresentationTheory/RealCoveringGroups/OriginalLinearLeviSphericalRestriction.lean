import LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalComplementarySeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCartanKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarSphericalComplementarySeries

/-! # Spherical restriction of the original linear Levi series -/

noncomputable section

open Representation Topology
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The original linear Levi series with the restricted compact character
has the distinguished spherical restriction on its identity component.
Its complementary series agrees with the spherical complementary series
for the same Levi Cartan retraction, logarithm, and positive roots.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem linearLevi_sphericalRestriction_and_complementarySeries_eq
    {G EL ED EF A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [CompleteSpace EL]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K L : Subgroup G) [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [Finite ↥(B ⊓ K)] (hsq : ∀ x : ↥(B ⊓ K), x ^ 2 = 1)
    (κ : Representation ℂ K ℂ)
    (hκ : ∀ x : (Subgroup.connectedComponentOfOne G).comap K.subtype, κ (x : K) = 1) :
    let D := B.comap L.subtype
    let F := K.comap L.subtype
    let S := Subgroup.connectedComponentOfOne L
    ∀ [ChartedSpace ED D] [LieGroup (Chart ED) ∞ D]
      [ChartedSpace EF F] [LieGroup (Chart EF) ∞ F] [CompactSpace F],
      (∀ l : L, ∃ b : D, ∃ s : S, (b : L) * (s : L) = l) →
    ∀ (m : D →* ↥(D ⊓ F)) [ConnectedSpace m.ker],
      Continuous m → (∀ x, m (Subgroup.inclusion inf_le_left x) = x) →
    ∀ (ℓ : D →* Multiplicative A),
      ContMDiff (Chart ED) (Chart A) ∞ (fun x : D ↦ (ℓ x).toAdd) →
    ∀ (b : L → D) (k : L → F),
      ContMDiff (Chart EL) (Chart ED) ∞ b → ContMDiff (Chart EL) (Chart EF) ∞ k →
      (∀ l : L, (b l : L) * (k l : L) = l) →
    ∀ (roots : Finset (A →ₗ[ℝ] ℝ)),
      let μ := κ.comp (L.subtype.subgroupComap K)
      let δ := μ.comp (Subgroup.inclusion (show D ⊓ F ≤ F from inf_le_right))
      let δ₀ := Representation.trivial ℂ ↥(D ⊓ F) ℂ
      let μ₀ := Representation.trivial ℂ F ℂ
      let P (ν : A →ₗ[ℝ] ℂ) := normalizedPrincipalSeries (Chart EL) D F m ℓ δ roots ν
      let Q (ν : A →ₗ[ℝ] ℂ) := normalizedPrincipalSeries (Chart EL) D F m ℓ δ₀ roots ν
      let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
        fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
      let : ∀ ν, AddCommGroup (Q ν).toSubmodule :=
        fun ν ↦ Submodule.addCommGroup (R := ℂ) (Q ν).toSubmodule
      (∀ ν, HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EL) (EK := EF)
        D F (D ⊓ F) m ℓ δ μ roots ν) ∧
      distinguishedComplementarySeries (L := GroupLieAlgebra (Chart EL) L)
          (W := fun ν ↦ (P ν).toSubmodule) μ (fun ν ↦ (P ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart EL) D F m ℓ δ roots ν) =
        distinguishedComplementarySeries (L := GroupLieAlgebra (Chart EL) L)
          (W := fun ν ↦ (Q ν).toSubmodule) μ₀ (fun ν ↦ (Q ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart EL) D F m ℓ δ₀ roots ν) := by
  intro D F S _ _ _ _ _ hBS m _ hm hret ℓ hℓ b k hb hk hBK roots μ δ δ₀ μ₀ P Q addP addQ
  let := addP
  let := addQ
  let M := D ⊓ F
  let q : M →* ↥(B ⊓ K) := L.subtype.subgroupComap (B ⊓ K)
  have hqi : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥(B ⊓ K) ↦ (z : G)) h
  let : Finite M := Finite.of_injective q hqi
  have hsqM (x : M) : x ^ 2 = 1 := hqi (by rw [map_pow, map_one, hsq])
  have hmeet (l : L) : ∃ x : M, (x : L) ∈ connectedComponent l := by
    obtain ⟨y, s, hys⟩ := hBS l
    let t : m.ker := ⟨(Subgroup.inclusion inf_le_left (m y))⁻¹ * y, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hret, inv_mul_cancel]⟩
    have ht : t ∈ connectedComponent (1 : m.ker) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    have hc : Continuous (fun x : m.ker ↦ ((x : D) : L)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have htS : ((t : D) : L) ∈ S := by
      change ((t : D) : L) ∈ connectedComponent (1 : L)
      simpa only [Subgroup.coe_one] using hc.mapsTo_connectedComponent (1 : m.ker) ht
    have hts : ((t : D) : L) * (s : L) ∈ S := S.mul_mem htS s.property
    have hprod : (m y : L) * (((t : D) : L) * (s : L)) = l := by
      change (m y : L) * (((m y : L)⁻¹ * (y : L)) * (s : L)) = l
      rw [← mul_assoc, mul_inv_cancel_left, hys]
    have hl := (continuous_const_mul (m y : L)).mapsTo_connectedComponent (1 : L) hts
    change (m y : L) * (((t : D) : L) * (s : L)) ∈ connectedComponent ((m y : L) * 1) at hl
    rw [hprod, mul_one] at hl
    refine ⟨m y, ?_⟩
    rw [← connectedComponent_eq hl]
    exact mem_connectedComponent
  have hμ₀ (u : S.comap F.subtype) : μ (u : F) = 1 := by
    have hu : (((u : F) : L) : G) ∈ Subgroup.connectedComponentOfOne G := by
      change (((u : F) : L) : G) ∈ connectedComponent (1 : G)
      have hc : Continuous (fun x : L ↦ (x : G)) := continuous_subtype_val
      have huL : ((u : F) : L) ∈ connectedComponent (1 : L) := u.property
      simpa only [Subgroup.coe_one] using hc.mapsTo_connectedComponent (1 : L) huL
    exact hκ ⟨L.subtype.subgroupComap K (u : F), hu⟩
  have hmS := cartanRetraction_mem_identityComponent_of_connected_kernel D M inf_le_left m hret
  have hδ (ν : A →ₗ[ℝ] ℂ) :
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EL) (EK := EF)
        D F M m ℓ δ μ roots ν :=
    hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
      D F M rfl hsqM hmeet m ℓ hm hℓ hret hmS b k hBK hb hk μ hμ₀ roots ν
  have htriv (ν : A →ₗ[ℝ] ℂ) :
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EL) (EK := EF)
        D F M m ℓ δ₀ μ₀ roots ν :=
    hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
      D F M rfl hsqM hmeet m ℓ hm hℓ hret hmS b k hBK hb hk μ₀ (fun _ ↦ rfl) roots ν
  exact ⟨hδ, scalarComplementarySeries_eq_spherical_of_same_inducing_maps
    D F M m ℓ δ μ roots hmS hμ₀ hδ htriv⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
/-- The complementary series of an original scalar pseudospherical
factor agrees with the spherical series on its identity component,
using the prescribed restricted Cartan retraction and the original
parameter coordinates.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem factorComplementarySeries_eq_spherical_of_connected_inducing_maps
    {G E EB EK A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    (B K : Subgroup G) [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K] [CompactSpace K]
    [Finite ↥(B ⊓ K)] (hsq : ∀ z : ↥(B ⊓ K), z ^ 2 = 1)
    (hmeet : ∀ g : G, ∃ z : ↥(B ⊓ K), (z : G) ∈ connectedComponent g)
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m) [ConnectedSpace m.ker]
    (hret : ∀ z, m (Subgroup.inclusion inf_le_left z) = z)
    (ℓ : B →* Multiplicative A)
    (hℓ : ContMDiff (Chart EB) (Chart A) ∞ (fun x ↦ (ℓ x).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ x, (b x : G) * (k x : G) = x)
    (hb : ContMDiff (Chart E) (Chart EB) ∞ b) (hk : ContMDiff (Chart E) (Chart EK) ∞ k)
    (μ : Representation ℂ K ℂ)
    (hμ₀ : ∀ z : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (z : K) = 1)
    (roots : Finset (A →ₗ[ℝ] ℝ)) :
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let D := B.comap S.subtype
    let F := K.comap S.subtype
    let M₀ := D ⊓ F
    let qD := S.subtype.subgroupComap B
    let qM : M₀ →* ↥(B ⊓ K) := S.subtype.subgroupComap (B ⊓ K)
    ∀ (m₀ : D →* M₀), qM.comp m₀ = m.comp qD →
      let δ := μ.comp (Subgroup.inclusion (show B ⊓ K ≤ K from inf_le_right))
      let δ₀ := Representation.trivial ℂ M₀ ℂ
      let P := fun ν : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries (Chart E) B K m ℓ δ roots ν
      let P₀ := fun ν : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries (Chart E) D F m₀ (ℓ.comp qD) δ₀ roots ν
      let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
        fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
      let : ∀ ν, AddCommGroup (P₀ ν).toSubmodule :=
        fun ν ↦ Submodule.addCommGroup (R := ℂ) (P₀ ν).toSubmodule
      distinguishedComplementarySeries μ (fun ν ↦ (P ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart E) B K m ℓ δ roots ν) =
        distinguishedComplementarySeries (Representation.trivial ℂ F ℂ) (fun ν ↦ (P₀ ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart E) D F m₀ (ℓ.comp qD) δ₀ roots ν) := by
  intro S hLC hS D F M₀ qD qM m₀ hm₀ δ δ₀ P P₀ addP addP₀
  let := hLC
  let := hS
  have hmS := cartanRetraction_mem_identityComponent_of_connected_kernel B (B ⊓ K) inf_le_left m hret
  have h (ν : A →ₗ[ℝ] ℂ) :
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := E) (EK := EK) B K (B ⊓ K) m ℓ δ μ roots ν :=
    hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
      B K (B ⊓ K) rfl hsq hmeet m ℓ hm hℓ hret hmS b k hBK hb hk μ hμ₀ roots ν
  obtain ⟨m₁, hpoint, hCS⟩ := exists_canonicalComplementarySeries_eq_of_distinguished
    B K (B ⊓ K) m ℓ δ μ roots hmS hμ₀ h
  have hsame : m₁ = m₀ := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    have hx := congrArg (fun z : ↥(B ⊓ K) ↦ (z : G)) (DFunLike.congr_fun hm₀ x)
    exact (hpoint x).trans hx.symm
  rw [hsame] at hCS
  exact hCS

end Langlands.RealCoveringGroups
