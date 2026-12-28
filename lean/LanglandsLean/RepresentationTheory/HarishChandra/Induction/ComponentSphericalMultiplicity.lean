import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.ConnectedComponents
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalCompactMultiplicity

/-!
# Identity-component fixed vectors in the original induced representation

The original compact Cartan component condition gives the product of the
compact inducing intersection with the compact identity-component intersection.
The original smooth compact realization then has a one-dimensional fixed space
for the prescribed scalar compact character trivial on that intersection.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

/-- The ambient compact Cartan component condition supplies the product in
the original compact group with its ambient identity-component intersection.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactIntersection_mul_identityComponent_of_meets_components
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B K M : Subgroup G) (hMB : M ≤ B) (hMK : M ≤ K)
    (hmeet : ∀ g : G, ∃ m : M, (m : G) ∈ connectedComponent g) :
    ∀ k : K, ∃ m : B.comap K.subtype,
      ∃ l : (Subgroup.connectedComponentOfOne G).comap K.subtype,
        (m : K) * (l : K) = k := by
  intro k
  obtain ⟨m, s, hms⟩ :=
    exists_mul_identityComponent_of_meets_components M M le_rfl hmeet (k : G)
  have hsK : (s : G) ∈ K := by
    have hs : (s : G) = (m : G)⁻¹ * (k : G) := by
      rw [← hms, inv_mul_cancel_left]
    rw [hs]
    exact K.mul_mem (K.inv_mem (hMK m.property)) k.property
  exact ⟨⟨⟨m, hMK m.property⟩, hMB m.property⟩,
    ⟨⟨s, hsK⟩, s.property⟩, Subtype.ext hms⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original smooth induced representation has a one-dimensional fixed
space for the compact identity-component intersection. The compact product
condition is derived from the original compact Cartan meeting every ambient
component, and the compact realization uses the original inducing action.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem finrank_invariants_smoothFiniteCoinduced_comp_eq_one_of_components
    {EG HG EB HB EK HK G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G] [LieGroup IG ∞ G]
    (B K M : Subgroup G) (hMB : M ≤ B) (hMK : M ≤ K)
    (hmeet : ∀ g : G, ∃ m : M, (m : G) ∈ connectedComponent g)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K] [LieGroup IK ∞ K]
    (σ : Representation ℂ B ℂ)
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ∀ v : ℂ, ContMDiff IB 𝓘(ℝ, ℂ) ∞ (fun p : B ↦ σ p v))
    (μ : Representation ℂ K ℂ)
    (hμ : ∀ v : ℂ, ContMDiff IK 𝓘(ℝ, ℂ) ∞ (fun u : K ↦ μ u v))
    (hμ₀ : ∀ l : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (l : K) = 1)
    (hres : σ.comp (K.subtype.subgroupComap B) = μ.comp (B.comap K.subtype).subtype) :
    let F := smoothFiniteCoinducedSubrepresentation IG K.subtype B.subtype σ
    let L := (Subgroup.connectedComponentOfOne G).comap K.subtype
    Module.finrank ℂ (Representation.invariants
      (k := ℂ) (G := L) (V := F.toSubmodule) (F.toRepresentation.comp L.subtype)) = 1 := by
  dsimp only
  let F := smoothFiniteCoinducedSubrepresentation IG K.subtype B.subtype σ
  let C := B.comap K.subtype
  let L := (Subgroup.connectedComponentOfOne G).comap K.subtype
  let U := smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) C.subtype
    (μ.comp C.subtype)
  obtain ⟨e, _⟩ := exists_equiv_smoothFiniteCoinduced_restriction IG B K IB IK σ
    hi b k hBK hb hk (contMDiff_finiteRepresentation_action σ hσ)
  have e' : Representation.Equiv F.toRepresentation U.toRepresentation := by
    rw [hres] at e
    exact e
  let eL : Representation.Equiv (F.toRepresentation.comp L.subtype)
      (U.toRepresentation.comp L.subtype) :=
    .mk e'.toLinearEquiv (fun l ↦ by
      apply LinearMap.ext
      intro f
      exact e'.toIntertwiningMap.isIntertwining _ _ (l : K) f)
  have hML : ∀ u : K, ∃ c : C, ∃ l : L, (c : K) * (l : K) = u :=
    exists_compactIntersection_mul_identityComponent_of_meets_components B K M hMB hMK hmeet
  have hdim := finrank_invariants_smoothFiniteCoinduced_compact_comp_eq_one
    IK C L μ hML hμ₀ hμ
  exact (finrank_invariants_of_equiv eL).trans hdim

/-- A representation trivial on an open subgroup has smooth orbit maps.
Every orbit map is constant on the corresponding open cosets.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem contMDiff_representation_of_trivial_on_open_subgroup
    {E H K V : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H K] [LieGroup I ∞ K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (L : Subgroup K) (hL : IsOpen (L : Set K)) (μ : Representation ℂ K V)
    (hμL : ∀ l : L, μ (l : K) = 1) (v : V) :
    ContMDiff I 𝓘(ℝ, V) ∞ (fun k : K ↦ μ k v) := by
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  intro x
  have hopen : IsOpen {y : K | x⁻¹ * y ∈ L} :=
    hL.preimage (continuous_const.mul continuous_id)
  have hnear : {y : K | x⁻¹ * y ∈ L} ∈ 𝓝 x :=
    hopen.mem_nhds (by
      change x⁻¹ * x ∈ L
      simpa only [inv_mul_cancel] using L.one_mem)
  apply contMDiffAt_const.congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  have hmap : μ y = μ x := by
    calc
      μ y = μ (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
      _ = μ x * μ (x⁻¹ * y) := map_mul μ _ _
      _ = μ x := by rw [hμL ⟨x⁻¹ * y, hy⟩, mul_one]
  exact congrArg (fun f : Module.End ℂ V ↦ f v) hmap

end Langlands.RealCoveringGroups
