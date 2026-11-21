import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyConnectedSubgroupLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanPullback

/-! # Inducing, compact, and Cartan data on the factor coverings -/

noncomputable section

open LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- A positive inducing subgroup that is simply connected lifts to a
connected subgroup. Its product with the full compact inverse image
is the entire covering factor.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_connected_positive_factor_of_covering
    {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (U K : Subgroup H) [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (hUK : ∀ x : H, ∃ u : U, ∃ k : K, (u : H) * (k : H) = x) :
    ∃ S : Subgroup G, ConnectedSpace S ∧ S.map p = U ∧
      ∀ x : G, ∃ u : S, ∃ k : K.comap p, (u : G) * (k : G) = x := by
  let q := p.subgroupComap U
  obtain ⟨s, ⟨hs, hps, _⟩, _⟩ := existsUnique_covering_section_of_simplyConnected q
    (hp.restrictPreimage (U : Set H))
  let g := (U.comap p).subtype.comp s
  let S := g.range
  have hg : Continuous g := continuous_subtype_val.comp hs
  have hproj (u : U) : p (g u) = (u : H) :=
    congrArg (fun v : U ↦ (v : H)) (DFunLike.congr_fun hps u)
  have hS : ConnectedSpace S :=
    isConnected_iff_connectedSpace.mp (isConnected_range hg)
  have hSU : S.map p = U := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [hproj]
      exact u.property
    · intro hx
      exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hproj ⟨x, hx⟩⟩
  refine ⟨S, hS, hSU, ?_⟩
  intro x
  obtain ⟨u, k, hx⟩ := hUK (p x)
  have hk : (g u)⁻¹ * x ∈ K.comap p := by
    change p ((g u)⁻¹ * x) ∈ K
    rw [map_mul, map_inv, hproj, ← hx, inv_mul_cancel_left]
    exact k.property
  exact ⟨⟨g u, ⟨u, rfl⟩⟩, ⟨(g u)⁻¹ * x, hk⟩, mul_inv_cancel_left (g u) x⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a Cartan along a smooth covering preserves its Cartan
property and its compact centralizer identity. The exponential subgroup
of the inverse image maps onto the original exponential subgroup.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem leviFactor_cartan_geometry_of_covering
    {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [IsTopologicalGroup G] [T2Space G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup (Chart F) ∞ H] [T2Space H]
    (p : G →* H) [Finite p.ker] (hp : IsLocalDiffeomorph (Chart E) (Chart F) ∞ p)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart F) H)) [a.IsCartanSubalgebra]
    (B K : Subgroup H) :
    let d := homLieHom p hp.contMDiff
    let b := a.comap d
    let A := exponentialSubgroup (M := Chart F) a.toSubmodule
    let A' := exponentialSubgroup (M := Chart E) b.toSubmodule
    B ⊓ K = Subgroup.centralizer (A : Set H) ⊓ K →
    b.IsCartanSubalgebra ∧ A'.map p = A ∧
      B.comap p ⊓ K.comap p = Subgroup.centralizer (A' : Set G) ⊓ K.comap p := by
  intro d b A A' hM
  have hd : Function.Bijective d := ((hp (1 : G)).mfderivToContinuousLinearEquiv (by simp)).bijective
  let e := LieEquiv.ofBijective d hd
  have hb : b.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv e a
  have hlin : b.toSubmodule.map d.toLinearMap = a.toSubmodule := by
    change (a.toSubmodule.comap d.toLinearMap).map d.toLinearMap = a.toSubmodule
    exact Submodule.map_comap_eq_of_surjective hd.surjective _
  have hmap : A'.map p = A :=
    (map_exponentialSubgroup_eq_of_differential p hp.contMDiff b.toSubmodule).trans
      (congrArg (exponentialSubgroup (M := Chart F) (G := H)) hlin)
  have hconn : ConnectedSpace A' :=
    isConnected_iff_connectedSpace.mp (isPathConnected_exponentialSubgroup (M := Chart E)
      b.toSubmodule).isConnected
  let : ConnectedSpace A' := hconn
  refine ⟨hb, hmap, comap_inducing_inf_compact_eq_centralizer_inf p B K A' ?_⟩
  change B ⊓ K = Subgroup.centralizer (↑(A'.map p) : Set H) ⊓ K
  rwa [hmap]

end Langlands.RealCoveringGroups
