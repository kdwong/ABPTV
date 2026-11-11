import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarPrincipalSeriesComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCompactMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientComparison

/-!
# The original spherical principal series from its global factors

The original scalar inducing representation is trivial on the compact Borel
intersection because its elements have square one and the original
logarithm is additive. The original smooth compact realization then gives
the spherical constituent for the original infinitesimal action.
-/

noncomputable section

open Topology
open scoped Classical Manifold ContDiff LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

local instance globalSphericalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The same original global factors give smooth local finiteness,
one-dimensional whole-compact invariants and the distinguished spherical
constituent of the original normalized family, for every parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalizedPrincipalSeries_spherical_properties_of_global_factors
    {EG EB EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) P.toRepresentation ∧
      Module.finrank ℂ P.toRepresentation.invariants = 1 ∧
      HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
        P.toRepresentation (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
          (Representation.trivial ℂ M ℂ) positiveRoots ν) := by
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let δ := Representation.trivial ℂ M ℂ
  let μ := Representation.trivial ℂ K ℂ
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  let C := B.comap K.subtype
  let j := K.subtype.subgroupComap B
  let iC : C →* M := (K.subtype.comp C.subtype).codRestrict M (fun x ↦ by
    rw [hM]
    exact ⟨x.property, x.val.property⟩)
  have hsqC (x : C) : x ^ 2 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : M ↦ (y : G)) (hsq (iC x))
  have hres : σ.comp j = μ.comp C.subtype := by
    calc
      σ.comp j = δ.comp (m.comp j) :=
        normalizedInducingRepresentation_comp_of_sq_eq_one m logA δ positiveRoots ν j hsqC
      _ = μ.comp C.subtype := rfl
  have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hσ (v : ℂ) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, ℂ) ∞ (fun y : B ↦ σ y v) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB)
      m logA δ positiveRoots ν hm hlog v
  let : Representation.IsIrreducible (μ.comp C.subtype) :=
    irreducible_complex_line (μ.comp C.subtype)
  have hρ := isSmoothLocallyFinite_smoothFiniteCoinduced
    𝓘(ℝ, EG) 𝓘(ℝ, EK) K.subtype B.subtype σ hi
  have hdim := finrank_invariants_smoothFiniteCoinduced_eq_one
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk hσ hres
  have hD := exists_distinguished_smoothFiniteCoinduced
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk hσ μ
    (fun _ ↦ contMDiff_const) hres
    (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ positiveRoots ν)
  exact ⟨hρ, hdim, hD⟩

end Langlands.RealCoveringGroups
