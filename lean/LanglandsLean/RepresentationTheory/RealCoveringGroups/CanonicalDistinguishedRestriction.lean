import LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalPrincipalSeriesRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionUnitarity

/-!
# Distinguished restriction to the canonical spherical series

The actual normalized principal-series restriction is combined with the
canonical target's distinguished constituent and comparison of every
original simple quotient representative. The compact map is the actual
intersection interchange and the complex Lie map is the inverse of the
complexified real inclusion differential.

`Multiplicative A` writes the additive split logarithm multiplicatively.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance canonicalDistinguishedRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The actual original restriction has the canonical spherical principal
series and its nonvacuous distinguished constituent as target. Every pair
of original prescribed-type and canonical spherical quotient representatives
is explicitly identified through the actual compact and Lie maps.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_canonicalDistinguishedRestriction_of_distinguished
    {EG EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) [CompactSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M ℂ) (μ : Representation ℂ K ℂ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hmS : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    (hμ₀ : ∀ l : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (l : K) = 1)
    (h : HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG) (EK := EK)
      B K M m logA δ μ positiveRoots ν) :
    let I := 𝓘(ℝ, EG)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let D := B.comap S.subtype
    let L := S.comap K.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
    ∃ (eK : L ≃* K₀) (m₀ : D →* M₀)
      (r : GroupLieAlgebra I S ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (c : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      (∀ l : L, (((eK l : K₀) : S) : G) = ((l : K) : G)) ∧
      (∀ y : D, (((m₀ y : M₀) : S) : G) = (m (j y) : G)) ∧
      (∀ X, r X = LieGroups.homLieDifferential (I := I) (J := I) S.subtype X) ∧
      (∀ X, c X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
      (∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X) ∧
      let P₀ := normalizedPrincipalSeries I D K₀ m₀ (logA.comp j)
        (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      let d₀ := normalizedPrincipalSeriesLieAction I D K₀ m₀ (logA.comp j)
        (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
      ∃ e : Representation.Equiv (P.toRepresentation.comp L.subtype)
          (P₀.toRepresentation.comp eK.toMonoidHom),
        (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I S) f, e (d (c X) f) = d₀ X (e f)) ∧
        HasDistinguishedJointTypeSubquotient
          (Representation.trivial ℂ K₀ ℂ) P₀.toRepresentation d₀ ∧
        HasDistinguishedSubquotientRestrictionComparison P.toRepresentation d L
          P₀.toRepresentation d₀ eK.toMonoidHom c.symm.toLieHom μ ∧
        (IsUnitarizableDistinguishedConstituent P.toRepresentation d μ ↔
          IsUnitarizableDistinguishedConstituent P₀.toRepresentation d₀
            (Representation.trivial ℂ K₀ ℂ)) := by
  dsimp only
  let I := 𝓘(ℝ, EG)
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
  let S := Subgroup.connectedComponentOfOne G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let L := S.comap K.subtype
  have hLopen : IsOpen (L : Set K) :=
    isOpen_connectedComponent.preimage continuous_subtype_val
  let : Fact (IsOpen (L : Set K)) := ⟨hLopen⟩
  have hLclosed : IsClosed (L : Set K) :=
    isClosed_connectedComponent.preimage continuous_subtype_val
  let : CompactSpace L := isCompact_iff_compactSpace.mp hLclosed.isCompact
  let : S.Normal := connectedComponentOfOne_normal G
  let : L.Normal := inferInstance
  let : Finite (K ⧸ L) := Subgroup.quotient_finite_of_isOpen L hLopen
  let : L.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  let D := B.comap S.subtype
  let K₀ := K.comap S.subtype
  let M₀ := M.comap S.subtype
  let j := S.subtype.subgroupComap B
  let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let d := normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
  obtain ⟨eK, m₀, r, c, heK, hm₀, hr, hc, htmul, e, he, hLie⟩ :=
    exists_canonicalPrincipalSeriesRestriction_of_distinguished B K M m logA δ μ
      positiveRoots ν hmS h
  obtain ⟨_, _, eOld, _, _, hprops, hπOld, hdimOld, _⟩ := h
  have hρ := hπOld.of_injective eOld.toIntertwiningMap eOld.injective
  have hdimρ := (finrank_invariants_of_equiv eOld).trans hdimOld
  let P₀ := normalizedPrincipalSeries I D K₀ m₀ (logA.comp j)
    (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
  let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
  let d₀ := normalizedPrincipalSeriesLieAction I D K₀ m₀ (logA.comp j)
    (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
  have hπ := hρ.of_surjective e.toIntertwiningMap e.surjective
  have hdimπ := (finrank_invariants_of_equiv e).symm.trans hdimρ
  have hD := hasDistinguishedJointTypeSubquotient_trivial_of_surjective_comp
    P₀.toRepresentation d₀ eK.toMonoidHom eK.surjective hπ hdimπ
  let adj (u : K) (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (LieGroups.lieAdjoint (I := I) (u : G)).toLinearMap Z
  have hcov (u : K) (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) (v : P.toSubmodule) :
      P.toRepresentation u (d Z v) = d (adj u Z) (P.toRepresentation u v) :=
    differentiatedInducedAction_covariant K.subtype B.subtype
      (normalizedInducingRepresentation m logA δ positiveRoots ν) u Z v
  have hμL (u : L) (v : ℂ) : μ (u : K) v = v := by
    rw [hμ₀ u, Module.End.one_apply]
  have hLie' (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) (v : P.toSubmodule) :
      e (d Z v) = d₀ (c.symm Z) (e v) := by
    simpa only [c.apply_symm_apply] using hLie (c.symm Z) v
  have hcomp := hasDistinguishedSubquotientRestrictionComparison_of_surjective_restriction_equiv
    (I := 𝓘(ℝ, EK)) P.toRepresentation d L P₀.toRepresentation d₀
    eK.toMonoidHom c.symm.toLieHom μ eK.surjective c.symm.surjective
    adj hcov e hLie' hρ hdimρ hμL
  have hDsource : HasDistinguishedJointTypeSubquotient μ P.toRepresentation d := hprops.2.2
  have hU := isUnitarizableDistinguishedConstituent_iff_of_real_restriction_comparison
    P.toRepresentation d L P₀.toRepresentation d₀ μ eK.toMonoidHom eK.surjective
    r c htmul (fun u : K ↦ (LieGroups.lieAdjoint (I := I) (u : G)).toLinearMap)
    hcov hDsource hD hcomp
  exact ⟨eK, m₀, r, c, heK, hm₀, hr, hc, htmul, e, he, hLie, hD, hcomp, hU⟩

end Langlands.RealCoveringGroups
