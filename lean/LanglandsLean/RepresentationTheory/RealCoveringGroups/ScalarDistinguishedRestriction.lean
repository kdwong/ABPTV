import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarPrincipalSeriesRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionEquivalence

/-!
# Distinguished spherical restriction of the original scalar principal series

The original normalized inducing functions restrict to the actual identity
component. The same restriction identifies every representative of the
prescribed distinguished constituent with every spherical representative,
intertwining the actual compact and common complex Lie actions. The
unitarizability comparison concerns those same original constituents.
-/

/-!
## Conversion glossary

`Multiplicative A` writes the additive split logarithm as a homomorphism of
multiplicatively written groups. The inducing exponential evaluates its
underlying additive value through `Multiplicative.toAdd`.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual normalized restriction identifies the original principal
series and its distinguished constituent with the spherical series and
constituent on the actual identity component. The fixed spaces, compact
smoothness, representative isomorphisms, and distinguished unitarity
comparison use the original function spaces and inclusion differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
def HasSphericalDistinguishedPrincipalSeriesRestriction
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
    let I := 𝓘(ℝ, EG)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let L := S.comap K.subtype
    let : Fact (IsOpen (L : Set K)) :=
      ⟨isOpen_connectedComponent.preimage continuous_subtype_val⟩
    let D := B.comap S.subtype
    let i := K.subtype.subgroupComap S
    let j := S.subtype.subgroupComap B
    let σ₀ := normalizedInducingRepresentation (m.comp j) (logA.comp j)
      (Representation.trivial ℂ M ℂ) positiveRoots ν
    let F₀ := smoothFiniteCoinducedSubrepresentation I i D.subtype σ₀
    let : AddCommGroup F₀.toSubmodule := Submodule.addCommGroup (R := ℂ) F₀.toSubmodule
    let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
    ∃ eLie : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
      (∀ X, eLie X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
      let : LieRing (Module.End ℂ F₀.toSubmodule) := LieRing.ofAssociativeRing
      let d₀ := (differentiatedInducedAction (I := I) i D.subtype σ₀).comp eLie.symm.toLieHom
      ∃ e : Representation.Equiv (P.toRepresentation.comp L.subtype) F₀.toRepresentation,
        (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
        (∀ Z f, e (d Z f) = d₀ Z (e f)) ∧
        HasScalarPrincipalSeriesComponentProperties (EG := EG) (EK := EK)
          B K M m logA δ μ positiveRoots ν ∧
        IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) (K := L) (V := F₀.toSubmodule)
          F₀.toRepresentation ∧
        Module.finrank ℂ (Representation.invariants
          (k := ℂ) (G := L) (V := F₀.toSubmodule) F₀.toRepresentation) = 1 ∧
        HasDistinguishedJointTypeSubquotient
          (K := L) (g := ℂ ⊗[ℝ] GroupLieAlgebra I G) (U := ℂ) (W := F₀.toSubmodule)
          (Representation.trivial ℂ L ℂ) F₀.toRepresentation d₀ ∧
        (IsUnitarizableDistinguishedConstituent
          (K := K) (L := GroupLieAlgebra I G) (V := P.toSubmodule) (U := ℂ)
          P.toRepresentation d μ ↔
        IsUnitarizableDistinguishedConstituent
          (K := L) (L := GroupLieAlgebra I G) (V := F₀.toSubmodule) (U := ℂ)
          F₀.toRepresentation d₀ (Representation.trivial ℂ L ℂ)) ∧
        HasDistinguishedSubquotientRestrictionEquivalences
          (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra I G)
          (V := P.toSubmodule) (W := F₀.toSubmodule) (U := ℂ)
          P.toRepresentation d L F₀.toRepresentation d₀ μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The original Cartan retraction and global factors give the full spherical
restriction, including explicit equivalences of the original distinguished
subquotients and their differentiated actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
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
    (hmcomp : ∀ y : B, (y : G) ∈ Subgroup.connectedComponentOfOne G →
      (m y : G) ∈ Subgroup.connectedComponentOfOne G)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (μ : Representation ℂ K ℂ)
    (hμ₀ : ∀ l : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (l : K) = 1)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let δ := μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right))
    HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG) (EK := EK)
      B K M m logA δ μ positiveRoots ν := by
  dsimp only [HasSphericalDistinguishedPrincipalSeriesRestriction]
  let I := 𝓘(ℝ, EG)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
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
  have hMK : M ≤ K := hM.le.trans inf_le_right
  let δ := μ.comp (Subgroup.inclusion hMK)
  let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let d := normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
  have hprops := hasScalarPrincipalSeriesComponentProperties_of_cartan_retraction
    B K M hM hsq hmeet m logA hm hlog hret b k hBK hb hk μ hμ₀ positiveRoots ν
  obtain ⟨eLie, heLie, e, he, hLie, hπ, hdimπ, hDπ, hU⟩ :=
    exists_normalizedPrincipalSeries_component_constituent_comparison
      B K M hM hsq hmeet m logA hm hlog hret hmcomp b k hBK hb hk μ hμ₀ positiveRoots ν
  let D := B.comap S.subtype
  let i := K.subtype.subgroupComap S
  let j := S.subtype.subgroupComap B
  let σ₀ := normalizedInducingRepresentation (m.comp j) (logA.comp j)
    (Representation.trivial ℂ M ℂ) positiveRoots ν
  let F₀ := smoothFiniteCoinducedSubrepresentation I i D.subtype σ₀
  let : AddCommGroup F₀.toSubmodule := Submodule.addCommGroup (R := ℂ) F₀.toSubmodule
  let : LieRing (Module.End ℂ F₀.toSubmodule) := LieRing.ofAssociativeRing
  let d₀ := (differentiatedInducedAction (I := I) i D.subtype σ₀).comp eLie.symm.toLieHom
  refine ⟨eLie, heLie, e, he, hLie, hprops, hπ, hdimπ, hDπ, hU, ?_⟩
  let adj (u : K) (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (LieGroups.lieAdjoint (I := I) (u : G)).toLinearMap Z
  have hcov (u : K) (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) (v : P.toSubmodule) :
      P.toRepresentation u (d Z v) = d (adj u Z) (P.toRepresentation u v) :=
    differentiatedInducedAction_covariant K.subtype B.subtype
      (normalizedInducingRepresentation m logA δ positiveRoots ν) u Z v
  have hμL (u : L) (v : ℂ) : μ (u : K) v = v := by
    rw [hμ₀ u, Module.End.one_apply]
  exact hasDistinguishedSubquotientRestrictionEquivalences_of_restriction_equiv
    (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (V := P.toSubmodule) (W := F₀.toSubmodule) (U := ℂ) (I := 𝓘(ℝ, EK))
    P.toRepresentation d L F₀.toRepresentation d₀ μ adj hcov e hLie hπ hdimπ hμL

end Langlands.RealCoveringGroups
