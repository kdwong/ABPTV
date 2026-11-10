import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Principal-series restriction from the Cartan component conditions

The compact Cartan component theorem supplies the product with the ambient
identity component. The finite inducing projection preserves that component,
so a Cartan action trivial there becomes trivial on the entire inducing
intersection. Restriction retains the original split logarithm, parameter,
half-sum, and the complexification of the actual inclusion differential.

The multiplicative notation on the additive Cartan parameter space expresses
the additive split logarithm as a homomorphism of multiplicatively written groups.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

/-- Restriction of the original normalized inducing functions to the actual
identity component is an isomorphism commuting with the compact intersection
and the original complex Lie algebra. The Lie algebra comparison is the
complexification of the actual inclusion differential. The logarithm,
parameter, and half-sum in the two spaces are the same.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
def HasNormalizedPrincipalSeriesIdentityComponentRestriction
    {E G V A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V) (positiveRoots : Finset (A →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) : Prop :=
  let I := 𝓘(ℝ, E)
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let D := B.comap S.subtype
  let L := S.comap K.subtype
  let i := K.subtype.subgroupComap S
  let b := S.subtype.subgroupComap B
  let σ₀ := normalizedInducingRepresentation (m.comp b) (logA.comp b)
    (Representation.trivial ℂ M V) positiveRoots ν
  let F₀ := smoothFiniteCoinducedSubrepresentation I i D.subtype σ₀
  let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
  ∃ eLie : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
    (∀ X, eLie X = TensorProduct.map LinearMap.id
      (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
    ∃ e : Representation.Equiv (P.toRepresentation.comp L.subtype) F₀.toRepresentation,
      (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
      ∀ (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
        e (normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν Z f) =
          differentiatedInducedAction (I := I) i D.subtype σ₀ (eLie.symm Z) (e f)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original Cartan component conditions give restriction of the
normalized principal series to the identity component with trivial finite
Cartan part. The same logarithm, parameter, and positive-root half-sum are
retained. The actual complexified inclusion differential identifies the Lie
actions, and the equivalence is restriction of the original functions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_normalizedPrincipalSeries_identityComponent_of_cartan_components
    {E G V A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) [CompactSpace K] (hMB : M ≤ B)
    (hmeet : ∀ g : G, ∃ x : M, (x : G) ∈ connectedComponent g) :
    let I := 𝓘(ℝ, E)
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    let S := Subgroup.connectedComponentOfOne G
    ∀ (m : B →* M),
      (∀ b : B, (b : G) ∈ S → (m b : G) ∈ S) →
      ∀ (logA : B →* Multiplicative A) (δ : Representation ℂ M V),
        (∀ x : M, (x : G) ∈ S → δ x = 1) →
        ∀ (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ),
          let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
          let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
          let D := B.comap S.subtype
          let L := S.comap K.subtype
          let i := K.subtype.subgroupComap S
          let b := S.subtype.subgroupComap B
          let σ₀ := normalizedInducingRepresentation (m.comp b) (logA.comp b)
            (Representation.trivial ℂ M V) positiveRoots ν
          let F₀ := smoothFiniteCoinducedSubrepresentation I i D.subtype σ₀
          let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
          ∃ eLie : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆
              (ℂ ⊗[ℝ] GroupLieAlgebra I G),
            (∀ X, eLie X = TensorProduct.map LinearMap.id
              (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
            ∃ e : Representation.Equiv (P.toRepresentation.comp L.subtype) F₀.toRepresentation,
              (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
              ∀ (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
                e (normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν Z f) =
                  differentiatedInducedAction (I := I) i D.subtype σ₀ (eLie.symm Z) (e f) := by
  dsimp only
  let I := 𝓘(ℝ, E)
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let S := Subgroup.connectedComponentOfOne G
  intro m hm logA δ hδ positiveRoots ν
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  have hprod := exists_mul_identityComponent_of_meets_components B M hMB hmeet
  have hδB (x : B.comap S.subtype) : δ (m (S.subtype.subgroupComap B x)) = 1 := by
    apply hδ
    apply hm
    exact x.val.property
  exact exists_equiv_normalizedPrincipalSeries_commonLieAlgebra I S B K hprod
    m logA δ positiveRoots ν hδB

/-- The compact Cartan component and character hypotheses imply equivariance
of restriction to the actual identity component, for the same normalized
inducing data.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasNormalizedPrincipalSeriesIdentityComponentRestriction_of_cartan_components
    {E G V A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) [CompactSpace K] (hMB : M ≤ B)
    (hmeet : ∀ g : G, ∃ x : M, (x : G) ∈ connectedComponent g)
    (m : B →* M)
    (hm : ∀ b : B, (b : G) ∈ connectedComponent (1 : G) →
      (m b : G) ∈ connectedComponent (1 : G))
    (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (hδ : ∀ x : M, (x : G) ∈ connectedComponent (1 : G) → δ x = 1)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    HasNormalizedPrincipalSeriesIdentityComponentRestriction
      (E := E) B K M m logA δ positiveRoots ν := by
  exact exists_equiv_normalizedPrincipalSeries_identityComponent_of_cartan_components
    (E := E) B K M hMB hmeet m hm logA δ hδ positiveRoots ν

/-- On a subgroup of exponent dividing two, the additive split logarithm
vanishes. Thus the original normalized inducing action restricts to the
prescribed finite Cartan action, at every parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalizedInducingRepresentation_comp_of_sq_eq_one
    {B M C A V : Type*} [Group B] [Group M] [Group C]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℂ V]
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (i : C →* B) (hsq : ∀ x : C, x ^ 2 = 1) :
    (normalizedInducingRepresentation m logA δ positiveRoots ν).comp i =
      δ.comp (m.comp i) := by
  apply normalizedInducingRepresentation_comp m logA δ positiveRoots ν i
  apply MonoidHom.ext
  intro x
  change (logA (i x)).toAdd = 0
  have hpow : logA (i x) ^ 2 = 1 := by
    simpa only [map_pow, map_one] using congrArg (fun c : C ↦ logA (i c)) (hsq x)
  have htwo : (2 : ℝ) • (logA (i x)).toAdd = 0 := by
    rw [two_smul]
    simpa only [toAdd_pow, toAdd_one, two_nsmul] using
      congrArg Multiplicative.toAdd hpow
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

end Langlands.RealCoveringGroups
