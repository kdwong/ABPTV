import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.VectorGroupHom
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.ConnectedComponents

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


attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

/-- Restriction of the original normalized inducing functions to the actual
identity component is an isomorphism commuting with the compact intersection
and the original complex Lie algebra. The Lie algebra comparison is the
complexification of the actual inclusion differential. The logarithm,
parameter, and half-sum in the two spaces are the same.

Blueprint: harish_chandra.induced_actions, unitary_shimura.linear_pseudospherical_criteria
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
  let I := 𝓘(ℝ, E)
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  have hprod := exists_mul_identityComponent_of_meets_components B M hMB hmeet
  have hδB (x : B.comap S.subtype) : δ (m (S.subtype.subgroupComap B x)) = 1 := by
    apply hδ
    apply hm
    exact x.val.property
  exact exists_equiv_normalizedPrincipalSeries_commonLieAlgebra I S B K hprod
    m logA δ positiveRoots ν hδB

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
  exact MonoidHom.ext fun x ↦ vectorGroupHom_eq_one_of_sq_eq_one (logA.comp i) (hsq x)

end Langlands.RealCoveringGroups
