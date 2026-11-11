import LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalComponentPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarDistinguishedRestriction

/-!
# The original restriction with its canonical spherical target

The established original-function restriction is composed with the actual
compact-intersection isomorphism. Its target is the literal normalized
spherical principal series on the ambient identity component. Both the real
inclusion differential and its complexification are retained explicitly.

`Multiplicative A` writes the additive split logarithm multiplicatively.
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
set_option maxHeartbeats 1800000 in
/-- The established distinguished restriction has the literal normalized
spherical principal series on the actual identity component as target.
The compact intersection and finite Cartan are subgroups of that component,
and the infinitesimal comparison uses its own real inclusion differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_canonicalPrincipalSeriesRestriction_of_distinguished
    {EG EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [ChartedSpace EK K]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M ℂ) (μ : Representation ℂ K ℂ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hmS : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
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
    ∃ (eK : L ≃* K₀) (m₀ : D →* M₀)
      (r : GroupLieAlgebra I S ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (c : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      (∀ l : L, (((eK l : K₀) : S) : G) = ((l : K) : G)) ∧
      (∀ d : D, (((m₀ d : M₀) : S) : G) = (m (j d) : G)) ∧
      (∀ X, r X = LieGroups.homLieDifferential (I := I) (J := I) S.subtype X) ∧
      (∀ X, c X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
      (∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X) ∧
      let P₀ := normalizedPrincipalSeries I D K₀ m₀ (logA.comp j)
        (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      ∃ e : Representation.Equiv (P.toRepresentation.comp L.subtype)
          (P₀.toRepresentation.comp eK.toMonoidHom),
        (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
        ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I S) f,
          e (normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν (c X) f) =
            normalizedPrincipalSeriesLieAction I D K₀ m₀ (logA.comp j)
              (Representation.trivial ℂ M₀ ℂ) positiveRoots ν X (e f) := by
  dsimp only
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
  let d := normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
  obtain ⟨eLie, heLie, e, he, hLie, _⟩ := h
  obtain ⟨eK, m₀, heK, hm₀, e₀, he₀, hLie₀⟩ :=
    exists_equiv_canonicalComponentPrincipalSeries I B K M S m logA hmS positiveRoots ν
      (V := ℂ)
  obtain ⟨r, c, hr, hc, htmul⟩ := exists_real_complex_lieEquiv_openSubgroup I S
  refine ⟨eK, m₀, r, c, ?_, hm₀, hr, hc, htmul, e.trans e₀, ?_, ?_⟩
  · intro l
    exact congrArg Subtype.val (heK l)
  · intro f s
    exact (he₀ (e f) s).trans (he f s)
  · intro X f
    have hX : eLie.symm (c X) = X := by
      apply eLie.injective
      change eLie (eLie.symm (c X)) = eLie X
      rw [eLie.apply_symm_apply]
      exact (hc X).trans (heLie X).symm
    have heX := hLie (c X) f
    change e (d (c X) f) =
      differentiatedInducedAction (I := I) i D.subtype σ₀ (eLie.symm (c X)) (e f) at heX
    rw [hX] at heX
    exact (congrArg e₀ heX).trans (hLie₀ X (e f))

end Langlands.RealCoveringGroups
