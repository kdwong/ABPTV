import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction

/-!
# Equality of the original spherical inducing normalizations

The trivial finite Cartan action makes its original retraction irrelevant
to the inducing operator. The original logarithms, roots and parameters
are compared through the stated actual Cartan coordinate equivalence.
Equality of these original inducing representations identifies the
original smooth finite functions and their actual infinitesimal actions.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The spherical inducing operators agree under the actual logarithm
coordinate identity. The two original finite Cartan retractions can have
different codomains.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalizedInducingRepresentation_trivial_eq_of_logarithms
    {B M₁ M₂ A₁ A₂ : Type*} [Group B] [Group M₁] [Group M₂]
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    (m₁ : B →* M₁) (m₂ : B →* M₂)
    (log₁ : B →* Multiplicative A₁) (log₂ : B →* Multiplicative A₂)
    (eA : A₂ ≃ₗ[ℝ] A₁)
    (hlog : ∀ b, eA (log₂ b).toAdd = (log₁ b).toAdd)
    (positiveRoots : Finset (A₁ →ₗ[ℝ] ℝ)) (ν : A₁ →ₗ[ℝ] ℂ) :
    normalizedInducingRepresentation m₁ log₁ (Representation.trivial ℂ M₁ ℂ)
        positiveRoots ν =
      normalizedInducingRepresentation m₂ log₂ (Representation.trivial ℂ M₂ ℂ)
        (positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)) (ν.comp eA.toLinearMap) := by
  have hinj : Function.Injective (fun α : A₁ →ₗ[ℝ] ℝ ↦ α.comp eA.toLinearMap) := by
    intro α β h
    apply LinearMap.ext
    intro X
    obtain ⟨Y, rfl⟩ := eA.surjective X
    exact DFunLike.congr_fun h Y
  have hsum (X : A₂) :
      (∑ α ∈ positiveRoots.image (fun α : A₁ →ₗ[ℝ] ℝ ↦ α.comp eA.toLinearMap), α) X =
        (∑ α ∈ positiveRoots, α) (eA X) := by
    rw [Finset.sum_image hinj.injOn]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply MonoidHom.ext
  intro b
  apply LinearMap.ext
  intro v
  change Complex.exp ((ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
      (∑ α ∈ positiveRoots, α)) (log₁ b).toAdd) • v =
    Complex.exp ((ν.comp eA.toLinearMap + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
      (∑ α ∈ positiveRoots.image (fun α ↦ α.comp eA.toLinearMap), α))
        (log₂ b).toAdd) • v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    hsum, ← hlog b, LinearEquiv.coe_coe]

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the actual inducing representations identifies the
original smooth finite functions and actual differentiated translations.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_differentiatedInduction_of_equal_inducing
    {E H G K B V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [Monoid K] [Monoid B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (i : K →* G) (j : B →* G) (σ τ : Representation ℂ B V) (hστ : σ = τ) :
    let P := smoothFiniteCoinducedSubrepresentation I i j σ
    let Q := smoothFiniteCoinducedSubrepresentation I i j τ
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    ∃ e : Representation.Equiv P.toRepresentation Q.toRepresentation,
      (∀ f g, (e f).val.val g = f.val.val g) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
        e (differentiatedInducedAction (I := I) i j σ X f) =
          differentiatedInducedAction (I := I) i j τ X (e f) := by
  subst τ
  exact ⟨Representation.Equiv.refl _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The actual logarithm coordinate identity gives an original-function
equivalence of the two literal spherical principal series. Both original
finite Cartan projections remain in their original normalized definitions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_sphericalPrincipalSeries_of_equal_logarithms
    {E H G M₁ M₂ A₁ A₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [Group M₁] [Group M₂]
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    (B K : Subgroup G) (m₁ : B →* M₁) (m₂ : B →* M₂)
    (log₁ : B →* Multiplicative A₁) (log₂ : B →* Multiplicative A₂)
    (eA : A₂ ≃ₗ[ℝ] A₁)
    (hlog : ∀ b, eA (log₂ b).toAdd = (log₁ b).toAdd)
    (positiveRoots : Finset (A₁ →ₗ[ℝ] ℝ)) (ν : A₁ →ₗ[ℝ] ℂ) :
    let roots₂ := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
    let ν₂ := ν.comp eA.toLinearMap
    let P := normalizedPrincipalSeries I B K m₁ log₁
      (Representation.trivial ℂ M₁ ℂ) positiveRoots ν
    let Q := normalizedPrincipalSeries I B K m₂ log₂
      (Representation.trivial ℂ M₂ ℂ) roots₂ ν₂
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    ∃ e : Representation.Equiv P.toRepresentation Q.toRepresentation,
      (∀ f g, (e f).val.val g = f.val.val g) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
        e (normalizedPrincipalSeriesLieAction I B K m₁ log₁
          (Representation.trivial ℂ M₁ ℂ) positiveRoots ν X f) =
          normalizedPrincipalSeriesLieAction I B K m₂ log₂
            (Representation.trivial ℂ M₂ ℂ) roots₂ ν₂ X (e f) := by
  have hσ := normalizedInducingRepresentation_trivial_eq_of_logarithms
    m₁ m₂ log₁ log₂ eA hlog positiveRoots ν
  exact exists_equiv_differentiatedInduction_of_equal_inducing I K.subtype B.subtype
    _ _ hσ

end Langlands.RealCoveringGroups
