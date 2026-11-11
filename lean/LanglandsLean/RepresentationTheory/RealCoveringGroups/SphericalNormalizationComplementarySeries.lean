import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalInducingNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSurjectiveRealUnitarity

/-!
# The original complementary-series sets under the normalization identity

The actual logarithm and root identities compare the two literal
normalized spherical families on the original ambient group. The
generated action algebras, their simple quotients, and the actual
real infinitesimal actions remain those of each original family.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped Classical ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance sphericalNormalizationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The two literal original spherical complementary-series sets agree
under the dual Cartan equivalence when the original logarithms and root
normalizations agree. The second family has its own Cartan dual and
distinguished constituents at every parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem sphericalComplementarySeries_preimage_eq_of_equal_logarithms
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
    (positiveRoots : Finset (A₁ →ₗ[ℝ] ℝ))
    (hD : ∀ ν : A₁ →ₗ[ℝ] ℂ,
      let P := normalizedPrincipalSeries I B K m₁ log₁
        (Representation.trivial ℂ M₁ ℂ) positiveRoots ν
      let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
      HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
        P.toRepresentation (normalizedPrincipalSeriesLieAction I B K m₁ log₁
          (Representation.trivial ℂ M₁ ℂ) positiveRoots ν)) :
    let roots₂ := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
    let P := fun ν : A₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m₁ log₁
      (Representation.trivial ℂ M₁ ℂ) positiveRoots ν
    let Q := fun η : A₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m₂ log₂
      (Representation.trivial ℂ M₂ ℂ) roots₂ η
    let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
      fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
    let : ∀ η, AddCommGroup (Q η).toSubmodule :=
      fun η ↦ Submodule.addCommGroup (R := ℂ) (Q η).toSubmodule
    (∀ η : A₂ →ₗ[ℝ] ℂ, HasDistinguishedJointTypeSubquotient
      (Representation.trivial ℂ K ℂ) (Q η).toRepresentation
      (normalizedPrincipalSeriesLieAction I B K m₂ log₂
        (Representation.trivial ℂ M₂ ℂ) roots₂ η)) ∧
    distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
        (fun ν ↦ (P ν).toRepresentation)
        (fun ν ↦ normalizedPrincipalSeriesLieAction I B K m₁ log₁
          (Representation.trivial ℂ M₁ ℂ) positiveRoots ν) =
      (fun ν : A₁ →ₗ[ℝ] ℂ ↦ ν.comp eA.toLinearMap) ⁻¹'
        distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
          (fun η ↦ (Q η).toRepresentation)
          (fun η ↦ normalizedPrincipalSeriesLieAction I B K m₂ log₂
            (Representation.trivial ℂ M₂ ℂ) roots₂ η) := by
  dsimp only
  let L := GroupLieAlgebra I G
  let c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L) := LieEquiv.refl
  let r : L ≃ₗ⁅ℝ⁆ L := LieEquiv.refl
  let q : K →* K := MonoidHom.id K
  let roots₂ := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
  have hcomparison (ν : A₁ →ₗ[ℝ] ℂ) :
      let P := normalizedPrincipalSeries I B K m₁ log₁
        (Representation.trivial ℂ M₁ ℂ) positiveRoots ν
      let Q := normalizedPrincipalSeries I B K m₂ log₂
        (Representation.trivial ℂ M₂ ℂ) roots₂ (ν.comp eA.toLinearMap)
      let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
      let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
      HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
          Q.toRepresentation (normalizedPrincipalSeriesLieAction I B K m₂ log₂
            (Representation.trivial ℂ M₂ ℂ) roots₂ (ν.comp eA.toLinearMap)) ∧
        (IsUnitarizableDistinguishedConstituent P.toRepresentation
            (normalizedPrincipalSeriesLieAction I B K m₁ log₁
              (Representation.trivial ℂ M₁ ℂ) positiveRoots ν)
            (Representation.trivial ℂ K ℂ) ↔
          IsUnitarizableDistinguishedConstituent Q.toRepresentation
            (normalizedPrincipalSeriesLieAction I B K m₂ log₂
              (Representation.trivial ℂ M₂ ℂ) roots₂ (ν.comp eA.toLinearMap))
            (Representation.trivial ℂ K ℂ)) := by
    dsimp only
    let P := normalizedPrincipalSeries I B K m₁ log₁
      (Representation.trivial ℂ M₁ ℂ) positiveRoots ν
    let Q := normalizedPrincipalSeries I B K m₂ log₂
      (Representation.trivial ℂ M₂ ℂ) roots₂ (ν.comp eA.toLinearMap)
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    let dP := normalizedPrincipalSeriesLieAction I B K m₁ log₁
      (Representation.trivial ℂ M₁ ℂ) positiveRoots ν
    let dQ := normalizedPrincipalSeriesLieAction I B K m₂ log₂
      (Representation.trivial ℂ M₂ ℂ) roots₂ (ν.comp eA.toLinearMap)
    obtain ⟨e, _, he⟩ := exists_equiv_sphericalPrincipalSeries_of_equal_logarithms
      I B K m₁ m₂ log₁ log₂ eA hlog positiveRoots ν
    have hei (X : ℂ ⊗[ℝ] L) (v : Q.toSubmodule) :
        e.symm (dQ X v) = dP (c X) (e.symm v) := by
      apply e.injective
      change e (e.symm (dQ X v)) = e (dP (c X) (e.symm v))
      simpa only [dP, dQ, c, LieEquiv.refl_apply, e.apply_symm_apply] using (he X (e.symm v)).symm
    have hDQ := (hasDistinguishedJointTypeSubquotient_trivial_iff_of_surjective_intertwining_equiv
      Q.toRepresentation dQ P.toRepresentation dP q Function.surjective_id
      c.toLieHom c.surjective e.symm hei).mpr (hD ν)
    have hU := isUnitarizableDistinguishedConstituent_iff_of_surjective_real_intertwining_equiv
      Q.toRepresentation dQ P.toRepresentation dP q Function.surjective_id
      r c (fun _ _ ↦ rfl) e.symm hei (hD ν)
    exact ⟨hDQ, hU.symm⟩
  constructor
  · intro η
    let ν := η.comp eA.symm.toLinearMap
    have hη : ν.comp eA.toLinearMap = η := by
      ext X
      exact congrArg η (eA.symm_apply_apply X)
    exact hη ▸ (hcomparison ν).1
  · ext ν
    exact (hcomparison ν).2

end Langlands.RealCoveringGroups
