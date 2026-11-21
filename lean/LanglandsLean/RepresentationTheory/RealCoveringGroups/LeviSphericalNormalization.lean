import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelRootSigns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalInducingNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointSubquotientDescent

/-! # Comparison of the two normalized spherical families of a linear Levi factor -/

noncomputable section

open LieAlgebra LieModule Topology
open scoped Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- For the same Borel and compact subgroups, the two spherical
unitarizability tests agree in the specified Cartan coordinates
when the two positive systems describe the Borel differential image
and the logarithms have the prescribed full Cartan differentials.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem sphericalComplementarySeries_eq_of_borel_normalizations
    {G E EB A₁ A₂ R M₁ M₂ : Type*}
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
    [NormedAddCommGroup A₂] [NormedSpace ℝ A₂] [FiniteDimensional ℝ A₂]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [Group M₁] [Group M₂]
    (B K : Subgroup G) [IsTopologicalGroup B] [T2Space B]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B] [Finite (B ⧸ Subgroup.connectedComponentOfOne B)]
    (ρ : B →* Rˣ) (hρ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, R) ∞ ρ)
    (hρd : Function.Injective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, R)) ρ))
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ B.subtype)
    (hBd : Function.Injective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, E)) B.subtype))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) [a.IsCartanSubalgebra] (H₁ H₂ : a)
    (hImage : ∀ H ∈ ({H₁, H₂} : Set a),
      (LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, E)) B.subtype).toLinearMap.range =
        a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (c₁ : a ≃ₗ[ℝ] A₁) (c₂ : a ≃ₗ[ℝ] A₂)
    (m₁ : B →* M₁) (m₂ : B →* M₂)
    (log₁ : B →* Multiplicative A₁) (log₂ : B →* Multiplicative A₂)
    (hs₁ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A₁) ∞ (fun b ↦ (log₁ b).toAdd))
    (hs₂ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A₂) ∞ (fun b ↦ (log₂ b).toAdd)) :
    let j := LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, E)) B.subtype
    (∀ (X : GroupLieAlgebra 𝓘(ℝ, EB) B) (hX : j X ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A₁) (fun b ↦ (log₁ b).toAdd) 1 X = c₁ ⟨j X, hX⟩) →
    (∀ (X : GroupLieAlgebra 𝓘(ℝ, EB) B) (hX : j X ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A₂) (fun b ↦ (log₂ b).toAdd) 1 X = c₂ ⟨j X, hX⟩) →
    let F := c₂.symm.trans c₁
    let roots₁ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H₁)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
    let roots₂ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H₂)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
    let P := fun ν : A₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, E) B K m₁ log₁
      (Representation.trivial ℂ M₁ ℂ) roots₁ ν
    let Q := fun η : A₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, E) B K m₂ log₂
      (Representation.trivial ℂ M₂ ℂ) roots₂ η
    let : ∀ ν, AddCommGroup (P ν).toSubmodule := fun ν ↦ Submodule.addCommGroup (P ν).toSubmodule
    let : ∀ η, AddCommGroup (Q η).toSubmodule := fun η ↦ Submodule.addCommGroup (Q η).toSubmodule
    distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
        (fun ν ↦ (P ν).toRepresentation)
        (fun ν ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m₁ log₁
          (Representation.trivial ℂ M₁ ℂ) roots₁ ν) =
      (fun ν : A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
        distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
          (fun η ↦ (Q η).toRepresentation)
          (fun η ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m₂ log₂
            (Representation.trivial ℂ M₂ ℂ) roots₂ η) := by
  intro j hCartan₁ hCartan₂ F roots₁ roots₂
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  have hH₁ := hImage H₁ (by simp)
  have hH₂ := hImage H₂ (by simp)
  have hsign := positive_root_signs_of_positiveRootSpaceSum_eq a H₁ H₂ (hH₁.symm.trans hH₂)
  have hpositive : (Finset.univ.filter fun α : a.root ↦ 0 < α.1 H₁) =
      Finset.univ.filter fun α : a.root ↦ 0 < α.1 H₂ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsign α]
  have hroots : roots₂ = roots₁.image (fun α ↦ α.comp F.toLinearMap) := by
    dsimp only [roots₁, roots₂]
    rw [Finset.image_image, hpositive]
    apply Finset.image_congr
    intro α _
    ext x
    change α.1 (c₂.symm x) = α.1 (c₁.symm (c₁ (c₂.symm x)))
    exact congrArg α.1 (c₁.symm_apply_apply (c₂.symm x)).symm
  let eA := F.toContinuousLinearEquiv
  have hlog : ∀ b : B, F (log₂ b).toAdd = (log₁ b).toAdd := by
    let i := LieGroups.homLieHom B.subtype hB
    have hi : Function.Injective i := hBd
    have himage : i.toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H₁}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) :=
      hH₁
    have hdiff (X : GroupLieAlgebra 𝓘(ℝ, EB) B) (hX : i X ∈ a) :
        mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A₁) (fun b ↦ (log₁ b).toAdd) 1 X =
          eA (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A₂) (fun b ↦ (log₂ b).toAdd) 1 X) := by
      rw [hCartan₁ X hX, hCartan₂ X hX]
      change c₁ ⟨j X, hX⟩ = c₁ (c₂.symm (c₂ ⟨j X, hX⟩))
      rw [c₂.symm_apply_apply]
    intro b
    exact (originalBorel_vectorCharacters_eq_of_cartan_differentials
      𝓘(ℝ, EB) ρ hρ hρd i hi a H₁ himage log₁ log₂ hs₁ hs₂ eA hdiff b).symm
  rw [hroots]
  intro P Q addP addQ
  let := addP
  let := addQ
  apply Set.ext
  intro ν
  obtain ⟨e, _, he⟩ := exists_equiv_sphericalPrincipalSeries_of_equal_logarithms
    𝓘(ℝ, E) B K m₁ m₂ log₁ log₂ F hlog roots₁ ν
  exact isUnitarizableDistinguishedConstituent_iff_of_equiv
    (P ν).toRepresentation _
    (Q (ν.comp F.toLinearMap)).toRepresentation _
    (MulEquiv.refl K) (LieEquiv.refl : L ≃ₗ⁅ℝ⁆ L)
    (LieEquiv.refl : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (fun _ _ ↦ rfl) e he (Representation.trivial ℂ K ℂ)

end Langlands.RealCoveringGroups
