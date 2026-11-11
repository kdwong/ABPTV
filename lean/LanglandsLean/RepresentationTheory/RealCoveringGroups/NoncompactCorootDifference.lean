import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactImaginaryRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NoncompactRootSum

/-!
# Conjugacy of noncompact coroots through a difference root

Home node: `unitary_shimura.noncompact_coroot_difference`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- Noncompact coroots are conjugate in the original compact covering identity
component when their difference is a root with Cartan integers two and one.

Blueprint: unitary_shimura.noncompact_coroot_difference
-/
theorem exists_preimageIdentity_conjugates_noncompact_coroots_of_difference
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    [IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hfixed : ∀ z : complexifiedLieSubalgebra b,
      complexificationLieEquiv ϑ (z : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) = z)
    (β γ δ : (complexifiedLieSubalgebra b).root)
    (hdiff : (δ.1 : complexifiedLieSubalgebra b →ₗ[ℂ] ℂ) =
      (β.1 : complexifiedLieSubalgebra b →ₗ[ℂ] ℂ) -
        (γ.1 : complexifiedLieSubalgebra b →ₗ[ℂ] ℂ))
    (hδβ : δ.1 (IsKilling.coroot β.1) = 2)
    (hβδ : β.1 (IsKilling.coroot δ.1) = 1)
    (hβ : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv ϑ z = -z)
    (hγ : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (γ.1 : _ → ℂ),
      complexificationLieEquiv ϑ z = -z) :
    ∃ k : C.preimage (cartanFixedSubgroup θ),
      k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
          ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) :
            ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
        ((IsKilling.coroot γ.1 : complexifiedLieSubalgebra b) :
          ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) := by
  let bC := complexifiedLieSubalgebra b
  let P := IsKilling.rootSystem bC
  let ϑC := complexificationLieEquiv ϑ
  have hInv : Function.Involutive ϑ := by
    intro x
    apply (doubleCoverDifferential hC).injective
    exact (hϑ (ϑ x)).trans ((congrArg (mulAutDifferential θ hs hi) (hϑ x)).trans
      (hθ.1 (doubleCoverDifferential hC x)))
  have hInvC : Function.Involutive ϑC := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [ϑC]
    | tmul a x =>
      rw [complexificationLieEquiv_tmul, complexificationLieEquiv_tmul, hInv x]
    | add z w hz hw => simp only [map_add, hz, hw]
  let γneg := P.reflectionPerm γ γ
  have hneg : (γneg.1 : bC →ₗ[ℂ] ℂ) = -(γ.1 : bC →ₗ[ℂ] ℂ) := by
    change P.root (P.reflectionPerm γ γ) = -P.root γ
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hγneg : ∀ z ∈ rootSpace bC (γneg.1 : bC → ℂ), ϑC z = -z := by
    intro z hz
    have hmem : z ∈ rootSpace bC (-(γ.1 : bC → ℂ)) := by
      have heq : (γneg.1 : bC → ℂ) = -(γ.1 : bC → ℂ) := by
        funext x
        exact LinearMap.congr_fun hneg x
      rwa [heq] at hz
    exact opposite_root_is_noncompact_of_imaginary_noncompact bC γ ϑC hInvC
      (fun z ↦ ⟨z, hfixed z, rfl⟩) hγ z hmem
  have hsum : (δ.1 : bC →ₗ[ℂ] ℂ) =
      (β.1 : bC →ₗ[ℂ] ℂ) + (γneg.1 : bC →ₗ[ℂ] ℂ) := by
    rw [hneg, hdiff, sub_eq_add_neg]
  have hComp := compact_root_of_sum_of_noncompact_roots bC ϑC hInvC hfixed
    β γneg δ hsum hδβ hβ hγneg
  have hrefl : P.reflectionPerm δ β = γ := by
    apply P.root.injective
    rw [P.root_reflectionPerm, P.reflection_apply_root]
    change (β.1 : bC →ₗ[ℂ] ℂ) - β.1 (IsKilling.coroot δ.1) •
      (δ.1 : bC →ₗ[ℂ] ℂ) = (γ.1 : bC →ₗ[ℂ] ℂ)
    rw [hβδ, one_smul, hdiff]
    abel
  obtain ⟨k, hk, hAd⟩ := exists_preimageIdentity_conjugates_coroots_of_compact_root_reflection
    C hC θ hs hi ρ hρ hρi hθ ϑ hϑ b δ hComp
  refine ⟨k, hk, ?_⟩
  have h := hAd β
  rw [hrefl] at h
  exact h

end Langlands.RealCoveringGroups
