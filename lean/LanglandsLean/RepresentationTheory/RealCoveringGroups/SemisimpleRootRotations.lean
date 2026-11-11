import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential

/-!
# Existence and sign uniqueness of semisimple compact root rotations

The home node is `unitary_shimura.normalized_root_rotation_sign`.
This assembles the semisimple instances of ABPTV (4.3), p. 710, and
the exponential and sign assertions of (4.6), p. 711. Both the normalized
homomorphism and the compact curve are conclusions. The actual compact
map and its differential range are retained as explicit hypotheses.

All objects are the existing normalized homomorphisms, actual smooth
curves, canonical Lie algebra coroots, and Lie-group exponential. No
rank-one integration, period, or algebraic-coroot comparison is asserted.
-/

noncomputable section
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {EC HC C EG HG G : Type*}
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C] [LieGroup IC ∞ C]
  [BoundarylessManifold IC C] [T2Space C] [CompactSpace C]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]

local instance semisimpleRootRotationAssemblyLieGroup : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance semisimpleRootRotationAssemblyFiniteDimensional : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [LieAlgebra.IsKilling ℝ (GroupLieAlgebra IG G)]
  (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (i : C →* G) [Finite i.ker] (θ : MulAut G)
  (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)

/-- The semisimple Cartan hypotheses construct both normalized objects,
with canonical diagonal image, unique curve, exponential formula, and
sign uniqueness among all normalized choices for the same root.

Blueprint: unitary_shimura.normalized_root_rotation_sign
-/
theorem exists_normalizedRootRotation_with_sign_uniqueness
    (hCartan : IsGroupCartanInvolution (I := IG) θ)
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (hi : ContMDiff IC IG ∞ i)
    (hRange : LinearMap.range (mfderiv IC IG i (1 : C)).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule) (α : a.root) :
    ∃ (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
      (γ : ℝ → C),
      IsNormalizedRootHom (IG := IG) (IC := IC) a i θ hθ hθi α φ ∧
      IsNormalizedRootRotation (IG := IG) (IK := IC) i φ γ ∧
      φ sl2H = (LieAlgebra.IsKilling.coroot α.1 : GroupLieAlgebra IG G) ∧
      (∀ δ : ℝ → C,
        IsNormalizedRootRotation (IG := IG) (IK := IC) i φ δ → δ = γ) ∧
      (∀ t : ℝ, γ t = lieGroupExp (I := IC)
        (t • mfderiv 𝓘(ℝ, ℝ) IC γ 0 (1 : ℝ))) ∧
      (∀ (ψ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
        (δ : ℝ → C),
        IsNormalizedRootHom (IG := IG) (IC := IC) a i θ hθ hθi α ψ →
        IsNormalizedRootRotation (IG := IG) (IK := IC) i ψ δ →
        (δ = γ ∨ δ = fun t ↦ γ (-t)) ∧
        (δ Real.pi = γ Real.pi ∨ δ Real.pi = (γ Real.pi)⁻¹)) := by
  obtain ⟨φ, hφ⟩ := exists_normalizedRootHom a i θ hθ hθi hCartan ha hi hRange α
  obtain ⟨γ, hγ, hu⟩ := exists_unique_normalizedRootRotation a i θ hθ hθi α φ hφ
  refine ⟨φ, γ, hφ, hγ, normalizedRootHom_H_eq_coroot a i θ hθ hθi ha hφ,
    hu, ?_, ?_⟩
  · exact fun t ↦ oneParameter_eq_lieGroupExp hγ.1 hγ.2.1 hγ.2.2.1 t
  · intro ψ δ hψ hδ
    have hs := normalizedRootRotation_eq_or_reverse a i θ hθ hθi ha hφ hψ hγ hδ
    refine ⟨hs, ?_⟩
    rcases hs with h | h
    · exact Or.inl (congrFun h Real.pi)
    · exact Or.inr ((congrFun h Real.pi).trans (hγ.map_neg Real.pi))

end Langlands.RealCoveringGroups
