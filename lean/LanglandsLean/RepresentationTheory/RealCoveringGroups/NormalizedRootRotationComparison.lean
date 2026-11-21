import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedRootRotations

/-! # Comparing actual rotations for two normalizations of one root

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E X G EC XC K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace XC]
  {IC : ModelWithCorners ℝ EC XC}
  [Group K] [TopologicalSpace K] [ChartedSpace XC K] [LieGroup IC ∞ K] [CompactSpace K]

local instance comparedRootRotationMinSmoothness : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

local instance comparedRootRotationLieFinite : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A projected prescribed rotation agrees with any smooth rank-one
homomorphism with Cartan-compatible differential for the same root,
after possibly reversing the parameter.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootRotation.project_eq_map_sl2Rotation_or_neg_of_same_root
    [IsKilling ℝ 𝔤]
    {i : K →* G} {γ : ℝ → K} {φ : 𝔰 →ₗ⁅ℝ⁆ 𝔤}
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IC) i φ γ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (hφ : IsNormalizedRootHom (IG := I) (IC := IC) a i θ hθ hθi α φ)
    (ψ : 𝔰 →ₗ⁅ℝ⁆ 𝔤) (hψ : ψ ≠ 0) (heψ : ψ sl2E ∈ weightSpace 𝔤 (α.1 : a → ℝ))
    (hθψ : ∀ X, ψ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (ψ X))
    (f : RealCoveringGroup.RealSL 2 →* G) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1 X = ψ (sl2TangentLieEquiv X)) :
    (∀ t, i (γ t) = f (sl2Rotation t)) ∨ (∀ t, i (γ t) = f (sl2Rotation (-t))) := by
  have he (t : ℝ) : i (γ t) = lieGroupExp (I := I) (t • normalizedRootGenerator φ) := by
    have h := oneParameter_eq_lieGroupExp (I := I) (γ := fun u ↦ i (γ u))
      (hφ.1.comp hγ.1) (by rw [hγ.2.1, map_one])
      (fun s u ↦ (congrArg i (hγ.2.2.1 s u)).trans (map_mul i _ _)) t
    exact h.trans (congrArg (fun Z : 𝔤 ↦ lieGroupExp (I := I) (t • Z)) hγ.2.2.2)
  have hcompare := cartan_root_generator_eq_or_eq_neg a (mulAutDifferential θ hθ hθi) hneg
    α ψ φ hψ hφ.2.1 heψ hφ.2.2.2.1 hθψ hφ.2.2.2.2.2
  rcases hcompare with h | h
  · left
    intro t
    rw [he, h, map_sl2Rotation_eq_lieGroupExp_normalizedRootGenerator ψ f hf hdf]
  · right
    intro t
    rw [he, h, map_sl2Rotation_eq_lieGroupExp_normalizedRootGenerator ψ f hf hdf,
      smul_neg, neg_smul]

end Langlands.RealCoveringGroups
