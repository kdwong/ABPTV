import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan

/-! # The matrix exponential of a prescribed rotation on an injective lift -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E X G F Y H V Z K J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace Y]
  {I₀ : ModelWithCorners ℝ F Y}
  [Group H] [TopologicalSpace H] [ChartedSpace Y H] [LieGroup I₀ ∞ H]
  [BoundarylessManifold I₀ H] [T2Space H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Z]
  {IK : ModelWithCorners ℝ V Z} [Group K] [TopologicalSpace K] [ChartedSpace Z K]
  [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ

local instance (priority := 2000) projectedRootMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance projectedRootMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance projectedRootRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- If the matrix homomorphism is defined on an injectively immersed
group with surjective differential into the original group, its value
on a lifted normalized rotation is the exponential of the original
normalized compact generator in the given matrix coordinates.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootRotation.matrix_eq_exp_of_injective_projection
    {i : K →* G} {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := I) (IK := IK) i φ γ)
    (hi : ContMDiff IK I ∞ i)
    (p : H →* G) (hp : ContMDiff I₀ I ∞ p) (hpi : Function.Injective p)
    (hps : Function.Surjective (LieGroups.homLieDifferential (I := I₀) (J := I) p))
    (f : H →* Mˣ) (hf : ContMDiff I₀ 𝓘(ℝ, M) ∞ f)
    (d : GroupLieAlgebra I G →ₗ⁅ℝ⁆ M)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      d (LieGroups.homLieDifferential (I := I₀) (J := I) p X)) :
    ∀ (t : ℝ) (g : H), p g = i (γ t) →
      (f g : M) = NormedSpace.exp (d (t • normalizedRootGenerator φ)) := by
  obtain ⟨X, hX⟩ := hps (normalizedRootGenerator φ)
  intro t g hg
  have he : i (γ t) = lieGroupExp (I := I) (t • normalizedRootGenerator φ) := by
    have h := oneParameter_eq_lieGroupExp (I := I) (γ := fun u ↦ i (γ u))
      (hi.comp hγ.1) (by rw [hγ.2.1, map_one])
      (fun s u ↦ (congrArg i (hγ.2.2.1 s u)).trans (map_mul i _ _)) t
    exact h.trans (congrArg (fun Z : GroupLieAlgebra I G ↦ lieGroupExp (I := I) (t • Z)) hγ.2.2.2)
  have hg' : g = lieGroupExp (I := I₀) (t • X) := by
    apply hpi
    rw [hg, he, lieGroupExp_naturality p hp]
    change _ = lieGroupExp (I := I)
      (LieGroups.homLieDifferential (I := I₀) (J := I) p (t • X))
    rw [map_smul, hX]
  rw [hg', lieGroupExp_naturality f hf, units_val_lieGroupExp]
  change NormedSpace.exp (matrixGroupLieDifferential f hf (t • X)) = _
  rw [hd, map_smul, hX]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A block-diagonal exponential comparison identifies the projected
compact curve itself, with the same possible parameter reversal.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootRotation.compactCurve_eq_or_reverse_of_blockExponentials
    {T Q : Type*} [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q]
    {i : K →* G} {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := I) (IK := IK) i φ γ)
    (hi : ContMDiff IK I ∞ i)
    (p : H →* G) (hp : ContMDiff I₀ I ∞ p) (hpi : Function.Injective p)
    (hps : Function.Surjective (LieGroups.homLieDifferential (I := I₀) (J := I) p))
    (f : H →* (Matrix (T ⊕ Q) (T ⊕ Q) ℝ)ˣ)
    (hf : ContMDiff I₀ 𝓘(ℝ, Matrix (T ⊕ Q) (T ⊕ Q) ℝ) ∞ f)
    (d : GroupLieAlgebra I G →ₗ⁅ℝ⁆ Matrix (T ⊕ Q) (T ⊕ Q) ℝ)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      d (LieGroups.homLieDifferential (I := I₀) (J := I) p X))
    (g : ℝ → H) (hg : ∀ t, p (g t) = i (γ t))
    (η β : ℝ → Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup Q ℝ)
    (hη : ∀ t, (f (g t) : Matrix (T ⊕ Q) (T ⊕ Q) ℝ) = orthogonalProductBlockMatrix (η t))
    (hβ : (∀ t, NormedSpace.exp (d (t • normalizedRootGenerator φ)) =
        orthogonalProductBlockMatrix (β t)) ∨
      (∀ t, NormedSpace.exp (d (t • normalizedRootGenerator φ)) =
        orthogonalProductBlockMatrix (β (-t)))) :
    (∀ t, η t = β t) ∨ (∀ t, η t = β (-t)) := by
  have he (t : ℝ) : orthogonalProductBlockMatrix (η t) =
      NormedSpace.exp (d (t • normalizedRootGenerator φ)) :=
    (hη t).symm.trans (hγ.matrix_eq_exp_of_injective_projection hi p hp hpi hps f hf d hd
      t (g t) (hg t))
  exact hβ.imp (fun h t ↦ orthogonalProductBlockMatrix_injective ((he t).trans (h t)))
    (fun h t ↦ orthogonalProductBlockMatrix_injective ((he t).trans (h t)))

end Langlands.RealCoveringGroups
