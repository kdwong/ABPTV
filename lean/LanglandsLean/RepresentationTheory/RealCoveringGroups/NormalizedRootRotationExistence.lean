import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations

/-!
# Existence of actual normalized root rotations

The home node is `unitary_shimura.normalized_root_rotation_existence`, in
`RepresentationTheory.RealCoveringGroups`.

A vector in the image of the actual differential has a preimage tangent
vector. The actual one-parameter subgroup theorem constructs its curve.
The manifold chain rule gives the projected generator. Differential
injectivity for the actual finite kernel proves uniqueness.

## Conversion glossary

The private derivative comparison is the existing `mfderiv_comp`, evaluated
in the real tangent direction one. The equation `γ 0 = 1` identifies the
source fibre at zero with the identity tangent fibre. Equalities in the model
spaces record those existing tangent-coordinate identifications. No new
derivative or curve is supplied. The final two theorems use the existing
`IsNormalizedRootRotation` and `IsNormalizedRootHom` predicates verbatim.

Neither existence of the rank-one Lie homomorphism nor endpoint membership
or any period relation is asserted.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {EC HC C EG HG G : Type*}
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C] [LieGroup IC ∞ C]
  [BoundarylessManifold IC C] [T2Space C]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]

omit [CompleteSpace EC] [LieGroup IC ∞ C] [BoundarylessManifold IC C] [T2Space C]
  [LieGroup IG ∞ G] [BoundarylessManifold IG G] [T2Space G] in
private theorem projected_generator (i : C →* G) (hi : ContMDiff IC IG ∞ i)
    (γ : ℝ → C) (hs : ContMDiff 𝓘(ℝ, ℝ) IC ∞ γ) (h0 : γ 0 = 1) :
    @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 (1 : ℝ))
      (mfderiv IC IG i (1 : C) (mfderiv 𝓘(ℝ, ℝ) IC γ 0 (1 : ℝ))) := by
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := IC) (I'' := IG) (0 : ℝ)
    (hi.mdifferentiableAt (x := γ 0) (by simp))
    (hs.mdifferentiableAt (x := 0) (by simp))
  let Y : EC := mfderiv 𝓘(ℝ, ℝ) IC γ 0 (1 : ℝ)
  have heval : @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 (1 : ℝ))
      (mfderiv IC IG i (γ 0) Y) := congrArg (fun A ↦ A (1 : ℝ)) hc
  have hbase : @Eq EG (mfderiv IC IG i (γ 0) Y) (mfderiv IC IG i (1 : C) Y) :=
    congrArg (fun c : C ↦ (mfderiv IC IG i c) Y) h0
  exact heval.trans hbase

/-- An actual tangent vector in the image of the actual differential of a
smooth homomorphism with finite kernel determines a unique actual smooth
one-parameter curve with that projected generator.

Blueprint: unitary_shimura.normalized_root_rotation_existence
-/
theorem exists_unique_oneParameter_with_projected_generator
    (i : C →* G) [Finite i.ker] (hi : ContMDiff IC IG ∞ i)
    (Z : GroupLieAlgebra IG G)
    (hZ : Z ∈ LinearMap.range (mfderiv IC IG i (1 : C)).toLinearMap) :
    ∃! γ : ℝ → C, ContMDiff 𝓘(ℝ, ℝ) IC ∞ γ ∧ γ 0 = 1 ∧
      (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧
      mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 (1 : ℝ) = Z := by
  obtain ⟨X, hX⟩ := hZ
  obtain ⟨γ, ⟨hs, h0, hm, hd⟩, _⟩ := exists_unique_smooth_oneParameter (I := IC) X
  have hgen := projected_generator i hi γ hs h0
  have hd' : @Eq EC (mfderiv 𝓘(ℝ, ℝ) IC γ 0 (1 : ℝ)) X := hd
  have hstep : @Eq EG
      (mfderiv IC IG i (1 : C) (mfderiv 𝓘(ℝ, ℝ) IC γ 0 (1 : ℝ)))
      (mfderiv IC IG i (1 : C) X) :=
    congrArg (fun Y : EC ↦ mfderiv IC IG i (1 : C) Y) hd'
  have hX' : @Eq EG (mfderiv IC IG i (1 : C) X) Z := hX
  have hprojected : @Eq EG
      (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 (1 : ℝ)) Z :=
    hgen.trans (hstep.trans hX')
  refine ⟨γ, ⟨hs, h0, hm, hprojected⟩, ?_⟩
  intro δ hδ
  have hδgen := projected_generator i hi δ hδ.1 hδ.2.1
  have hδprojected : @Eq EG
      (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (δ t)) 0 (1 : ℝ)) Z := hδ.2.2.2
  have hδimage : @Eq EG
      (mfderiv IC IG i (1 : C) (mfderiv 𝓘(ℝ, ℝ) IC δ 0 (1 : ℝ))) Z :=
    hδgen.symm.trans hδprojected
  have hγimage : @Eq EG
      (mfderiv IC IG i (1 : C) (mfderiv 𝓘(ℝ, ℝ) IC γ 0 (1 : ℝ))) Z :=
    hgen.symm.trans hprojected
  have hactual := (injective_mfderiv_of_finite_ker (I := IC) (J := IG) i hi)
    (hδimage.trans hγimage.symm)
  exact smooth_oneParameter_eq_of_mfderiv_eq hδ.1 hs hδ.2.1 h0 hδ.2.2.1 hm hactual

section RootGenerator

variable [CompleteSpace EG]

local instance normalizedRotationLieGroupMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance normalizedRotationFiniteDimensionalGroupLieAlgebra [FiniteDimensional ℝ EG] :
    FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

/-- The actual compact differential-image condition constructs the unique
curve satisfying the existing normalized-root-rotation predicate.

Blueprint: unitary_shimura.normalized_root_rotation_existence
-/
theorem exists_unique_normalizedRootRotation_of_mem_range
    (i : C →* G) [Finite i.ker] (hi : ContMDiff IC IG ∞ i)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hZ : normalizedRootGenerator φ ∈
      LinearMap.range (mfderiv IC IG i (1 : C)).toLinearMap) :
    ∃! γ : ℝ → C, IsNormalizedRootRotation (IG := IG) (IK := IC) i φ γ := by
  exact exists_unique_oneParameter_with_projected_generator i hi (normalizedRootGenerator φ) hZ

/-- An existing normalized rank-one Lie homomorphism determines a unique
actual normalized root rotation; the actual finite-kernel compact map is
retained, and no curve is assumed.

Blueprint: unitary_shimura.normalized_root_rotation_existence
-/
theorem exists_unique_normalizedRootRotation [FiniteDimensional ℝ EG] [CompactSpace C]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
    (i : C →* G) [Finite i.ker] (θ : MulAut G)
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (α : a.root)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IC) a i θ hθ hθi α φ) :
    ∃! γ : ℝ → C, IsNormalizedRootRotation (IG := IG) (IK := IC) i φ γ := by
  exact exists_unique_normalizedRootRotation_of_mem_range i hφ.1 φ
    (normalizedRootGenerator_mem_compact (IG := IG) (IC := IC) hφ)

end RootGenerator

end Langlands.RealCoveringGroups
