import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection

/-!
# The Cartan reflection of a normalized quarter rotation

The projected normalized curve and the rank-one image of the matrix
rotation are the same one-parameter subgroup. The adjoint reflection
formula is therefore a formula for the originally prescribed curve.
-/

noncomputable section

open scoped Manifold ContDiff
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G EK HK K : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]

local instance quarterReflectionLieGroupRegularity : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance quarterReflectionLieAlgebraFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {α : a.root} {i : K →* G} {θ : MulAut G}
  {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}

/-- The root takes the value two on the diagonal generator of its normalized
rank-one homomorphism.

Blueprint: unitary_shimura.transported_root_rotations
-/
theorem root_apply_normalized_diagonal [CompactSpace K]
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a i θ hθ hθi α φ) :
    α.1 (⟨φ sl2H, hφ.2.2.1⟩ : a) = 2 := by
  have he : φ sl2E ≠ 0 := by
    intro h
    have hf : φ sl2F = 0 := by
      simpa only [sl2NegativeTranspose_E, map_neg, h, map_zero, neg_eq_zero] using
        hφ.2.2.2.2.2 sl2E
    apply normalizedRootGenerator_ne_zero φ hφ.2.1
    rw [normalizedRootGenerator_eq, h, hf, sub_self]
  have hweight := (mem_weightSpace (M := GroupLieAlgebra IG G) _ _).mp hφ.2.2.2.1
    ⟨φ sl2H, hφ.2.2.1⟩
  have hbracket : ⁅φ sl2H, φ sl2E⁆ = (2 : ℝ) • φ sl2E := by
    simpa only [φ.map_lie, map_smul] using congrArg φ (sl2_isSl2Triple.lie_h_e_smul ℝ)
  exact smul_left_injective ℝ he (hweight.symm.trans hbracket)

/-- In a faithful smooth realization, the actual projected quarter rotation
acts on the original Cartan subalgebra by the root reflection.

Blueprint: unitary_shimura.transported_root_rotations
-/
theorem normalizedQuarterRotation_lieAdjoint_cartan_of_faithful
    [CompactSpace K] [BoundarylessManifold IG G] [T2Space G]
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (ρ : G →* Bˣ) (hρ : ContMDiff IG 𝓘(ℝ, B) ∞ ρ) (hρi : Function.Injective ρ)
    (ha : ∀ x : a, mulAutDifferential θ hθ hθi (x : GroupLieAlgebra IG G) =
      -(x : GroupLieAlgebra IG G))
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a i θ hθ hθi α φ)
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ γ)
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f)
    (hdf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG f 1 v = φ (sl2TangentLieEquiv v))
    (x : a) :
    LieGroups.lieAdjoint (I := IG) (i (γ (Real.pi / 2))) x =
      (x : GroupLieAlgebra IG G) - α.1 x • φ sl2H := by
  let η := fun t : ℝ ↦ i (γ t)
  have hη : ContMDiff 𝓘(ℝ, ℝ) IG ∞ η := hφ.1.comp hγ.1
  have hη0 : η 0 = 1 := by simp only [η, hγ.2.1, map_one]
  have hηadd (s t : ℝ) : η (s + t) = η s * η t := by
    simp only [η, hγ.2.2.1, map_mul]
  have hbase (t : ℝ) : i (γ t) = f (sl2Rotation t) :=
    (oneParameter_eq_lieGroupExp hη hη0 hηadd t).trans (by
      rw [map_sl2Rotation_eq_lieGroupExp_normalizedRootGenerator φ f hf hdf]
      exact congrArg (fun X : GroupLieAlgebra IG G ↦ lieGroupExp (I := IG) (t • X)) hγ.2.2.2)
  rw [hbase]
  exact rankOne_quarter_lieAdjoint_cartan_of_faithful ρ hρ hρi a (α.1 : a →ₗ[ℝ] ℝ)
    (mulAutDifferential θ hθ hθi) ha φ hφ.2.2.1 (root_apply_normalized_diagonal hφ)
    ((mem_weightSpace (M := GroupLieAlgebra IG G) _ _).mp hφ.2.2.2.1)
    hφ.2.2.2.2.2 f hf hdf x

/-- The normalized quarter rotation acts by the ambient reflection defined
by the canonical coroot of the restricted root in the derived Cartan.

Blueprint: unitary_shimura.transported_root_rotations
-/
theorem normalizedQuarterRotation_lieAdjoint_cartan_derived_of_faithful
    [CompactSpace K] [BoundarylessManifold IG G] [T2Space G]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (ρ : G →* Bˣ) (hρ : ContMDiff IG 𝓘(ℝ, B) ∞ ρ) (hρi : Function.Injective ρ)
    (ha : ∀ x : a, mulAutDifferential θ hθ hθi (x : GroupLieAlgebra IG G) =
      -(x : GroupLieAlgebra IG G))
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a i θ hθ hθi α φ)
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ γ)
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f)
    (hdf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG f 1 v = φ (sl2TangentLieEquiv v)) :
    let D := derivedSeries ℝ (GroupLieAlgebra IG G) 1
    let c := a.comap D.incl
    let : c.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
    let : IsTriangularizable ℝ c D := Langlands.RootData.isTriangularizable_comap_ideal a D
    let : IsKilling ℝ D := isKilling_derivedSeries
    ∀ (k : c.root), (∀ x : c, k.1 x = α.1 ⟨x.1.1, x.2⟩) → ∀ x : a,
      LieGroups.lieAdjoint (I := IG) (i (γ (Real.pi / 2))) x =
        (x : GroupLieAlgebra IG G) - α.1 x • ((IsKilling.coroot k.1 : c) : D) := by
  intro D c _ _ _ k hk x
  rw [normalizedQuarterRotation_lieAdjoint_cartan_of_faithful ρ hρ hρi ha hφ hγ f hf hdf x,
    ambientRootHom_H_eq_derived_coroot a (mulAutDifferential θ hθ hθi) ha α k hk φ hφ.2.1
      hφ.2.2.2.1 hφ.2.2.2.2.2]

end Langlands.RealCoveringGroups
