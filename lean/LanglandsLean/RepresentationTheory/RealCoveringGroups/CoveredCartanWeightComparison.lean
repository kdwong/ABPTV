import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationCartanWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations

/-!
# Actual Cartan weights in the original double cover

Home node: unitary_shimura.covered_cartan_weight_comparison.
The represented group is the original subgroup preimage. Its actual
projection has finite kernel. The actual normalized rotations give the
generator differential identity, and their integrated root homomorphisms
give the four-pi periods. The Cartan and tested directions are the
canonical comap and preimage of the original ambient objects.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance coveredCartanWeightsRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G E EK HK J : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]

local instance coveredCartanWeightsCompleteTarget : CompleteSpace EG :=
  FiniteDimensional.complete ℝ EG
local instance coveredCartanWeightsCompleteSource : CompleteSpace EK :=
  FiniteDimensional.complete ℝ EK

/-- Ambient comparisons for the original normalized generators give the
actual weight criterion and half-integrality on the original covering
subgroup. Differential injectivity, represented coroot lifts, and rotation
periods are conclusions of the existing covering and normalization results.

Blueprint: unitary_shimura.covered_cartan_weight_comparison
-/
theorem hasRepresentationLevelAtMost_iff_weight_bounds_of_cover_comparisons
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (H₀ : Subgroup G)
    [ChartedSpace HK (C.preimage H₀)] [LieGroup IK ∞ (C.preimage H₀)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage H₀).subtype))
    (φ : J → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (γ : J → ℝ → C.preimage H₀)
    (hγ : ∀ j, IsNormalizedRootRotation (IG := IG) (IK := IK)
      (C.proj.comp (C.preimage H₀).subtype) (φ j) (γ j))
    (r : J → RealCoveringGroup.RealSL 2 →* G)
    (hr : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (r j))
    (hdr : ∀ j (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (r j) 1 X = φ j (sl2TangentLieEquiv X))
    (b : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [LieRing.IsNilpotent b]
    (D : Set (ℂ ⊗[ℝ] GroupLieAlgebra IG G)) (hD : D ⊆ complexifiedLieSubalgebra b)
    (hforward : ∀ j, ∃ Y ∈ D, ∃ k : C.preimage H₀,
      Y = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (C.proj (k : E)))
        (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j)) ∨
      Y = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (C.proj (k : E)))
        (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j)))
    (hconverse : ∀ Y ∈ D, ∃ j, ∃ k : C.preimage H₀,
      Y = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (C.proj (k : E)))
        (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j)) ∨
      Y = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (C.proj (k : E)))
        (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ (C.preimage H₀) V)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) :
    let f := C.proj.comp (C.preimage H₀).subtype
    let d := LieGroups.homLieHom f hi
    let A := complexifiedLieSubalgebra (b.comap d)
    let c := d.toLinearMap.baseChange ℂ
    let D₀ : Set A := {X | c (X : ℂ ⊗[ℝ] GroupLieAlgebra IK (C.preimage H₀)) ∈ D}
    let Z := fun j ↦ rootCompactGenerator (I := IK) (γ j) (hγ j).2.1
    let dρ := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp A.incl
    letI : LieRingModule A V := LieRingModule.compLieHom V dρ
    letI : LieModule ℂ A V := LieModule.compLieHom V dρ
    {ξ : Module.Dual ℂ A | LieModule.weightSpace V (ξ : A → ℂ) ≠ ⊥}.Finite ∧
      (∀ s : ℝ, HasRepresentationLevelAtMost hV ρ hρ Z s ↔
        0 ≤ s ∧ ∀ X ∈ D₀, ∀ ξ : Module.Dual ℂ A,
          LieModule.weightSpace V (ξ : A → ℂ) ≠ ⊥ → ‖ξ X‖ ≤ s) ∧
      ∀ X ∈ D₀, ∀ ξ : Module.Dual ℂ A,
        LieModule.weightSpace V (ξ : A → ℂ) ≠ ⊥ →
          ∃ n : ℤ, ξ X = (n : ℂ) / 2 := by
  intro f d A c D₀ Z dρ
  let : LieRingModule A V := LieRingModule.compLieHom V dρ
  let : LieModule ℂ A V := LieModule.compLieHom V dρ
  let : Finite f.ker := preimage_proj_comp_ker_finite C H₀
  have hnorm (j : J) :
      LieGroups.homLieDifferential (I := IK) (J := IG) f (Z j) =
        normalizedRootGenerator (φ j) := (hγ j).mfderiv_rootCompactGenerator hi
  have hcomp := adjoint_comparisons_on_complexified_comap f hi b Z D hD
    (by
      intro j
      obtain ⟨Y, hY, k, he⟩ := hforward j
      refine ⟨Y, hY, k, ?_⟩
      simpa only [hnorm, f, MonoidHom.comp_apply, Subgroup.coe_subtype] using he)
    (by
      intro Y hY
      obtain ⟨j, k, he⟩ := hconverse Y hY
      refine ⟨j, k, ?_⟩
      simpa only [hnorm, f, MonoidHom.comp_apply, Subgroup.coe_subtype] using he)
  obtain ⟨_, hnil, _, hfc, hcc⟩ := hcomp
  let : LieRing.IsNilpotent A := hnil
  refine ⟨finite_weightSpace_complexifiedFiniteRepresentation hV ρ hρ A, ?_, ?_⟩
  · intro s
    exact hasRepresentationLevelAtMost_iff_weight_bounds_of_adjoint_comparisons
      hV ρ hρ A Z D₀ hfc hcc s
  · have hperiod (j : J) : γ j (4 * Real.pi) = 1 :=
      (hγ j).four_pi_of_integrates C hp H₀ hi (r j) (hr j) (hdr j)
    exact weight_eq_int_div_two_of_adjoint_comparison hV ρ hρ A γ
      (fun j ↦ (hγ j).1) (fun j ↦ (hγ j).2.1)
      (fun j ↦ (hγ j).2.2.1) hperiod D₀ hcc

end Langlands.RealCoveringGroups
