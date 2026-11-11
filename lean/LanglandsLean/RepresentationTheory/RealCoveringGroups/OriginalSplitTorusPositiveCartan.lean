import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelLogarithmDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanOpenSubgroup

/-!
# The original positive Cartan homomorphism in its own coordinates

The actual original split-torus exponential and tangent coordinate map
give the original injective positive Cartan homomorphism. Its ambient
formula uses the same original full Cartan coordinate equivalence.

`Multiplicative V` denotes the additive original Cartan coordinate group.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

local instance originalSplitPositiveRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The original split-torus exponential respects addition on the
full original torus Lie algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem splitTorus_lieGroupExp_add
    (T : Grp (Over S)) (hT : IsSplitTorus ℝ T)
    [IsAffine T.X.left] [Smooth T.X.hom] (X Y : Tangent T) :
    lieGroupExp (I := Chart T) (X + Y) =
      lieGroupExp (I := Chart T) X * lieGroupExp (I := Chart T) Y := by
  let : Smooth (T.X.left ↘ S) := inferInstanceAs (Smooth T.X.hom)
  let : CompleteSpace (Model T) := FiniteDimensional.complete ℝ (Model T)
  let : CommGroup (pt ⟶ T.X) :=
    { (inferInstance : Group (pt ⟶ T.X)) with mul_comm := realPoints_mul_comm T hT }
  let curve (t : ℝ) := lieGroupExp (I := Chart T) (t • X) *
    lieGroupExp (I := Chart T) (t • Y)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (Chart T) ∞ curve :=
    (contMDiff_lieGroupExp_smul X).mul (contMDiff_lieGroupExp_smul Y)
  have hγ₀ : curve 0 = 1 := by simp only [curve, zero_smul, lieGroupExp_zero, one_mul]
  have hγmul (s t : ℝ) : curve (s + t) = curve s * curve t := by
    dsimp only [curve]
    rw [lieGroupExp_smul_add, lieGroupExp_smul_add]
    exact mul_mul_mul_comm _ _ _ _
  have hd : mfderiv 𝓘(ℝ, ℝ) (Chart T) curve 0 1 = X + Y := by
    rw [mfderiv_mul_at_zero_apply (contMDiff_lieGroupExp_smul X)
      (contMDiff_lieGroupExp_smul Y) (by simp [lieGroupExp_zero])
      (by simp [lieGroupExp_zero]), mfderiv_lieGroupExp_smul_zero,
      mfderiv_lieGroupExp_smul_zero]
  have h := oneParameter_eq_lieGroupExp hγ hγ₀ hγmul 1
  rw [hd, one_smul] at h
  simpa only [curve, one_smul] using h.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Construct the actual original positive Cartan homomorphism from
the original split torus, retaining its own tangent coordinates, original
ambient exponential identity and actual identity-component membership.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_splitTorus_positiveCartan
    (T : Grp (Over S)) (hT : IsSplitTorus ℝ T)
    [IsAffine T.X.left] [Smooth T.X.hom]
    {EG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [T2Space G]
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
    (hjs : ContMDiff (Chart T) 𝓘(ℝ, EG) ∞ j)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) (c₀ : a ≃ₗ[ℝ] Model T)
    (hc₀ : ∀ X : Tangent T,
      (c₀.symm (LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X) X) :
        GroupLieAlgebra 𝓘(ℝ, EG) G) =
          LieGroups.homLieDifferential (I := Chart T) (J := 𝓘(ℝ, EG)) j X) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EG) ∞
    ∃ positive : Multiplicative (Model T) →* G,
      Function.Injective positive ∧
      (∀ X : Model T, positive (Multiplicative.ofAdd X) = j (lieGroupExp (I := Chart T)
        ((LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)).symm X))) ∧
      (∀ X : Model T, positive (Multiplicative.ofAdd X) =
        lieGroupExp (I := 𝓘(ℝ, EG)) (c₀.symm X : GroupLieAlgebra 𝓘(ℝ, EG) G)) ∧
      positive.range ≤ Subgroup.connectedComponentOfOne G := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EG) ∞
  dsimp only
  let : Smooth (T.X.left ↘ S) := inferInstanceAs (Smooth T.X.hom)
  let : CompleteSpace (Model T) := FiniteDimensional.complete ℝ (Model T)
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  let ex : Multiplicative (Tangent T) →* (pt ⟶ T.X) :=
    { toFun := fun X ↦ lieGroupExp (I := Chart T) X.toAdd
      map_one' := lieGroupExp_zero
      map_mul' := fun X Y ↦ splitTorus_lieGroupExp_add T hT X.toAdd Y.toAdd }
  let v := c.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom.toMultiplicative
  let positive := j.comp (ex.comp v)
  have hinj : Function.Injective positive :=
    hj.comp ((injective_splitTorus_lieGroupExp T hT).comp c.symm.injective)
  have hpoint (X : Model T) : positive (Multiplicative.ofAdd X) =
      j (lieGroupExp (I := Chart T) (c.symm X)) := rfl
  have hexp (X : Model T) : positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := 𝓘(ℝ, EG)) (c₀.symm X : GroupLieAlgebra 𝓘(ℝ, EG) G) := by
    rw [hpoint]
    have hn := lieGroupExp_naturality (I := Chart T) (J := 𝓘(ℝ, EG)) j hjs (c.symm X)
    change j (lieGroupExp (I := Chart T) (c.symm X)) =
      lieGroupExp (I := 𝓘(ℝ, EG))
        (LieGroups.homLieDifferential (I := Chart T) (J := 𝓘(ℝ, EG)) j (c.symm X)) at hn
    have hc := hc₀ (c.symm X)
    change (c₀.symm (c (c.symm X)) : GroupLieAlgebra 𝓘(ℝ, EG) G) = _ at hc
    rw [c.apply_symm_apply] at hc
    exact hn.trans (congrArg (lieGroupExp (I := 𝓘(ℝ, EG)) (G := G)) hc.symm)
  exact ⟨positive, hinj, hpoint, hexp,
    positiveCartan_range_le_connectedComponent 𝓘(ℝ, EG) a c₀ positive hexp⟩

end Langlands.RealCoveringGroups
