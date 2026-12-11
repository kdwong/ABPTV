import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The Cayley atlas on the compact subgroup of the special linear group -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "SO" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "K" => (specialLinearOrthogonalSubgroup J : Type _)
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "e" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J))

set_option backward.isDefEq.respectTransparency false in
/-- The matrix isomorphism from the special orthogonal group to the compact
special linear subgroup is a homeomorphism for the induced topologies.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
def specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup : SO ≃ₜ K := by
  refine ⟨(e).toEquiv, ?_, ?_⟩
  · change Continuous e
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_subtype_val
  · change Continuous (e).symm
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have he (k : K) : ((e).symm k).val = k.val.val :=
      congrArg (fun g : K ↦ g.val.val) ((e).apply_symm_apply k)
    change Continuous (fun k : K ↦ ((e).symm k).val)
    simp_rw [he]
    exact continuous_subtype_val.comp continuous_subtype_val

local notation "h" => (specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup (J := J))

/-- The compact special linear subgroup carries the pullback of the Cayley atlas
along its inverse matrix isomorphism to the special orthogonal group.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
@[instance_reducible]
def typeACompactCayleyChartedSpace : ChartedSpace ↥S K :=
  localHomeomorphPullbackChartedSpace (h).symm.isLocalHomeomorph

/-- The pulled-back Cayley atlas makes the compact special linear subgroup a Lie group.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem typeACompactCayleyLieGroup :
    let := typeACompactCayleyChartedSpace (J := J)
    LieGroup Iₛ ∞ K := by
  let := typeACompactCayleyChartedSpace (J := J)
  exact localHomeomorphPullback_lieGroup (e).symm.toMonoidHom (h).symm.isLocalHomeomorph

/-- The compact special linear subgroup is compact in its matrix topology.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem compactSpace_typeACompactCayley : CompactSpace K := by
  refine ⟨?_⟩
  rw [← (h).surjective.range_eq]
  exact isCompact_range (h).continuous

/-- The inverse matrix isomorphism to the special orthogonal group is smooth.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem contMDiff_typeACompactCayley_to_specialOrthogonal :
    let := typeACompactCayleyChartedSpace (J := J)
    ContMDiff Iₛ Iₛ ∞ (e).symm := by
  let := typeACompactCayleyChartedSpace (J := J)
  exact (localHomeomorphPullback_isLocalDiffeomorph
    (V := ↥S) (h).symm.isLocalHomeomorph).contMDiff

set_option backward.isDefEq.respectTransparency false in
/-- The matrix isomorphism to the compact special linear subgroup is smooth.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem contMDiff_specialOrthogonal_to_typeACompactCayley :
    let := typeACompactCayleyChartedSpace (J := J)
    ContMDiff Iₛ Iₛ ∞ e := by
  let := typeACompactCayleyChartedSpace (J := J)
  let hq := localHomeomorphPullback_isLocalDiffeomorph (V := ↥S) (h).symm.isLocalHomeomorph
  let q := hq.diffeomorphOfBijective (h).symm.bijective
  exact q.symm.contMDiff.congr fun x ↦ (e).symm.injective
    (((e).symm_apply_apply x).trans (q.apply_symm_apply x).symm)

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- In the pulled-back atlas, the compact special linear Lie algebra identifies
with the orthogonal Lie algebra. The image of a tangent vector of a smooth
curve through the identity gives the derivatives of its matrix entries.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem exists_typeACompactCayleyLieEquiv_so :
    let := typeACompactCayleyChartedSpace (J := J)
    let := typeACompactCayleyLieGroup (J := J)
    ∃ D : GroupLieAlgebra Iₛ K ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ,
      ∀ (η : ℝ → K) (_ : ContMDiff 𝓘(ℝ, ℝ) Iₛ ∞ η) (h₀ : η 0 = 1) a b,
        HasDerivAt (fun t ↦ (η t).val.val a b)
          ((D (rootCompactGenerator η h₀) : Matrix J J ℝ) a b) 0 := by
  let := typeACompactCayleyChartedSpace (J := J)
  let := typeACompactCayleyLieGroup (J := J)
  let : CompleteSpace ↥S := FiniteDimensional.complete ℝ _
  have hto := contMDiff_typeACompactCayley_to_specialOrthogonal (J := J)
  have hfrom := contMDiff_specialOrthogonal_to_typeACompactCayley (J := J)
  obtain ⟨D, hD⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := J)
  let F := LieGroups.equivLieEquiv (e).symm hto hfrom
  refine ⟨F.trans D, fun η hs h₀ a b ↦ ?_⟩
  let γ := (e).symm ∘ η
  have hγ₀ : γ 0 = 1 := by
    change (e).symm (η 0) = 1
    rw [h₀, map_one]
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := Iₛ) (I'' := Iₛ) (0 : ℝ)
    (hto.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [h₀] at hc
  have hZ : F (rootCompactGenerator η h₀) = mfderiv 𝓘(ℝ, ℝ) Iₛ γ 0 (1 : ℝ) := by
    rw [rootCompactGenerator_eq_mfderiv]
    exact (DFunLike.congr_fun hc (1 : ℝ)).symm
  have hd : HasDerivAt (fun t ↦ (γ t).val) ((F.trans D) (rootCompactGenerator η h₀)).val 0 := by
    change HasDerivAt _ (D (F (rootCompactGenerator η h₀))).val 0
    rw [hD, hZ]
    exact hasDerivAt_specialOrthogonalCayley_curve γ (hto.comp hs) hγ₀
  let L : Matrix J J ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  have heq : (fun t ↦ (γ t).val a b) = fun t ↦ (η t).val.val a b :=
    funext fun t ↦ congrArg (fun x : K ↦ x.val.val a b) ((e).apply_symm_apply (η t))
  rw [← heq]
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd

namespace TypeACompactCayley

scoped instance chartedSpace : ChartedSpace ↥S K := typeACompactCayleyChartedSpace

scoped instance lieGroup : LieGroup Iₛ ∞ K := typeACompactCayleyLieGroup

scoped instance compactSpace : CompactSpace K := compactSpace_typeACompactCayley

end TypeACompactCayley

end Langlands.RealCoveringGroups
