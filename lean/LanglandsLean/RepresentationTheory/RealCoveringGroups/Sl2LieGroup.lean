import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2IwasawaCoordinates
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The actual real special linear Lie group

The home node is `unitary_shimura.sl2_lie_group`, in
`RepresentationTheory.RealCoveringGroups`.

The original matrix topology and group operations are retained. A global
open chart records the first column and the existing Iwasawa unipotent
parameter. Its inverse has rational matrix coefficients with a nonzero
squared first-column denominator. The smooth coefficient criterion proves
smoothness of the actual group operations and the literal rotation curve.

## Conversion glossary

The coordinate model is ordinary real three-space, written `ℝ × ℝ × ℝ`.
It is a chart model, not a replacement group or a new Lie algebra.
`sl2CoordinatesHomeomorph` maps the original determinant-one matrix carrier
to its open coordinate range; the original topology is used on both sides.
The coordinate named `x` is literally `sl2IwasawaUnipotentParameter`.
The tangent Lie algebra is Mathlib's actual tangent Lie algebra of this
constructed Lie group. No identification with the existing trace-zero
matrix Lie algebra is asserted here; that requires a bracket comparison.
-/

noncomputable section
open scoped Matrix Manifold ContDiff
open Topology
namespace Langlands.RealCoveringGroups

/-- The open subset of real three-space on which the actual first matrix column is nonzero.

Blueprint: unitary_shimura.sl2_lie_group
-/
def sl2CoordinateDomain : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ^ 2 + p.2.1 ^ 2}

/-- The global coordinate map records the actual first column and the existing Iwasawa upper-unipotent parameter.

Blueprint: unitary_shimura.sl2_lie_group
-/
def sl2Coordinates (g : RealCoveringGroup.RealSL 2) : (ℝ × ℝ × ℝ) :=
  (g 0 0, g 1 0, sl2IwasawaUnipotentParameter g)

private lemma firstColumn_pos (g : RealCoveringGroup.RealSL 2) :
    0 < (g 0 0)^2 + (g 1 0)^2 :=
  Real.sqrt_pos.mp (sl2IwasawaRadius_pos g)

private lemma den_pos (p : sl2CoordinateDomain) : 0 < p.val.1^2+p.val.2.1^2 := p.property

private def fromCoordinates (p : sl2CoordinateDomain) : RealCoveringGroup.RealSL 2 :=
  ⟨!![p.val.1, p.val.1*p.val.2.2-p.val.2.1/(p.val.1^2+p.val.2.1^2);
      p.val.2.1, p.val.2.1*p.val.2.2+p.val.1/(p.val.1^2+p.val.2.1^2)], by
    rw [Matrix.det_fin_two]
    change p.val.1 * (p.val.2.1*p.val.2.2+p.val.1/(p.val.1^2+p.val.2.1^2)) -
      (p.val.1*p.val.2.2-p.val.2.1/(p.val.1^2+p.val.2.1^2))*p.val.2.1 = 1
    field_simp [(den_pos p).ne']
    ring⟩

private lemma from_coordinates (g : RealCoveringGroup.RealSL 2) :
    fromCoordinates ⟨sl2Coordinates g, firstColumn_pos g⟩ = g := by
  have hD : (g 0 0)^2 + (g 1 0)^2 ≠ 0 := (firstColumn_pos g).ne'
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · change g 0 0 * sl2IwasawaUnipotentParameter g -
      g 1 0 / ((g 0 0)^2 + (g 1 0)^2) = g 0 1
    unfold sl2IwasawaUnipotentParameter
    field_simp [hD]
    linear_combination (g 1 0) * hd
  · rfl
  · change g 1 0 * sl2IwasawaUnipotentParameter g +
      g 0 0 / ((g 0 0)^2 + (g 1 0)^2) = g 1 1
    unfold sl2IwasawaUnipotentParameter
    field_simp [hD]
    linear_combination -(g 0 0) * hd

private lemma coordinates_from (p : sl2CoordinateDomain) : sl2Coordinates (fromCoordinates p) = p.val := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  change ((p.val.1 * (p.val.1*p.val.2.2-p.val.2.1/(p.val.1^2+p.val.2.1^2)) +
    p.val.2.1 * (p.val.2.1*p.val.2.2+p.val.1/(p.val.1^2+p.val.2.1^2))) /
      (p.val.1^2+p.val.2.1^2)) = p.val.2.2
  field_simp [(den_pos p).ne']
  ring

private lemma continuous_coordinates : Continuous sl2Coordinates := by
  exact (show Continuous (fun g : RealCoveringGroup.RealSL 2 => g 0 0) by fun_prop).prodMk
    ((show Continuous (fun g : RealCoveringGroup.RealSL 2 => g 1 0) by fun_prop).prodMk
      continuous_sl2IwasawaUnipotentParameter)

private lemma continuous_fromCoordinates : Continuous fromCoordinates := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : sl2CoordinateDomain =>
    (!![p.val.1, p.val.1*p.val.2.2-p.val.2.1/(p.val.1^2+p.val.2.1^2);
      p.val.2.1, p.val.2.1*p.val.2.2+p.val.1/(p.val.1^2+p.val.2.1^2)] :
      Matrix (Fin 2) (Fin 2) ℝ))
  have hden : ∀ p : sl2CoordinateDomain, p.val.1^2+p.val.2.1^2 ≠ 0 := fun p => (den_pos p).ne'
  fun_prop (disch := exact hden _)

/-- The actual global coordinate homeomorphism, with the original matrix topology.

Blueprint: unitary_shimura.sl2_lie_group
-/
def sl2CoordinatesHomeomorph : RealCoveringGroup.RealSL 2 ≃ₜ sl2CoordinateDomain where
  toFun g := ⟨sl2Coordinates g, firstColumn_pos g⟩
  invFun := fromCoordinates
  left_inv := from_coordinates
  right_inv p := Subtype.ext (coordinates_from p)
  continuous_toFun := continuous_coordinates.subtype_mk _
  continuous_invFun := continuous_fromCoordinates

/-- The inverse global chart has the displayed actual determinant-one matrix coefficients.

Blueprint: unitary_shimura.sl2_lie_group
-/
theorem sl2CoordinatesHomeomorph_symm_coe (p : sl2CoordinateDomain) :
    (sl2CoordinatesHomeomorph.symm p : Matrix (Fin 2) (Fin 2) ℝ) =
      !![p.val.1, p.val.1*p.val.2.2-p.val.2.1/(p.val.1^2+p.val.2.1^2);
        p.val.2.1, p.val.2.1*p.val.2.2+p.val.1/(p.val.1^2+p.val.2.1^2)] := rfl

private lemma isOpen_D : IsOpen sl2CoordinateDomain := isOpen_lt continuous_const (by fun_prop)
/-- The global coordinate map is an open embedding for the original matrix topology.

Blueprint: unitary_shimura.sl2_lie_group
-/
lemma sl2Coordinates_isOpenEmbedding : IsOpenEmbedding sl2Coordinates :=
  isOpen_D.isOpenEmbedding_subtypeVal.comp sl2CoordinatesHomeomorph.isOpenEmbedding

/-- The charted-space structure generated by the actual global open coordinate map.

Blueprint: unitary_shimura.sl2_lie_group
-/
instance sl2ChartedSpace : ChartedSpace (ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2) :=
  sl2Coordinates_isOpenEmbedding.singletonChartedSpace

/-- The original determinant-one matrix carrier is a smooth real manifold in the constructed actual chart.

Blueprint: unitary_shimura.sl2_lie_group
-/
instance sl2IsManifold : IsManifold 𝓘(ℝ, (ℝ × ℝ × ℝ)) ∞ (RealCoveringGroup.RealSL 2) :=
  sl2Coordinates_isOpenEmbedding.isManifold_singleton

/-- The actual global coordinate map is smooth for its generated chart structure.

Blueprint: unitary_shimura.sl2_lie_group
-/
lemma contMDiff_sl2Coordinates : ContMDiff 𝓘(ℝ,(ℝ × ℝ × ℝ)) 𝓘(ℝ,(ℝ × ℝ × ℝ)) ∞ sl2Coordinates :=
  contMDiff_isOpenEmbedding sl2Coordinates_isOpenEmbedding

/-- Every actual matrix coefficient is smooth for the constructed special-linear manifold.

Blueprint: unitary_shimura.sl2_lie_group
-/
lemma contMDiff_sl2Entry (i j : Fin 2) :
    ContMDiff 𝓘(ℝ,(ℝ × ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞ (fun g : RealCoveringGroup.RealSL 2 => g i j) := by
  have ha : ContMDiff 𝓘(ℝ,(ℝ × ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞ (fun g : RealCoveringGroup.RealSL 2 => g 0 0) :=
    contDiff_fst.contMDiff.comp contMDiff_sl2Coordinates
  have hc : ContMDiff 𝓘(ℝ,(ℝ × ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞ (fun g : RealCoveringGroup.RealSL 2 => g 1 0) :=
    (contDiff_fst.comp contDiff_snd).contMDiff.comp contMDiff_sl2Coordinates
  have hx : ContMDiff 𝓘(ℝ,(ℝ × ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞ sl2IwasawaUnipotentParameter :=
    (contDiff_snd.comp contDiff_snd).contMDiff.comp contMDiff_sl2Coordinates
  have hden := (ha.pow 2).add (hc.pow 2)
  have hdne : ∀ g : RealCoveringGroup.RealSL 2, (g 0 0)^2+(g 1 0)^2 ≠ 0 :=
    fun g => (firstColumn_pos g).ne'
  fin_cases i <;> fin_cases j
  · exact ha
  · change ContMDiff 𝓘(ℝ,(ℝ × ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞ (fun g : RealCoveringGroup.RealSL 2 => g 0 1)
    have heq : (fun g : RealCoveringGroup.RealSL 2 => g 0 1) =
        fun g => g 0 0 * sl2IwasawaUnipotentParameter g - g 1 0 / ((g 0 0)^2+(g 1 0)^2) := by
      funext g
      exact (congrArg (fun A : RealCoveringGroup.RealSL 2 => A 0 1) (from_coordinates g)).symm
    rw [heq]
    exact (ha.mul hx).sub (hc.div₀ hden hdne)
  · exact hc
  · change ContMDiff 𝓘(ℝ,(ℝ × ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞ (fun g : RealCoveringGroup.RealSL 2 => g 1 1)
    have heq : (fun g : RealCoveringGroup.RealSL 2 => g 1 1) =
        fun g => g 1 0 * sl2IwasawaUnipotentParameter g + g 0 0 / ((g 0 0)^2+(g 1 0)^2) := by
      funext g
      exact (congrArg (fun A : RealCoveringGroup.RealSL 2 => A 1 1) (from_coordinates g)).symm
    rw [heq]
    exact (hc.mul hx).add (ha.div₀ hden hdne)

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]

/-- A map into the actual special linear group is smooth if all its actual matrix coefficients are smooth.

Blueprint: unitary_shimura.sl2_lie_group
-/
lemma contMDiff_toRealSL_of_entries {f : N → RealCoveringGroup.RealSL 2}
    (h : ∀ i j, ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun n => f n i j)) :
    ContMDiff J 𝓘(ℝ,(ℝ × ℝ × ℝ)) ∞ f := by
  apply ContMDiff.of_comp_isOpenEmbedding sl2Coordinates_isOpenEmbedding
  have hden := ((h 0 0).pow 2).add ((h 1 0).pow 2)
  have hne : ∀ n : N, (f n 0 0)^2+(f n 1 0)^2 ≠ 0 := fun n => (firstColumn_pos (f n)).ne'
  have hx : ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun n => sl2IwasawaUnipotentParameter (f n)) :=
    (((h 0 0).mul (h 0 1)).add ((h 1 0).mul (h 1 1))).div₀ hden hne
  exact (h 0 0).prodMk_space ((h 1 0).prodMk_space hx)

/-- Smoothness into the actual special linear group is equivalent to smoothness of its actual matrix coefficients.

Blueprint: unitary_shimura.sl2_lie_group
-/
theorem contMDiff_toRealSL_iff_entries {f : N → RealCoveringGroup.RealSL 2} :
    ContMDiff J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f ↔
      ∀ i j, ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun n ↦ f n i j) :=
  ⟨fun hf i j ↦ (contMDiff_sl2Entry i j).comp hf, contMDiff_toRealSL_of_entries⟩

/-- Actual matrix multiplication and adjugate inversion make the original special linear group a smooth real Lie group.

Blueprint: unitary_shimura.sl2_lie_group
-/
instance sl2LieGroup : LieGroup 𝓘(ℝ,(ℝ × ℝ × ℝ)) ∞ (RealCoveringGroup.RealSL 2) where
  contMDiff_mul := by
    apply contMDiff_toRealSL_of_entries
    intro i j
    change ContMDiff _ _ ∞ (fun p : RealCoveringGroup.RealSL 2 × RealCoveringGroup.RealSL 2 =>
      (∑ k : Fin 2, p.1 i k * p.2 k j))
    simp only [Fin.sum_univ_two]
    exact (((contMDiff_sl2Entry i 0).comp contMDiff_fst).mul ((contMDiff_sl2Entry 0 j).comp contMDiff_snd)).add
      (((contMDiff_sl2Entry i 1).comp contMDiff_fst).mul ((contMDiff_sl2Entry 1 j).comp contMDiff_snd))
  contMDiff_inv := by
    apply contMDiff_toRealSL_of_entries
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using contMDiff_sl2Entry 1 1
    · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using (contMDiff_sl2Entry 0 1).neg
    · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using (contMDiff_sl2Entry 1 0).neg
    · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using contMDiff_sl2Entry 0 0

/-- The literal matrix rotation is smooth for the constructed actual special-linear Lie group.

Blueprint: unitary_shimura.sl2_lie_group
-/
theorem contMDiff_sl2Rotation :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ sl2Rotation := by
  apply contMDiff_toRealSL_of_entries
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [sl2Rotation] using Real.contDiff_cos.contMDiff (n := ∞)
  · simpa [sl2Rotation] using Real.contDiff_sin.contMDiff (n := ∞)
  · simpa [sl2Rotation] using Real.contDiff_sin.neg.contMDiff (n := ∞)
  · simpa [sl2Rotation] using Real.contDiff_cos.contMDiff (n := ∞)

end Langlands.RealCoveringGroups
