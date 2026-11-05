import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.LocalAtTarget

/-! # The rank-one real Bruhat cell -/

noncomputable section

open Set Topology
open scoped Matrix

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

local notation "S" => RealCoveringGroup.RealSL 2

/-- The standard Borel subgroup of `SL₂(ℝ)` consists of the upper triangular matrices.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def sl2UpperTriangular : Subgroup S where
  carrier := {g | g 1 0 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change a 1 0 = 0 at ha
    change b 1 0 = 0 at hb
    change (a * b) 1 0 = 0
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' {a} ha := by
    change a 1 0 = 0 at ha
    change a⁻¹ 1 0 = 0
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ha]

local notation "q" => (QuotientGroup.mk (s := sl2UpperTriangular))
local notation "U" => ({q 1}ᶜ : Set (S ⧸ sl2UpperTriangular))

private theorem coset_eq_iff (g h : S) : q g = q h ↔ g 0 0 * h 1 0 = g 1 0 * h 0 0 := by
  rw [Quotient.eq'', QuotientGroup.leftRel_apply]
  change (g⁻¹ * h) 1 0 = 0 ↔ _
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  change -(g 1 0) * h 0 0 + g 0 0 * h 1 0 = 0 ↔ _
  rw [neg_mul, neg_add_eq_sub, sub_eq_zero]

private theorem coset_mem_openCell (g : S) : q g ∈ U ↔ g 1 0 ≠ 0 := by
  simpa [eq_comm] using not_congr (coset_eq_iff g 1)

private theorem quarter_rotation_firstColumn (x : ℝ) :
    (sl2Unipotent x * sl2Rotation (-(Real.pi / 2))) 0 0 = x ∧
    (sl2Unipotent x * sl2Rotation (-(Real.pi / 2))) 1 0 = 1 := by
  have hu : (sl2Unipotent x : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := by
    rw [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  have hr : (sl2Rotation (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
    simp [sl2Rotation]
  simp only [Matrix.SpecialLinearGroup.coe_mul, hu, hr, Matrix.mul_fin_two]
  simp

/-- The open Bruhat cell of the real rank-one flag is parametrized by the
upper unipotent orbit of the nonidentity Weyl coset. The inverse coordinate
of a coset is the ratio of the two entries of the first column.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def sl2OpenBruhatCellHomeomorph : ℝ ≃ₜ U := by
  let g (x : ℝ) := sl2Unipotent x * sl2Rotation (-(Real.pi / 2))
  have hg₀ (x : ℝ) : g x 0 0 = x := (quarter_rotation_firstColumn x).1
  have hg₁ (x : ℝ) : g x 1 0 = 1 := (quarter_rotation_firstColumn x).2
  let f (x : ℝ) : U := ⟨q (g x), (coset_mem_openCell _).mpr (by simp [hg₁])⟩
  have hinj : Function.Injective f := by
    intro x y h
    have h' := (coset_eq_iff (g x) (g y)).mp (congrArg Subtype.val h)
    simpa only [hg₀, hg₁, mul_one, one_mul] using h'
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨a 0 0 / a 1 0, Subtype.ext ((coset_eq_iff _ _).mpr ?_)⟩
    rw [hg₀, hg₁, one_mul, div_mul_cancel₀ _ ((coset_mem_openCell a).mp hz)]
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, (QuotientGroup.continuous_mk.comp
    (continuous_sl2Unipotent.mul continuous_const)).subtype_mk _, ?_⟩
  have hq := (QuotientGroup.isOpenQuotientMap_mk (N := sl2UpperTriangular)).restrictPreimage U
  apply hq.isQuotientMap.continuous_iff.mpr
  have he (a : ↥(q ⁻¹' U)) :
      e.symm (Set.restrictPreimage U q a) = a.val 0 0 / a.val 1 0 := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply (coset_eq_iff _ _).mpr
    rw [hg₀, hg₁, mul_one, mul_div_cancel₀ _ ((coset_mem_openCell _).mp a.property)]
  exact (show Continuous (fun a : ↥(q ⁻¹' U) ↦ a.val 0 0 / a.val 1 0) from
    ((contMDiff_sl2Entry 0 0).continuous.comp continuous_subtype_val).div
      ((contMDiff_sl2Entry 1 0).continuous.comp continuous_subtype_val)
      (fun a ↦ (coset_mem_openCell _).mp a.property)).congr (fun a ↦ (he a).symm)

private theorem rotation_coordinate (t : ℝ) :
    Real.cos t / (-Real.sin t) = Real.tan (t - Real.pi / 2) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  simp [div_neg_eq_neg_div']

/-- The half-rotation identifies the open interval `(0,π)` with the open
Bruhat cell. Its two endpoint cosets are the identity coset.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_sl2BruhatCell_halfRotation :
    (∃ e : Ioo 0 Real.pi ≃ₜ U, ∀ t : Ioo 0 Real.pi, (e t).val = q (sl2Rotation t)) ∧
      q (sl2Rotation 0) = q 1 ∧ q (sl2Rotation Real.pi) = q 1 := by
  let f (t : Ioo 0 Real.pi) := Real.tan (t - Real.pi / 2)
  let g (x : ℝ) : Ioo 0 Real.pi := ⟨Real.pi / 2 + Real.arctan x, by
    have h := Real.arctan_mem_Ioo x
    exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  let a : Ioo 0 Real.pi ≃ₜ ℝ :=
    { toFun := f
      invFun := g
      left_inv := fun t ↦ Subtype.ext (by
        change Real.pi / 2 + Real.arctan (Real.tan (t.val - Real.pi / 2)) = t.val
        rw [Real.arctan_tan (by linarith [t.property.1]) (by linarith [t.property.2])]
        ring)
      right_inv := fun x ↦ by
        change Real.tan (Real.pi / 2 + Real.arctan x - Real.pi / 2) = x
        rw [show Real.pi / 2 + Real.arctan x - Real.pi / 2 = Real.arctan x by ring,
          Real.tan_arctan]
      continuous_toFun := by
        exact Real.continuousOn_tan_Ioo.comp_continuous
          (continuous_subtype_val.sub continuous_const)
          (fun t ↦ ⟨by linarith [t.property.1], by linarith [t.property.2]⟩)
      continuous_invFun := (continuous_const.add Real.continuous_arctan).subtype_mk _ }
  refine ⟨⟨a.trans sl2OpenBruhatCellHomeomorph, ?_⟩, by simp, ?_⟩
  · intro t
    apply (coset_eq_iff _ _).mpr
    change (sl2Unipotent (f t) * sl2Rotation (-(Real.pi / 2))) 0 0 * sl2Rotation t 1 0 =
      (sl2Unipotent (f t) * sl2Rotation (-(Real.pi / 2))) 1 0 * sl2Rotation t 0 0
    rw [(quarter_rotation_firstColumn (f t)).1, (quarter_rotation_firstColumn (f t)).2]
    change f t * (-Real.sin t) = 1 * Real.cos t
    rw [one_mul, show f t = Real.cos t / (-Real.sin t) from (rotation_coordinate _).symm,
      div_mul_cancel₀ _ (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi t.property.1 t.property.2).ne')]
  · exact (coset_eq_iff _ _).mpr (by simp [sl2Rotation])

end Langlands.RealCoveringGroups
