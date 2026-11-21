import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLieGroup

/-! # Split multiplication in the matrix parabolic -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "P[" m "]" => cocharacterMatrixStabilizer (B := ℝ) (m)
local notation "L[" m "]" => typeAParabolicLeviSubgroup (m)
local notation "Tₚ[" m "]" => Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -(m) i)
local notation "Tₗ[" m "]" => (Tₚ[m] ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -(-(m) i)))

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication of the actual kernel with the actual Levi is a
homeomorphism onto the matrix parabolic.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
def typeAParabolicSplitHomeomorph (m : J → ℤ) :
    ((typeAParabolicLeviRetraction m).ker × L[m]) ≃ₜ P[m] := by
  let r := typeAParabolicLeviRetraction m
  let s : L[m] →* P[m] := Subgroup.inclusion (show L[m] ≤ P[m] from inf_le_left)
  have hrs (l : L[m]) : r (s l) = l :=
    DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m) l
  have hr : Continuous (r : P[m] → L[m]) := by
    let _ : ChartedSpace ↥Tₚ[m] P[m] := typeAParabolicChartedSpace m
    let _ : ChartedSpace ↥Tₗ[m] L[m] := typeAParabolicLeviChartedSpace m
    exact (contMDiff_typeAParabolicLeviRetraction m).continuous
  have hs : Continuous (s : L[m] → P[m]) :=
    continuous_subtype_val.subtype_mk _
  have hk (g : P[m]) : g * (s (r g))⁻¹ ∈ r.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hrs, mul_inv_cancel]
  let i : P[m] → r.ker × L[m] := fun g ↦ ⟨⟨g * (s (r g))⁻¹, hk g⟩, r g⟩
  refine
    { toFun := fun x ↦ x.1.val * s x.2
      invFun := i
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rintro ⟨u, l⟩
    have h : r (u.val * s l) = l := by
      rw [map_mul, hrs, show r u.val = 1 from u.property, one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change (u.val * s l) * (s (r (u.val * s l)))⁻¹ = u.val
      rw [h, mul_inv_cancel_right]
    · exact h
  · intro g
    change (g * (s (r g))⁻¹) * s (r g) = g
    exact inv_mul_cancel_right _ _
  · exact (continuous_subtype_val.comp continuous_fst).mul (hs.comp continuous_snd)
  · exact ((continuous_id.mul (hs.comp hr).inv).subtype_mk _).prodMk hr

/-- The split multiplication formula is literal multiplication in the
parabolic subgroup. -/
theorem typeAParabolicSplitHomeomorph_apply (m : J → ℤ)
    (u : (typeAParabolicLeviRetraction m).ker) (l : L[m]) :
    typeAParabolicSplitHomeomorph m (u, l) = u.val *
      Subgroup.inclusion (show L[m] ≤ P[m] from inf_le_left) l :=
  rfl

end Langlands.RealCoveringGroups
