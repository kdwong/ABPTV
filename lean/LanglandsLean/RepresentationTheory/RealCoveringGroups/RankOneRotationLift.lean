import RealCoveringGroup.Groups.Matrix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.NormalizedRootHomomorphisms
import Mathlib.Topology.Homotopy.Lifting

/-!
# The actual rank-one rotation and its covering lift

The source is Ma's existing `RealSL 2`, with Mathlib's existing matrix
topology. The matrix rotation is the literal trigonometric curve in that
group. Its identity-based lift is constructed by the existing covering
lifting theorem on the simply connected real line. The subgroup law and
four-pi period are proved from lifting uniqueness and the original
two-element kernel, without assuming a source curve or any period.

The two-pi value is proved to be either one or the original distinguished
kernel element. Its nonidentity value in the connected nontrivial cover,
smooth matrix-group structures, and integration of root homomorphisms
are not asserted here.

The ambient matrix derivative at zero is the value of the existing
`sl2CompactGenerator`. This does not identify the manifold tangent space
of the special linear group.

## Conversion glossary

`RealSL 2` is Ma's abbreviation for the existing determinant-one matrix
group. `ContinuousMap` is the existing bundled continuous map; its coercion
is the same constructed curve in the original covering group. No new
group carrier, topology, or covering structure is introduced.

The home node is `unitary_shimura.rank_one_rotation_lift`, in
`RepresentationTheory.RealCoveringGroups`.
-/

noncomputable section

open scoped Matrix

namespace Langlands.RealCoveringGroups

private instance rankOneRotationEvenCard : Fact (Even (Fintype.card (Fin 2))) :=
  ⟨by decide⟩

/-- The actual rank-one rotation is the determinant-one matrix with entries
cos(t), sin(t), -sin(t), cos(t).

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
def sl2Rotation (t : ℝ) : RealCoveringGroup.RealSL 2 :=
  ⟨!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t], by
    rw [Matrix.det_fin_two]
    change Real.cos t * Real.cos t - Real.sin t * (-Real.sin t) = 1
    nlinarith [Real.sin_sq_add_cos_sq t]⟩

theorem sl2Rotation_inverse_transpose (t : ℝ) :
    ((sl2Rotation t)⁻¹).valᵀ = (sl2Rotation t).val := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Rotation]

theorem sl2Rotation_transpose_mul (t : ℝ) :
    (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have h := congrArg Matrix.transpose (sl2Rotation_inverse_transpose t)
  rw [Matrix.transpose_transpose] at h
  rw [← h, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

/-- The actual matrix rotation starts at the identity.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
@[simp] theorem sl2Rotation_zero : sl2Rotation 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Rotation]

/-- The actual matrix rotation carries addition into matrix multiplication.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
theorem sl2Rotation_add (s t : ℝ) : sl2Rotation (s + t) = sl2Rotation s * sl2Rotation t := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- The actual matrix rotation at pi is minus the identity matrix.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
@[simp] theorem sl2Rotation_pi : sl2Rotation Real.pi = -(1 : RealCoveringGroup.RealSL 2) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Rotation]

/-- The actual linear rotation has a proved period of two pi.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
@[simp] theorem sl2Rotation_two_pi : sl2Rotation (2 * Real.pi) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Rotation]

/-- The actual matrix rotation is continuous for the existing matrix topology.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
theorem continuous_sl2Rotation : Continuous sl2Rotation := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ ↦
    (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] : Matrix (Fin 2) (Fin 2) ℝ))
  fun_prop

/-- In the existing normed matrix space, the actual rotation has derivative
equal to the underlying matrix of the existing normalized compact generator.
This is an ambient derivative, not a special-linear tangent identification.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
theorem sl2Rotation_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ ↦ (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ))
      sl2CompactGenerator.val 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [sl2Rotation, sl2CompactGenerator, sl2E, sl2F,
      LieAlgebra.SpecialLinear.val_single, Matrix.single] using Real.hasDerivAt_cos 0
  · simpa [sl2Rotation, sl2CompactGenerator, sl2E, sl2F,
      LieAlgebra.SpecialLinear.val_single, Matrix.single] using Real.hasDerivAt_sin 0
  · simpa [sl2Rotation, sl2CompactGenerator, sl2E, sl2F,
      LieAlgebra.SpecialLinear.val_single, Matrix.single] using (Real.hasDerivAt_sin 0).fun_neg
  · simpa [sl2Rotation, sl2CompactGenerator, sl2E, sl2F,
      LieAlgebra.SpecialLinear.val_single, Matrix.single] using Real.hasDerivAt_cos 0

section Lift

variable {U : Type*} [Group U] [TopologicalSpace U]

/-- The existing covering lifting theorem constructs the unique continuous
identity-based lift of the actual matrix rotation.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
theorem exists_unique_sl2Rotation_lift
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    ∃! η : C(ℝ, U), η 0 = 1 ∧ (q.proj : U → RealCoveringGroup.RealSL 2) ∘ η = sl2Rotation := by
  exact hq.existsUnique_continuousMap_lifts ⟨sl2Rotation, continuous_sl2Rotation⟩ 0 1
    (by simp)

/-- The rank-one rotation lift is the unique identity-based continuous lift
through the given actual covering projection.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
def sl2RotationLift
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) : C(ℝ, U) :=
  (exists_unique_sl2Rotation_lift q hq).choose

/-- The constructed covering lift starts at the actual identity.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
@[simp] theorem sl2RotationLift_zero
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    sl2RotationLift q hq 0 = 1 :=
  (exists_unique_sl2Rotation_lift q hq).choose_spec.1.1

/-- The constructed covering lift projects to the actual matrix rotation.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
@[simp] theorem sl2RotationLift_proj
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) (t : ℝ) :
    q.proj (sl2RotationLift q hq t) = sl2Rotation t :=
  congrFun (exists_unique_sl2Rotation_lift q hq).choose_spec.1.2 t

variable [IsTopologicalGroup U]

/-- Covering-lift uniqueness proves the subgroup law for the constructed curve.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
theorem sl2RotationLift_add
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) (s t : ℝ) :
    sl2RotationLift q hq (s + t) = sl2RotationLift q hq s * sl2RotationLift q hq t := by
  have heq : (fun x : ℝ ↦ sl2RotationLift q hq (s + x)) =
      fun x : ℝ ↦ sl2RotationLift q hq s * sl2RotationLift q hq x := by
    apply hq.eq_of_comp_eq
      ((sl2RotationLift q hq).continuous.comp (continuous_const.add continuous_id))
      (continuous_const.mul (sl2RotationLift q hq).continuous) (a := (0 : ℝ))
    · funext x
      change q.proj (sl2RotationLift q hq (s + x)) =
        q.proj (sl2RotationLift q hq s * sl2RotationLift q hq x)
      simp only [map_mul, sl2RotationLift_proj, sl2Rotation_add]
    · simp
  exact congrFun heq t

omit [IsTopologicalGroup U] in
/-- The two-pi value of the constructed lift lies in the original two-element kernel.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
theorem sl2RotationLift_two_pi
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    sl2RotationLift q hq (2 * Real.pi) = 1 ∨ sl2RotationLift q hq (2 * Real.pi) = q.z := by
  apply (q.kernel_iff _).mp
  rw [sl2RotationLift_proj, sl2Rotation_two_pi]

/-- The actual covering lift has a proved period of four pi, obtained from
the constructed subgroup law and the original two-element kernel.

Blueprint: unitary_shimura.rank_one_rotation_lift
-/
@[simp] theorem sl2RotationLift_four_pi
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    sl2RotationLift q hq (4 * Real.pi) = 1 := by
  have ht : 4 * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
  rw [ht, sl2RotationLift_add]
  rcases sl2RotationLift_two_pi q hq with h | h
  · simp only [h, one_mul]
  · rw [h]
    exact q.z_mul_z

end Lift

end Langlands.RealCoveringGroups
