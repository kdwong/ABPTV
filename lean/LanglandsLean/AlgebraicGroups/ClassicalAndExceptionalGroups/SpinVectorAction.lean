import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinGroupTopology

/-!
# The action of the real Spin group on its quadratic space

The Clifford inclusion admits a linear left inverse. Conjugation in the
existing Clifford algebra restricts to the original quadratic space and
gives a continuous representation of the existing Spin group.
-/

noncomputable section

open CliffordAlgebra

namespace Langlands.ClassicalAndExceptionalGroups

section Field

variable {k : Type*} [Field k] [CharZero k] {M : Type*} [AddCommGroup M] [Module k M]

local instance spinVectorTwoInvertibleOverField : Invertible (2 : k) :=
  invertibleOfNonzero (by norm_num)

/-- Projection onto the vector subspace, using the existing exterior
algebra comparison and the exterior degree-one projection. -/
def cliffordVectorProjectionOverField (Q : QuadraticForm k M) : CliffordAlgebra Q →ₗ[k] M :=
  ExteriorAlgebra.ιInv.comp (CliffordAlgebra.equivExterior Q).toLinearMap

/-- The vector projection is a left inverse to the original Clifford inclusion.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
@[simp] theorem cliffordVectorProjectionOverField_ι (Q : QuadraticForm k M) (v : M) :
    cliffordVectorProjectionOverField Q (CliffordAlgebra.ι Q v) = v := by
  change ExteriorAlgebra.ιInv (CliffordAlgebra.equivExterior Q (CliffordAlgebra.ι Q v)) = v
  rw [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
    CliffordAlgebra.changeForm_ι]
  exact ExteriorAlgebra.ι_leftInverse v

/-- The original vector inclusion in the Clifford algebra over a field of characteristic zero is injective.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem clifford_ι_injective_over_field (Q : QuadraticForm k M) :
    Function.Injective (CliffordAlgebra.ι Q : M → CliffordAlgebra Q) :=
  (show Function.LeftInverse (cliffordVectorProjectionOverField Q) (CliffordAlgebra.ι Q) from
    cliffordVectorProjectionOverField_ι Q).injective

end Field

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

local instance spinVectorTwoInvertible : Invertible (2 : ℝ) :=
  invertibleOfNonzero (by norm_num)

/-- Projection onto the vector subspace, using the existing exterior
algebra comparison and the exterior degree-one projection. -/
def cliffordVectorProjection (Q : QuadraticForm ℝ M) : CliffordAlgebra Q →ₗ[ℝ] M :=
  cliffordVectorProjectionOverField Q

/-- The vector projection is a left inverse to the original Clifford inclusion.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
@[simp] theorem cliffordVectorProjection_ι (Q : QuadraticForm ℝ M) (v : M) :
    cliffordVectorProjection Q (CliffordAlgebra.ι Q v) = v :=
  cliffordVectorProjectionOverField_ι Q v

/-- The original vector inclusion in the real Clifford algebra is injective.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem clifford_ι_injective (Q : QuadraticForm ℝ M) :
    Function.Injective (CliffordAlgebra.ι Q : M → CliffordAlgebra Q) :=
  (show Function.LeftInverse (cliffordVectorProjection Q) (CliffordAlgebra.ι Q) from
    cliffordVectorProjection_ι Q).injective

private def spinVectorLinear (Q : QuadraticForm ℝ M) (u : spinGroup Q) : Module.End ℝ M where
  toFun v := cliffordVectorProjection Q
    ((u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : spinGroup Q))
  map_add' v w := by simp only [map_add, mul_add, add_mul]
  map_smul' a v := by simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

private theorem ι_spinVectorLinear (Q : QuadraticForm ℝ M) (u : spinGroup Q) (v : M) :
    CliffordAlgebra.ι Q (spinVectorLinear Q u v) =
      (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : spinGroup Q) := by
  have h := spinGroup.conjAct_smul_ι_mem_range_ι (x := spinGroup.toUnits u) u.property v
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv] at h
  change (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : spinGroup Q) ∈
    LinearMap.range (CliffordAlgebra.ι Q) at h
  obtain ⟨w, hw⟩ := h
  change CliffordAlgebra.ι Q (cliffordVectorProjection Q
    ((u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : spinGroup Q))) = _
  rw [← hw, cliffordVectorProjection_ι]

private theorem spinVectorLinear_one (Q : QuadraticForm ℝ M) :
    spinVectorLinear Q 1 = 1 := by
  ext v
  apply clifford_ι_injective Q
  rw [ι_spinVectorLinear]
  simp

private theorem spinVectorLinear_mul (Q : QuadraticForm ℝ M) (u v : spinGroup Q) :
    spinVectorLinear Q (u * v) = spinVectorLinear Q u * spinVectorLinear Q v := by
  ext w
  apply clifford_ι_injective Q
  rw [ι_spinVectorLinear, Module.End.mul_apply, ι_spinVectorLinear, ι_spinVectorLinear,
    mul_inv_rev]
  change ((u : CliffordAlgebra Q) * (v : CliffordAlgebra Q)) * CliffordAlgebra.ι Q w *
      ((v⁻¹ : spinGroup Q) * (u⁻¹ : spinGroup Q) : spinGroup Q) =
    (u : CliffordAlgebra Q) *
      ((v : CliffordAlgebra Q) * CliffordAlgebra.ι Q w * (v⁻¹ : spinGroup Q)) * (u⁻¹ : spinGroup Q)
  simp only [Submonoid.coe_mul, mul_assoc]

/-- The defining representation of the actual real Spin group on its
original vector space.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
def spinVectorAction (Q : QuadraticForm ℝ M) : spinGroup Q →* (Module.End ℝ M)ˣ where
  toFun u :=
    ⟨spinVectorLinear Q u, spinVectorLinear Q u⁻¹,
      by rw [← spinVectorLinear_mul, mul_inv_cancel, spinVectorLinear_one],
      by rw [← spinVectorLinear_mul, inv_mul_cancel, spinVectorLinear_one]⟩
  map_one' := Units.ext (spinVectorLinear_one Q)
  map_mul' u v := Units.ext (spinVectorLinear_mul Q u v)

/-- The action is intertwined with actual Clifford conjugation by the
original vector inclusion.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem ι_spinVectorAction (Q : QuadraticForm ℝ M) (u : spinGroup Q) (v : M) :
    CliffordAlgebra.ι Q ((spinVectorAction Q u : Module.End ℝ M) v) =
      (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : spinGroup Q) :=
  ι_spinVectorLinear Q u v

/-- Clifford conjugation by the actual Spin group preserves the quadratic form.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem spinVectorAction_preserves (Q : QuadraticForm ℝ M) (u : spinGroup Q) (v : M) :
    Q ((spinVectorAction Q u : Module.End ℝ M) v) = Q v := by
  let U : CliffordAlgebra Q := u
  let V : CliffordAlgebra Q := (u⁻¹ : spinGroup Q)
  let X := CliffordAlgebra.ι Q v
  have hUV : U * V = 1 := congrArg Subtype.val (mul_inv_cancel u)
  have hVU : V * U = 1 := congrArg Subtype.val (inv_mul_cancel u)
  apply (algebraMap ℝ (CliffordAlgebra Q)).injective
  rw [← CliffordAlgebra.ι_sq_scalar, ι_spinVectorAction]
  change (U * X * V) * (U * X * V) = algebraMap ℝ (CliffordAlgebra Q) (Q v)
  calc
    _ = U * (X * (V * U) * X) * V := by simp only [mul_assoc]
    _ = U * (X * X) * V := by rw [hVU, mul_one]
    _ = algebraMap ℝ (CliffordAlgebra Q) (Q v) := by
      change U * (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q v) * V = _
      rw [CliffordAlgebra.ι_sq_scalar, (Algebra.commutes (Q v) U).symm,
        mul_assoc, hUV, mul_one]

section Continuity

variable [FiniteDimensional ℝ M] [TopologicalSpace M] [IsModuleTopology ℝ M]
  (Q : QuadraticForm ℝ M)
  [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
  [TopologicalSpace (Module.End ℝ M)] [IsModuleTopology ℝ (Module.End ℝ M)]

/-- The defining representation is continuous for the original module
topologies on the Clifford algebra and the endomorphism algebra.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem continuous_spinVectorAction : Continuous (spinVectorAction Q) := by
  let : ContinuousAdd M := IsModuleTopology.toContinuousAdd ℝ M
  let : ContinuousAdd (Module.End ℝ M) := IsModuleTopology.toContinuousAdd ℝ (Module.End ℝ M)
  let : FiniteDimensional ℝ (CliffordAlgebra Q) := finiteDimensional_cliffordAlgebra Q
  let : IsTopologicalRing (CliffordAlgebra Q) :=
    IsModuleTopology.isTopologicalRing ℝ (CliffordAlgebra Q)
  let : IsTopologicalGroup (spinGroup Q) := isTopologicalGroup_spinGroup Q
  have he (v : M) : Continuous (fun u : spinGroup Q ↦ (spinVectorAction Q u : Module.End ℝ M) v) :=
    (IsModuleTopology.continuous_of_linearMap (cliffordVectorProjection Q)).comp
      ((continuous_subtype_val.mul continuous_const).mul
        (continuous_subtype_val.comp continuous_inv))
  let b := Module.finBasis ℝ M
  have hc : Continuous (fun u : spinGroup Q ↦ (spinVectorAction Q u : Module.End ℝ M)) := by
    have hb := IsModuleTopology.continuous_of_linearMap (b.constr (M' := M) ℝ).toLinearMap
    have h := hb.comp (continuous_pi fun i ↦ he (b i))
    convert h using 1
    funext u
    apply b.ext
    intro i
    exact (b.constr_basis (M' := M) ℝ
      (fun j ↦ (spinVectorAction Q u : Module.End ℝ M) (b j)) i).symm
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  have hi := hc.comp (continuous_inv : Continuous (Inv.inv : spinGroup Q → spinGroup Q))
  change Continuous (fun u : spinGroup Q ↦ (spinVectorAction Q u⁻¹ : Module.End ℝ M)) at hi
  simpa only [map_inv] using hi

end Continuity

end Langlands.ClassicalAndExceptionalGroups
