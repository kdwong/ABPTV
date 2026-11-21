import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanTraceComparison
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
/-- The trace on a Cartan element in a Lie algebra whose image is the
Cartan subalgebra and a specified sum of root spaces is the sum of the
specified roots evaluated at that element.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem trace_ad_eq_sum_selected_roots
    {P G : Type*}
    [LieRing P] [LieAlgebra ℝ P] [FiniteDimensional ℝ P]
    [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G] [IsKilling ℝ G]
    (a : LieSubalgebra ℝ G) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a G]
    (R : Set a.root) [Fintype R] (f : P →ₗ⁅ℝ⁆ G) (hf : Function.Injective f)
    (hspan : f.toLinearMap.range = a.toSubmodule ⊔ ⨆ α : R, (rootSpace a α.1.1).toSubmodule)
    (X : P) (hX : f X ∈ a) :
    LinearMap.trace ℝ P (LieAlgebra.ad ℝ P X) = ∑ α : R, α.1.1 ⟨f X, hX⟩ := by
  classical
  let w : Option R → a → ℝ := fun j ↦ j.elim 0 fun α ↦ α.1.1
  have hw : Function.Injective w := by
    intro i j hij
    cases i with
    | none =>
        cases j with
        | none => rfl
        | some β => exact False.elim (a.isNonZero_coe_root β.1 hij.symm)
    | some α =>
        cases j with
        | none => exact False.elim (a.isNonZero_coe_root α.1 hij)
        | some β =>
            congr 1
            apply Subtype.ext
            apply Subtype.ext
            exact DFunLike.coe_injective hij
  let V (j : Option R) := (rootSpace a (w j)).toSubmodule
  have hInd : iSupIndep V :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℝ a G)).comp hw
  have hV : f.toLinearMap.range = ⨆ j, V j := by
    rw [iSup_option, hspan]
    change _ = (rootSpace a 0).toSubmodule ⊔ _
    rw [rootSpace_zero_eq]
    rfl
  let Y : a := ⟨f X, hX⟩
  have hEig (j : Option R) (y : G) (hy : y ∈ V j) :
      ⁅f X, y⁆ = w j Y • y := IsKilling.lie_eq_smul_of_mem_rootSpace hy Y
  rw [trace_ad_eq_sum_of_lifted_eigenspaces f hf V hInd hV X (fun j ↦ w j Y) hEig,
    Fintype.sum_option]
  change 0 * _ + _ = _
  rw [zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro α _
  change α.1.1 Y * (Module.finrank ℝ (rootSpace a α.1.1) : ℝ) = α.1.1 Y
  rw [IsKilling.finrank_rootSpace_eq_one α.1.1 (a.isNonZero_coe_root α.1), Nat.cast_one, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Opposite roots cancel in the sum over the roots whose coroots
are annihilated by the imaginary part of the parameter.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem sum_roots_of_imaginary_parameter_zero
    {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G] [IsKilling ℝ G]
    (a : LieSubalgebra ℝ G) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a G]
    (ν : a →ₗ[ℝ] ℂ) (X : a) :
    let Z := {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}
    let : Fintype Z := Fintype.ofFinite _
    ∑ α : Z, α.1.1 X = 0 := by
  classical
  intro Z
  let : Fintype Z := Fintype.ofFinite _
  let negRoot (α : a.root) : a.root :=
    ⟨-α.1, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      using (a.isNonZero_coe_root α).neg⟩
  let negZ (α : Z) : Z := ⟨negRoot α.1, by
    change (ν (IsKilling.coroot (-α.1.1))).im = 0
    rw [IsKilling.coroot_neg, map_neg, Complex.neg_im, α.property, neg_zero]⟩
  have hneg (α : Z) : negZ (negZ α) = α := by
    apply Subtype.ext
    apply Subtype.ext
    exact neg_neg α.1.1
  let e : Z ≃ Z := ⟨negZ, negZ, hneg, hneg⟩
  have h := Fintype.sum_equiv e (fun α ↦ α.1.1 X) (fun α ↦ -(α.1.1 X)) (fun α ↦ by
    change α.1.1 X = -((-α.1.1 : Weight ℝ a G) X)
    exact (neg_neg _).symm)
  rw [Finset.sum_neg_distrib] at h
  linarith only [h]

end Langlands.RealCoveringGroups
