import LanglandsLean.AlgebraicGroups.RootData.LieRootSystem
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The centralizer of the imaginary part of a Cartan parameter

The imaginary part is identified with a Cartan element by the restriction
of the Killing form. Its Lie centralizer is taken in the original Lie algebra.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section Centralizer

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

/-- The Cartan element dual to the imaginary part of the parameter under
the restriction of the Killing form.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
def imaginaryParameterElement (ν : a →ₗ[ℝ] ℂ) : a :=
  (IsKilling.cartanEquivDual a).symm (Complex.imLm.comp ν)

/-- The Lie centralizer of the Cartan element dual to the imaginary part.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
def imaginaryParameterCentralizer (ν : a →ₗ[ℝ] ℂ) : LieSubalgebra ℝ L where
  carrier := {x | ⁅(imaginaryParameterElement a ν : L), x⁆ = 0}
  zero_mem' := lie_zero _
  add_mem' := fun hx hy ↦ by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [lie_add, hx, hy, add_zero]
  smul_mem' := fun t x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [lie_smul, hx, smul_zero]
  lie_mem' := fun hx hy ↦ by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [leibniz_lie, hx, hy, zero_lie, lie_zero, add_zero]

/-- A root vanishes on the Killing-form dual exactly when its coroot is
annihilated by the imaginary part of the parameter.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem root_imaginaryParameterElement_eq_zero_iff (ν : a →ₗ[ℝ] ℂ)
    (α : Weight ℝ a L) (hα : α.IsNonZero) :
    α (imaginaryParameterElement a ν) = 0 ↔ (ν (IsKilling.coroot α)).im = 0 := by
  let h := imaginaryParameterElement a ν
  have hdual : traceForm ℝ a L h (IsKilling.coroot α) = (ν (IsKilling.coroot α)).im := by
    change IsKilling.cartanEquivDual a ((IsKilling.cartanEquivDual a).symm
      (Complex.imLm.comp ν)) (IsKilling.coroot α) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [← hdual, traceForm_comm, IsKilling.traceForm_coroot]
  have hn := IsKilling.root_apply_cartanEquivDual_symm_ne_zero hα
  simp [h, smul_eq_mul, hn]

/-- A root is nonnegative on the Killing-form dual if and only if the
imaginary part of the parameter is nonnegative on its coroot.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem root_imaginaryParameterElement_nonneg_iff (ν : a →ₗ[ℝ] ℂ)
    (α : Weight ℝ a L) (hα : α.IsNonZero) :
    0 ≤ α (imaginaryParameterElement a ν) ↔ 0 ≤ (ν (IsKilling.coroot α)).im := by
  let h := imaginaryParameterElement a ν
  let k : ℝ := 2 * (α ((IsKilling.cartanEquivDual a).symm α))⁻¹
  have hk₀ : k ≠ 0 :=
    mul_ne_zero (by norm_num) (inv_ne_zero (IsKilling.root_apply_cartanEquivDual_symm_ne_zero hα))
  let y := IsKilling.coroot α
  have hform : 0 ≤ traceForm ℝ a L y y := by
    classical
    rw [traceForm_eq_sum_finrank_nsmul_mul]
    exact Finset.sum_nonneg (fun χ _ ↦ nsmul_nonneg (mul_self_nonneg (χ y)) _)
  have hy : traceForm ℝ a L y y = k * 2 := by
    rw [IsKilling.traceForm_coroot α y, IsKilling.root_apply_coroot hα]
    norm_num [k, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  have hk : 0 < k := by
    rw [hy] at hform
    exact lt_of_le_of_ne (by linarith) (Ne.symm hk₀)
  have hdual : traceForm ℝ a L h y = (ν y).im := by
    change IsKilling.cartanEquivDual a ((IsKilling.cartanEquivDual a).symm
      (Complex.imLm.comp ν)) y = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [← hdual, traceForm_comm, IsKilling.traceForm_coroot α h]
  simpa [h, k, nsmul_eq_mul, smul_eq_mul, mul_assoc] using
    (mul_nonneg_iff_of_pos_left (b := α h) hk).symm

/-- A nonzero root vector belongs to the imaginary-parameter centralizer
exactly when the parameter is real on its coroot.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem mem_imaginaryParameterCentralizer_iff (ν : a →ₗ[ℝ] ℂ)
    (α : Weight ℝ a L) (hα : α.IsNonZero) {x : L}
    (hx : x ∈ rootSpace a α) (hx₀ : x ≠ 0) :
    x ∈ imaginaryParameterCentralizer a ν ↔ (ν (IsKilling.coroot α)).im = 0 := by
  change ⁅(imaginaryParameterElement a ν : L), x⁆ = 0 ↔ _
  have hb : ⁅(imaginaryParameterElement a ν : L), x⁆ = α (imaginaryParameterElement a ν) • x :=
    IsKilling.lie_eq_smul_of_mem_rootSpace hx (imaginaryParameterElement a ν)
  rw [hb, smul_eq_zero, or_iff_left hx₀]
  exact root_imaginaryParameterElement_eq_zero_iff a ν α hα

/-- A root space is contained in the imaginary-parameter centralizer exactly
when the imaginary part of the parameter vanishes on its coroot.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem rootSpace_le_imaginaryParameterCentralizer_iff (ν : a →ₗ[ℝ] ℂ)
    (α : Weight ℝ a L) (hα : α.IsNonZero) :
    (rootSpace a α).toSubmodule ≤ (imaginaryParameterCentralizer a ν).toSubmodule ↔
      (ν (IsKilling.coroot α)).im = 0 := by
  constructor
  · intro h
    by_contra hn
    apply α.genWeightSpace_ne_bot
    rw [LieSubmodule.eq_bot_iff]
    intro x hx
    by_contra hx₀
    exact hn ((mem_imaginaryParameterCentralizer_iff a ν α hα hx hx₀).mp (h hx))
  · intro h x hx
    by_cases hx₀ : x = 0
    · simp [hx₀]
    · exact (mem_imaginaryParameterCentralizer_iff a ν α hα hx hx₀).mpr h

end Centralizer

section Parameters

variable {A A' : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']

/-- Restriction to the span of the coroots on which the imaginary part
vanishes gives a real parameter.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem im_eq_zero_of_mem_span_of_coroots (ν : A →ₗ[ℝ] ℂ) (C : Set A)
    (hC : ∀ x ∈ C, (ν x).im = 0) {x : A} (hx : x ∈ Submodule.span ℝ C) :
    (ν x).im = 0 := by
  have hspan : Submodule.span ℝ C ≤ (Complex.imLm.comp ν).ker :=
    Submodule.span_le.mpr hC
  exact hspan hx

/-- For a dominant imaginary part, the coroots on which it vanishes are
exactly the coroots in the real span of the vanishing simple coroots.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem coroot_mem_span_vanishing_simple_iff {I X : Type*} [AddCommGroup X] [Module ℝ X]
    {P : RootPairing I ℝ X A} (b : P.Base) (ν : A →ₗ[ℝ] ℂ)
    (hdom : ∀ j ∈ b.support, 0 ≤ (ν (P.coroot j)).im) (i : I) :
    P.coroot i ∈ Submodule.span ℝ (P.coroot '' {j ∈ b.support | (ν (P.coroot j)).im = 0}) ↔
      (ν (P.coroot i)).im = 0 := by
  classical
  constructor
  · intro h
    refine im_eq_zero_of_mem_span_of_coroots ν _ ?_ h
    rintro _ ⟨j, hj, rfl⟩
    exact hj.2
  · intro hi
    obtain ⟨f, -, hf⟩ := b.flip.exists_root_eq_sum_nat_or_neg i
    change P.coroot i = (∑ j ∈ b.support, f j • P.coroot j) ∨
      P.coroot i = -(∑ j ∈ b.support, f j • P.coroot j) at hf
    let η := Complex.imLm.comp ν
    have hz : η (∑ j ∈ b.support, f j • P.coroot j) = 0 := by
      rcases hf with h | h
      · exact h ▸ hi
      · have he : η (P.coroot i) = 0 := hi
        rw [h, map_neg, neg_eq_zero] at he
        exact he
    rw [map_sum] at hz
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj ↦ by rw [map_nsmul]; exact nsmul_nonneg (hdom j hj) _)).mp hz
    have hs : (∑ j ∈ b.support, f j • P.coroot j) ∈
        Submodule.span ℝ (P.coroot '' {j ∈ b.support | (ν (P.coroot j)).im = 0}) := by
      apply Submodule.sum_mem
      intro j hj
      by_cases hfj : f j = 0
      · simp [hfj]
      · have he := hterm j hj
        rw [map_nsmul, nsmul_eq_mul, mul_eq_zero] at he
        have hj0 : (ν (P.coroot j)).im = 0 := he.resolve_left (by exact_mod_cast hfj)
        have hm : P.coroot j ∈ P.coroot '' {k ∈ b.support | (ν (P.coroot k)).im = 0} :=
          Set.mem_image_of_mem _ ⟨hj, hj0⟩
        exact nsmul_mem (Submodule.subset_span hm) _
    rcases hf with h | h
    · exact h ▸ hs
    · rw [h]
      exact Submodule.neg_mem _ hs

/-- A positive coroot factor preserves vanishing of the imaginary part
under the transpose of the comparison.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem im_transpose_coroot_eq_zero_iff (ν : A →ₗ[ℝ] ℂ) (D : A' →ₗ[ℝ] A)
    (x : A) (x' : A') (c : ℝ) (hc : 0 < c) (hD : D x' = c • x) :
    ((ν.comp D) x').im = 0 ↔ (ν x).im = 0 := by
  simp [hD, Complex.real_smul, hc.ne']

/-- An exponential character on a real central Lie algebra has unit modulus
at every exponential exactly when its parameter is purely imaginary.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem norm_exp_parameter_eq_one_iff (ν : A →ₗ[ℝ] ℂ) :
    (∀ x, ‖Complex.exp (ν x)‖ = 1) ↔ ∀ x, (ν x).re = 0 := by
  simp only [Complex.norm_exp, ← Real.exp_zero, Real.exp_eq_exp]

end Parameters

end Langlands.RealCoveringGroups
