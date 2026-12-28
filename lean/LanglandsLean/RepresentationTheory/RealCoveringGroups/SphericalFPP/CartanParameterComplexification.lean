import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanKillingReflection
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexifiedRootEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback

/-! # The actual Cartan complexification of the real parameter space

The restricted Killing form and scalar extension identify complexified
real inducing parameters with the actual complex Cartan. The
identification intertwines the simple root and coroot reflections.
These assertions belong to task 11 of the fixed proof inventory.
-/

noncomputable section

open LieAlgebra LieModule Module
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The actual complexified split Cartan is the complexification of
the real parameter space through the restricted Killing form.
Root reflections correspond to the actual complex Cartan coreflections. -/
theorem exists_cartan_parameter_complexification
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L] :
    let h := complexifiedLieSubalgebra a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ (f : a.root ≃ h.root) (e : (ℂ ⊗[ℝ] Dual ℝ a) ≃ₗ[ℂ] h),
      (∀ (α : a.root) (X : a) (Z : h),
        (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → (f α).1 Z = (α.1 X : ℂ)) ∧
      (∀ α : a.root, ((IsKilling.coroot (f α).1 : h) : ℂ ⊗[ℝ] L) =
        (1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot α.1 : a) : L)) ∧
      (∀ q : Dual ℝ a, (e (1 ⊗ₜ[ℝ] q) : ℂ ⊗[ℝ] L) =
        1 ⊗ₜ[ℝ] ((IsKilling.cartanEquivDual a).symm q : L)) ∧
      ∀ (β : a.root) (x : ℂ ⊗[ℝ] Dual ℝ a),
        e (((IsKilling.rootSystem a).reflection β).toLinearMap.baseChange ℂ x) =
          (IsKilling.rootSystem h).coreflection (f β) (e x) := by
  classical
  intro h
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  obtain ⟨f, hf, hcoroot⟩ := exists_rootEquiv_complexifiedSplitCartan a
  let C := IsKilling.cartanEquivDual a
  let inc := a.incl.toLinearMap.baseChange ℂ
  have hinc : Function.Injective inc :=
    injective_complexification_of_injective a.incl.toLinearMap Subtype.val_injective
  let eA : (ℂ ⊗[ℝ] a) ≃ₗ[ℂ] h := LinearEquiv.ofInjective inc hinc
  let e := (C.symm.baseChange ℝ ℂ).trans eA
  have he (q : Dual ℝ a) : (e (1 ⊗ₜ[ℝ] q) : ℂ ⊗[ℝ] L) =
      1 ⊗ₜ[ℝ] (C.symm q : L) := by
    rfl
  have hreal (β : a.root) (q : Dual ℝ a) :
      C.symm ((IsKilling.rootSystem a).reflection β q) =
        (IsKilling.rootSystem a).coreflection β (C.symm q) := by
    apply C.injective
    rw [C.apply_symm_apply, cartanEquivDual_intertwines_reflection, C.apply_symm_apply]
  have hone (β : a.root) (q : Dual ℝ a) :
      e (((IsKilling.rootSystem a).reflection β).toLinearMap.baseChange ℂ
        (1 ⊗ₜ[ℝ] q)) = (IsKilling.rootSystem h).coreflection (f β) (e (1 ⊗ₜ[ℝ] q)) := by
    rw [LinearMap.baseChange_tmul]
    apply Subtype.ext
    rw [he]
    change 1 ⊗ₜ[ℝ] (C.symm ((IsKilling.rootSystem a).reflection β q) : L) = _
    rw [hreal, RootPairing.coreflection_apply]
    change 1 ⊗ₜ[ℝ] (((IsKilling.rootSystem a).coreflection β (C.symm q) : a) : L) =
      (e (1 ⊗ₜ[ℝ] q) : ℂ ⊗[ℝ] L) -
        (f β).1 (e (1 ⊗ₜ[ℝ] q)) •
          ((IsKilling.coroot (f β).1 : h) : ℂ ⊗[ℝ] L)
    rw [he, hf β (C.symm q) _ (he q), hcoroot, RootPairing.coreflection_apply]
    change 1 ⊗ₜ[ℝ] ((C.symm q : L) - β.1 (C.symm q) • ((IsKilling.coroot β.1 : a) : L)) = _
    simp [TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def]
  refine ⟨f, e, hf, hcoroot, he, ?_⟩
  intro β x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z q =>
    have hx : z ⊗ₜ[ℝ] q = z • ((1 : ℂ) ⊗ₜ[ℝ] q) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hx, map_smul, map_smul, hone, map_smul]
    exact ((IsKilling.rootSystem h).coreflection (f β)).map_smul z _ |>.symm
  | add x y hx hy => simp only [map_add, hx, hy]

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_cartan_parameter_complexification
