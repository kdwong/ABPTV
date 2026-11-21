import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalImaginaryWeylGeneration

/-! # The central and derived parameters of the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule RootPairing
open scoped ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A Weyl comparison with the negative conjugate of a parameter whose
imaginary part is dominant forces the parameter to be purely imaginary
on the central Cartan of the imaginary-parameter Levi and real on the
span of its coroots.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLevi_center_realPart_eq_zero_and_coroot_imagPart_eq_zero
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [AddCommGroup A] [Module ℝ A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (c : a ≃ₗ[ℝ] A) (ν : A →ₗ[ℝ] ℂ)
    (b : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ b.support, 0 ≤ (ν (c (IsKilling.coroot i.1))).im)
    (w : (IsKilling.rootSystem a).weylGroup) :
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c
    ν = w • (-(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)) →
    (∀ x ∈ imaginaryLeviCenterCartan a (ν.comp c.toLinearMap), (ν (c x)).re = 0) ∧
      ∀ x ∈ imaginaryLeviCorootSpan a (ν.comp c.toLinearMap), (ν (c x)).im = 0 := by
  intro _ hw
  let P := IsKilling.rootSystem a
  let S : Set P.weylGroup := weylGroup.ofIdx P ''
    {i | i ∈ b.support ∧ (ν (c (IsKilling.coroot i.1))).im = 0}
  have hwS : w ∈ Subgroup.closure S :=
    original_weyl_mem_closure_imaginaryLevi_simple_reflections a c ν b hdom w hw
  constructor
  · intro x hx
    have hfix (v : P.weylGroup) (hv : v ∈ Subgroup.closure S) :
        Equiv.coweightEquiv P P v.val x = x := by
      refine Subgroup.closure_induction (p := fun v _ ↦ Equiv.coweightEquiv P P v.val x = x)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, ⟨_, hi⟩, rfl⟩
        have hz (j : {α : a.root // (ν (c (IsKilling.coroot α.1))).im = 0}) :
            j.1.1 x = 0 := by
          have hx' := hx
          simp only [imaginaryLeviCenterCartan, Submodule.mem_iInf, LinearMap.mem_ker] at hx'
          exact hx' j
        have hzero := hz ⟨i, hi⟩
        change Equiv.coweightEquiv P P (Equiv.reflection P i) x = x
        rw [Equiv.reflection_coweightEquiv, P.coreflection_apply]
        change x - i.1 x • P.coroot i = x
        rw [hzero, zero_smul, sub_zero]
      · change Equiv.coweightEquiv P P (1 : P.Aut) x = x
        have h := congrArg MulOpposite.unop ((Equiv.coweightHom P).map_one)
        change Equiv.coweightEquiv P P 1 = LinearEquiv.refl ℝ a at h
        rw [h, LinearEquiv.refl_apply]
      · intro u v _ _ hu hv
        have h := congrArg MulOpposite.unop ((Equiv.coweightHom P).map_mul u.val v.val)
        change Equiv.coweightEquiv P P (u * v).val =
          Equiv.coweightEquiv P P v.val * Equiv.coweightEquiv P P u.val at h
        rw [h, LinearEquiv.mul_apply, hu, hv]
      · intro u _ hu
        change Equiv.coweightEquiv P P u.val⁻¹ x = x
        rw [Equiv.coweightEquiv_inv]
        change (Equiv.coweightEquiv P P u.val).symm x = x
        exact (congrArg (Equiv.coweightEquiv P P u.val).symm hu).symm.trans
          ((Equiv.coweightEquiv P P u.val).symm_apply_apply x)
    have h := DFunLike.congr_fun hw (c x)
    change ν (c x) =
      -conj (ν (c ((Equiv.coweightEquiv P P w.val) (c.symm (c x))))) at h
    rw [c.symm_apply_apply, hfix w hwS] at h
    have hre : (ν (c x)).re = -(ν (c x)).re := by
      simpa only [Complex.neg_re, Complex.conj_re] using congrArg Complex.re h
    linarith
  · exact fun _ hx ↦ im_eq_zero_on_imaginaryLeviCorootSpan a (ν.comp c.toLinearMap) hx

end Langlands.RealCoveringGroups
