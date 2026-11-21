import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-! # The adjoint involution of the complex enveloping algebra of a real Lie algebra -/

noncomputable section

open LieAlgebra MulOpposite UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

local notation "𝔤" => ℂ ⊗[ℝ] L
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

/-- Conjugation of a complexified real Lie algebra acts by conjugation
on the scalar and fixes the real Lie algebra.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
def complexificationConjugation : 𝔤 →ₗ⁅ℝ⁆ 𝔤 :=
  LieAlgebra.ExtendScalars.map Complex.conjAe.toAlgHom (LieHom.id : L →ₗ⁅ℝ⁆ L)

@[simp] theorem complexificationConjugation_tmul (c : ℂ) (X : L) :
    complexificationConjugation L (c ⊗ₜ[ℝ] X) = conj c ⊗ₜ[ℝ] X := rfl

theorem complexificationConjugation_smul (c : ℂ) (z : 𝔤) :
    complexificationConjugation L (c • z) = conj c • complexificationConjugation L z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a X =>
      rw [TensorProduct.smul_tmul', complexificationConjugation_tmul,
        complexificationConjugation_tmul, TensorProduct.smul_tmul']
      simp only [smul_eq_mul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

@[simp] theorem complexificationConjugation_involutive (z : 𝔤) :
    complexificationConjugation L (complexificationConjugation L z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a X => simp only [complexificationConjugation_tmul, Complex.conj_conj]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
private def complexEnvelopingAdjointLieHom :
    let _ : Algebra ℂ (U)ᵐᵒᵖ := Algebra.compHom (U)ᵐᵒᵖ (starRingEnd ℂ)
    𝔤 →ₗ⁅ℂ⁆ (U)ᵐᵒᵖ := by
  intro h
  letI : Algebra ℂ (U)ᵐᵒᵖ := h
  refine
    { toFun := fun x ↦ -op (ιU (complexificationConjugation L x))
      map_add' := fun x y ↦ by simp only [map_add, op_add, neg_add]
      map_smul' := ?_
      map_lie' := ?_ }
  · intro c x
    apply unop_injective
    change -ιU (complexificationConjugation L (c • x)) =
      conj c • (-ιU (complexificationConjugation L x))
    rw [complexificationConjugation_smul, map_smul, smul_neg]
  · intro x y
    change -op (ιU (complexificationConjugation L ⁅x, y⁆)) =
      ⁅-op (ιU (complexificationConjugation L x)), -op (ιU (complexificationConjugation L y))⁆
    rw [(complexificationConjugation L).map_lie, (UniversalEnvelopingAlgebra.ι ℂ).map_lie]
    apply unop_injective
    simp only [LieRing.of_associative_ring_bracket, unop_neg, unop_op,
      unop_sub, unop_mul, neg_mul_neg, neg_sub]

set_option backward.isDefEq.respectTransparency false in
private def complexEnvelopingAdjointHom : U →+* (U)ᵐᵒᵖ := by
  let : Algebra ℂ (U)ᵐᵒᵖ := Algebra.compHom (U)ᵐᵒᵖ (starRingEnd ℂ)
  exact (UniversalEnvelopingAlgebra.lift ℂ (complexEnvelopingAdjointLieHom L)).toRingHom

/-- The adjoint of an element of the complex enveloping algebra of a
real Lie algebra extends minus conjugation and reverses multiplication.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
def complexEnvelopingAdjoint (u : U) : U :=
  unop (complexEnvelopingAdjointHom L u)

@[simp] theorem complexEnvelopingAdjoint_add (u v : U) :
    complexEnvelopingAdjoint L (u + v) =
      complexEnvelopingAdjoint L u + complexEnvelopingAdjoint L v := by
  simp only [complexEnvelopingAdjoint, map_add, unop_add]

@[simp] theorem complexEnvelopingAdjoint_neg (u : U) :
    complexEnvelopingAdjoint L (-u) = -complexEnvelopingAdjoint L u := by
  simp only [complexEnvelopingAdjoint, map_neg, unop_neg]

@[simp] theorem complexEnvelopingAdjoint_mul (u v : U) :
    complexEnvelopingAdjoint L (u * v) =
      complexEnvelopingAdjoint L v * complexEnvelopingAdjoint L u := by
  simp only [complexEnvelopingAdjoint, map_mul, unop_mul]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem complexEnvelopingAdjoint_ι (z : 𝔤) :
    complexEnvelopingAdjoint L (ιU z) = -ιU (complexificationConjugation L z) := by
  let : Algebra ℂ (U)ᵐᵒᵖ := Algebra.compHom (U)ᵐᵒᵖ (starRingEnd ℂ)
  change unop (UniversalEnvelopingAlgebra.lift ℂ (complexEnvelopingAdjointLieHom L) (ιU z)) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem complexEnvelopingAdjoint_algebraMap (c : ℂ) :
    complexEnvelopingAdjoint L (algebraMap ℂ U c) = algebraMap ℂ U (conj c) := by
  let : Algebra ℂ (U)ᵐᵒᵖ := Algebra.compHom (U)ᵐᵒᵖ (starRingEnd ℂ)
  change unop (UniversalEnvelopingAlgebra.lift ℂ (complexEnvelopingAdjointLieHom L)
    (algebraMap ℂ U c)) = _
  rw [AlgHom.commutes]
  rfl

/-- The adjoint on the complex enveloping algebra is involutive.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
@[simp] theorem complexEnvelopingAdjoint_involutive (u : U) :
    complexEnvelopingAdjoint L (complexEnvelopingAdjoint L u) = u := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι z => simp only [complexEnvelopingAdjoint_ι, complexEnvelopingAdjoint_neg,
      complexificationConjugation_involutive, neg_neg]
  | algebraMap c => simp only [complexEnvelopingAdjoint_algebraMap, Complex.conj_conj]
  | add u v hu hv => simp only [complexEnvelopingAdjoint_add, hu, hv]
  | mul u v hu hv => simp only [complexEnvelopingAdjoint_mul, hu, hv]

end Langlands.RealCoveringGroups
