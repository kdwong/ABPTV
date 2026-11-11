import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.TransferInstance
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Derivation.Lie

/-!
# Left-invariant derivations on a coordinate algebra

The counit defines the coefficient action on derivations at the identity.
Comultiplication extends each such derivation to a left-invariant derivation.

## Knowledge base

The home entry is `linear_algebraic_groups.lie_algebra_of_algebraic_group`.
-/

open scoped TensorProduct

namespace Langlands.LinearAlgebraicGroups

variable (k A : Type*) [CommRing k] [CommRing A] [Bialgebra k A]

/-- The coefficient action at the identity of an affine group. -/
abbrev counitAlgebra : Algebra A k := (Bialgebra.counitAlgHom k A).toRingHom.toAlgebra

attribute [local instance] counitAlgebra

private def tangentToDualNumbers (d : Derivation k A k) : A →ₐ[k] DualNumber A where
  toFun a := ⟨algebraMap k A (Coalgebra.counit a), algebraMap k A (d a)⟩
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · change algebraMap k A (Coalgebra.counit (a + b)) =
        algebraMap k A (Coalgebra.counit a) + algebraMap k A (Coalgebra.counit b)
      simp
    · change algebraMap k A (d (a + b)) = algebraMap k A (d a) + algebraMap k A (d b)
      simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · change algebraMap k A (Coalgebra.counit (a * b)) =
        algebraMap k A (Coalgebra.counit a) * algebraMap k A (Coalgebra.counit b)
      simp
    · change algebraMap k A (d (a * b)) =
        algebraMap k A (Coalgebra.counit a) * algebraMap k A (d b) +
          algebraMap k A (d a) * algebraMap k A (Coalgebra.counit b)
      rw [d.leibniz]
      change algebraMap k A (Coalgebra.counit a * d b + Coalgebra.counit b * d a) = _
      rw [map_add, map_mul, map_mul, mul_comm (algebraMap k A (Coalgebra.counit b))]
  commutes' r := by
    apply TrivSqZeroExt.ext
    · exact congrArg (algebraMap k A) ((Bialgebra.counitAlgHom k A).commutes r)
    · change algebraMap k A (d (algebraMap k A r)) = 0
      simp

private def translateDualNumbers (d : Derivation k A k) : A ⊗[k] A →ₐ[k] DualNumber A :=
  Algebra.TensorProduct.lift (TrivSqZeroExt.inlAlgHom k A A) (tangentToDualNumbers k A d)
    (fun _ _ ↦ Commute.all ..)

private theorem translateDualNumbers_fst (d : Derivation k A k) :
    (TrivSqZeroExt.fstHom k A A).toLinearMap.comp (translateDualNumbers k A d).toLinearMap =
      (TensorProduct.rid k A).toLinearMap.comp ((Coalgebra.counit (R := k)).lTensor A) := by
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, translateDualNumbers,
    Algebra.TensorProduct.lift_tmul, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.fst_inl, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, Algebra.smul_def]
  exact mul_comm ..

private theorem translateDualNumbers_snd (d : Derivation k A k) :
    ((TrivSqZeroExt.sndHom A A).restrictScalars k).comp (translateDualNumbers k A d).toLinearMap =
      (TensorProduct.rid k A).toLinearMap.comp (d.toLinearMap.lTensor A) := by
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, translateDualNumbers,
    Algebra.TensorProduct.lift_tmul, LinearMap.restrictScalars_apply, TrivSqZeroExt.sndHom_apply,
    DualNumber.snd_mul, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, zero_mul, add_zero, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, Algebra.smul_def]
  exact mul_comm ..

private theorem translateDualNumbers_fst_comul (d : Derivation k A k) (a : A) :
    (translateDualNumbers k A d (Coalgebra.comul a)).fst = a := by
  have h := LinearMap.congr_fun (translateDualNumbers_fst k A d) (Coalgebra.comul a)
  change _ = TensorProduct.rid k A ((Coalgebra.counit (R := k)).lTensor A (Coalgebra.comul a)) at h
  rwa [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h

/-- Extension of an identity derivation by comultiplication. -/
def extendIdentityDerivation (d : Derivation k A k) : Derivation k A A :=
  Derivation.mk' (((TensorProduct.rid k A).toLinearMap.comp
    (d.toLinearMap.lTensor A)).comp Coalgebra.comul) fun a b ↦ by
      let f := (translateDualNumbers k A d).comp (Bialgebra.comulAlgHom k A)
      have h (x : A) : (f x).snd =
          TensorProduct.rid k A (d.toLinearMap.lTensor A (Coalgebra.comul x)) :=
        LinearMap.congr_fun (translateDualNumbers_snd k A d) (Coalgebra.comul x)
      have h' : (f (a * b)).snd = a * (f b).snd + b * (f a).snd := by
        rw [map_mul, DualNumber.snd_mul]
        change (translateDualNumbers k A d (Coalgebra.comul a)).fst * (f b).snd +
          (f a).snd * (translateDualNumbers k A d (Coalgebra.comul b)).fst = _
        rw [translateDualNumbers_fst_comul, translateDualNumbers_fst_comul, mul_comm (f a).snd]
      simpa only [h, LinearMap.comp_apply, LinearEquiv.coe_coe, smul_eq_mul] using h'

theorem extendIdentityDerivation_apply (d : Derivation k A k) (a : A) :
    extendIdentityDerivation k A d a =
      TensorProduct.rid k A (d.toLinearMap.lTensor A (Coalgebra.comul a)) := rfl

local notation "Δ" => (Coalgebra.comul : A →ₗ[k] A ⊗[k] A)
local notation "ε" => (Coalgebra.counit : A →ₗ[k] k)

/-- The extension commutes with left translation, expressed by the comultiplication. -/
theorem extendIdentityDerivation_invariant (d : Derivation k A k) (a : A) :
    Δ (extendIdentityDerivation k A d a) =
      (extendIdentityDerivation k A d).toLinearMap.lTensor A (Δ a) := by
  let t := (TensorProduct.rid k A).toLinearMap.comp (d.toLinearMap.lTensor A)
  have h (x : A ⊗[k] A) (b : A) :
      t.lTensor A (TensorProduct.assoc k A A A (x ⊗ₜ[k] b)) = d b • x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [t, LinearMap.lTensor_tmul, TensorProduct.tmul_smul]
    | add x y hx hy => simp [TensorProduct.add_tmul, smul_add, hx, hy]
  have h' : (Δ).comp t = ((t.lTensor A).comp (TensorProduct.assoc k A A A).toLinearMap).comp
      ((Δ).rTensor A) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, h]
    simp [t, LinearMap.lTensor_tmul]
  change Δ (t (Δ a)) = (t.comp Δ).lTensor A (Δ a)
  rw [LinearMap.lTensor_comp_apply, ← Coalgebra.coassoc_apply]
  exact LinearMap.congr_fun h' (Δ a)

/-- Applying the counit to the extended derivation recovers the derivation at the identity. -/
theorem counit_extendIdentityDerivation (d : Derivation k A k) (a : A) :
    ε (extendIdentityDerivation k A d a) = d a := by
  have h : (ε).comp ((TensorProduct.rid k A).toLinearMap.comp (d.toLinearMap.lTensor A)) =
      ((TensorProduct.lid k k).toLinearMap.comp (d.toLinearMap.lTensor k)).comp ((ε).rTensor A) := by
    apply TensorProduct.ext'
    intro x y
    simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, smul_eq_mul, mul_comm]
  have h' := LinearMap.congr_fun h (Δ a)
  simpa [extendIdentityDerivation_apply, LinearMap.lTensor_tmul] using h'

/-- Evaluation of a derivation at the identity of the group. -/
def evaluateDerivationAtIdentity : Derivation k A A →ₗ[k] Derivation k A k where
  toFun D := Derivation.mk' ((ε).comp D.toLinearMap) fun a b ↦ by
    change ε (D (a * b)) = ε a * ε (D b) + ε b * ε (D a)
    simp [D.leibniz, smul_eq_mul]
  map_add' D E := by
    ext a
    exact map_add ε (D a) (E a)
  map_smul' c D := by
    ext a
    exact map_smul ε c (D a)

theorem evaluateDerivationAtIdentity_apply (D : Derivation k A A) (a : A) :
    evaluateDerivationAtIdentity k A D a = ε (D a) := rfl

/-- A left-invariant derivation is determined by its evaluation at the identity. -/
theorem extend_evaluateDerivationAtIdentity (D : Derivation k A A)
    (hD : ∀ a, Δ (D a) = D.toLinearMap.lTensor A (Δ a)) :
    extendIdentityDerivation k A (evaluateDerivationAtIdentity k A D) = D := by
  ext a
  change TensorProduct.rid k A (((ε).comp D.toLinearMap).lTensor A (Δ a)) = D a
  rw [LinearMap.lTensor_comp_apply, ← hD, Coalgebra.lTensor_counit_comul,
    TensorProduct.rid_tmul, one_smul]

/-- The Lie subalgebra of derivations commuting with left translation. -/
def leftInvariantDerivations : LieSubalgebra k (Derivation k A A) where
  carrier := {D | ∀ a, Δ (D a) = D.toLinearMap.lTensor A (Δ a)}
  zero_mem' a := by
    change Δ 0 = (0 : A →ₗ[k] A).lTensor A (Δ a)
    simp
  add_mem' {D E} hD hE a := by
    change Δ (D a + E a) = (D.toLinearMap + E.toLinearMap).lTensor A (Δ a)
    rw [map_add, hD a, hE a, LinearMap.lTensor_add, LinearMap.add_apply]
  smul_mem' c D hD a := by
    change Δ (c • D a) = (c • D.toLinearMap).lTensor A (Δ a)
    rw [map_smul, hD a, LinearMap.lTensor_smul, LinearMap.smul_apply]
  lie_mem' {D E} hD hE a := by
    change ∀ x, Δ (D x) = D.toLinearMap.lTensor A (Δ x) at hD
    change ∀ x, Δ (E x) = E.toLinearMap.lTensor A (Δ x) at hE
    simp only [Derivation.commutator_apply, Derivation.commutator_coe_linear_map,
      Ring.lie_def, Module.End.mul_eq_comp, LinearMap.lTensor_sub, LinearMap.sub_apply,
      LinearMap.lTensor_comp_apply, map_sub, hD, hE]

/-- Left translation identifies the algebraic tangent space with the invariant derivations. -/
def identityDerivationEquivLeftInvariant : Derivation k A k ≃ₗ[k] leftInvariantDerivations k A :=
  { toFun d := ⟨extendIdentityDerivation k A d, extendIdentityDerivation_invariant k A d⟩
    invFun D := evaluateDerivationAtIdentity k A D.val
    left_inv d := by ext a; exact counit_extendIdentityDerivation k A d a
    right_inv D := Subtype.ext (extend_evaluateDerivationAtIdentity k A D.val D.property)
    map_add' d e := by
      apply Subtype.ext
      ext a
      simp [extendIdentityDerivation_apply, LinearMap.lTensor_add]
    map_smul' c d := by
      apply Subtype.ext
      ext a
      simp [extendIdentityDerivation_apply, LinearMap.lTensor_smul] }

/-- The Lie bracket on the algebraic tangent space is the commutator of the invariant extensions,
evaluated at the identity. -/
theorem identityDerivation_lie_apply (d e : Derivation k A k) (a : A) :
    letI := (identityDerivationEquivLeftInvariant k A).toAddEquiv.lieRing
    ⁅d, e⁆ a = d (extendIdentityDerivation k A e a) - e (extendIdentityDerivation k A d a) := by
  change ε (⁅extendIdentityDerivation k A d, extendIdentityDerivation k A e⁆ a) = _
  rw [Derivation.commutator_apply, map_sub, counit_extendIdentityDerivation,
    counit_extendIdentityDerivation]

end Langlands.LinearAlgebraicGroups
