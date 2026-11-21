import LanglandsLean.AlgebraicGroups.Forms.GaloisDescentStatements
import LanglandsLean.AlgebraicGroups.Tori.CharLattice
import Mathlib.RingTheory.Flat.Basic

/-!
# Galois descent for Hopf algebras

The fixed elements of a scalar extension belong to the image of the original
algebra. Restriction to those images descends equivariant morphisms. The
compatibility with comultiplication is checked after scalar extension of the
tensor square.

For a compatible action on a Hopf algebra over the extension field, the
structure maps preserve fixed elements. The tensor square and tensor
cube comparisons transfer the Hopf identities to the fixed algebra.

## Knowledge base

`forms.hopf_descent`.
-/

open scoped TensorProduct
open Bialgebra Coalgebra Langlands.Tori

namespace Langlands.Forms

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section FixedAlgebra

variable {D : Type u} [CommRing D] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
variable (ρ : (E ≃ₐ[k] E) →* (D ≃ₐ[k] D))

/-- The fixed algebra of an action by algebra automorphisms. -/
def fixedSubalgebra : Subalgebra k D where
  carrier := {x | ∀ γ, ρ γ x = x}
  add_mem' hx hy γ := by rw [map_add, hx γ, hy γ]
  mul_mem' hx hy γ := by rw [map_mul, hx γ, hy γ]
  algebraMap_mem' x γ := AlgEquiv.commutes (ρ γ) x

/-- Extension of scalars from the fixed algebra along its inclusion. -/
noncomputable def fixedSubalgebraBaseChange :
    E ⊗[k] fixedSubalgebra ρ →ₐ[E] D :=
  AlgHom.liftEquiv k E (fixedSubalgebra ρ) D (fixedSubalgebra ρ).val

/-- The canonical scalar extension of the fixed algebra is isomorphic to
the original algebra when the action is semilinear. -/
theorem fixedSubalgebraBaseChange_bijective [FiniteDimensional k E] [IsGalois k E]
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x) :
    Function.Bijective (fixedSubalgebraBaseChange ρ) := by
  let σ := fun γ : E ≃ₐ[k] E ↦ (ρ γ).toAddEquiv
  have hone (x : D) : σ 1 x = x := DFunLike.congr_fun (map_one ρ) x
  have hmul (γ δ : E ≃ₐ[k] E) (x : D) : σ (γ * δ) x = σ γ (σ δ x) :=
    DFunLike.congr_fun (map_mul ρ γ δ) x
  exact descentMap_bijective σ hone hmul hsemi

/-- Extension of scalars commutes with the tensor square of the fixed space. -/
noncomputable def fixedTensorSquareEquiv [FiniteDimensional k E] [IsGalois k E]
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x) :
    E ⊗[k] (fixedSubalgebra ρ ⊗[k] fixedSubalgebra ρ) ≃ₗ[E] D ⊗[E] D := by
  let A := fixedSubalgebra ρ
  let e := (AlgEquiv.ofBijective (fixedSubalgebraBaseChange ρ)
    (fixedSubalgebraBaseChange_bijective ρ hsemi)).toLinearEquiv
  exact (TensorProduct.AlgebraTensorModule.congr (TensorProduct.lid E E).symm
      (LinearEquiv.refl k (A ⊗[k] A))).trans
    ((TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k E k E E E A A).trans
      (TensorProduct.congr e e))

@[simp]
theorem fixedTensorSquareEquiv_tmul [FiniteDimensional k E] [IsGalois k E]
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (c : E) (x y : fixedSubalgebra ρ) :
    fixedTensorSquareEquiv ρ hsemi (c ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      (c • (x : D)) ⊗ₜ[E] (y : D) := by
  simp [fixedTensorSquareEquiv, TensorProduct.lid_symm_apply, fixedSubalgebraBaseChange,
    TensorProduct.smul_tmul']

/-- The action on a tensor square is induced by the semilinear action on
both factors. -/
def semilinearTensorSquare
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x) (γ : E ≃ₐ[k] E) :
    D ⊗[E] D →ₛₗ[γ.toRingHom] D ⊗[E] D :=
  let f : D →ₛₗ[γ.toRingHom] D :=
    { toAddHom := (ρ γ).toAddEquiv.toAddMonoidHom
      map_smul' := hsemi γ }
  TensorProduct.map f f

omit [IsScalarTower k E D] in
@[simp]
theorem semilinearTensorSquare_tmul
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (γ : E ≃ₐ[k] E) (x y : D) :
    semilinearTensorSquare ρ hsemi γ (x ⊗ₜ[E] y) = ρ γ x ⊗ₜ[E] ρ γ y := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A tensor fixed under the diagonal action is the image of a tensor
over the fixed field. -/
theorem exists_fixedTensorSquare [FiniteDimensional k E] [IsGalois k E]
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (z : D ⊗[E] D) (hz : ∀ γ, semilinearTensorSquare ρ hsemi γ z = z) :
    ∃ w : fixedSubalgebra ρ ⊗[k] fixedSubalgebra ρ,
      fixedTensorSquareEquiv ρ hsemi ((1 : E) ⊗ₜ[k] w) = z := by
  let A := fixedSubalgebra ρ
  let e := fixedTensorSquareEquiv ρ hsemi
  have h (γ : E ≃ₐ[k] E) (x : E ⊗[k] (A ⊗[k] A)) :
      e (TensorProduct.map γ.toLinearMap (LinearMap.id : A ⊗[k] A →ₗ[k] A ⊗[k] A) x) =
        semilinearTensorSquare ρ hsemi γ (e x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c w =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul x y =>
        change e (γ c ⊗ₜ[k] (x ⊗ₜ[k] y)) =
          semilinearTensorSquare ρ hsemi γ (e (c ⊗ₜ[k] (x ⊗ₜ[k] y)))
        have hx : ρ γ (x : D) = x := x.property γ
        have hy : ρ γ (y : D) = y := y.property γ
        simp only [e, fixedTensorSquareEquiv_tmul, semilinearTensorSquare_tmul, hsemi, hx, hy]
  obtain ⟨w, hw⟩ := exists_one_tmul_eq_of_fixed (e.symm z) fun γ ↦
    e.injective (by rw [h, e.apply_symm_apply, hz])
  exact ⟨w, by rw [hw, e.apply_symm_apply]⟩

variable [FiniteDimensional k E] [IsGalois k E]

/-- The inclusion of the tensor square of the fixed algebra into the
tensor square over the extension field. -/
noncomputable def fixedTensorSquareInclusion
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x) :
    fixedSubalgebra ρ ⊗[k] fixedSubalgebra ρ →ₗ[k] D ⊗[E] D :=
  ((fixedTensorSquareEquiv ρ hsemi).toLinearMap.restrictScalars k).comp
    (TensorProduct.mk k E _ 1)

theorem fixedTensorSquareInclusion_injective
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x) :
    Function.Injective (fixedTensorSquareInclusion ρ hsemi) := by
  have h : Function.Injective
      (Algebra.TensorProduct.includeRight :
        (fixedSubalgebra ρ ⊗[k] fixedSubalgebra ρ) →ₐ[k]
          E ⊗[k] (fixedSubalgebra ρ ⊗[k] fixedSubalgebra ρ)) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective
  intro x y hxy
  exact h ((fixedTensorSquareEquiv ρ hsemi).injective hxy)

@[simp]
theorem fixedTensorSquareInclusion_tmul
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x) (x y : fixedSubalgebra ρ) :
    fixedTensorSquareInclusion ρ hsemi (x ⊗ₜ[k] y) = (x : D) ⊗ₜ[E] (y : D) := by
  change fixedTensorSquareEquiv ρ hsemi ((1 : E) ⊗ₜ[k] (x ⊗ₜ[k] y)) = _
  rw [fixedTensorSquareEquiv_tmul, one_smul]

theorem fixedTensorSquareInclusion_mul
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (x y : fixedSubalgebra ρ ⊗[k] fixedSubalgebra ρ) :
    fixedTensorSquareInclusion ρ hsemi (x * y) =
      fixedTensorSquareInclusion ρ hsemi x * fixedTensorSquareInclusion ρ hsemi y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [mul_add, map_add, hc, hd]
    | tmul c d => simp only [Algebra.TensorProduct.tmul_mul_tmul,
        fixedTensorSquareInclusion_tmul, Subalgebra.coe_mul]

end FixedAlgebra

section HopfOperations

variable {D : Type u} [CommRing D] [HopfAlgebra E D] [Algebra k D] [IsScalarTower k E D]
variable [FiniteDimensional k E] [IsGalois k E]
variable (ρ : (E ≃ₐ[k] E) →* (D ≃ₐ[k] D))

/-- The comultiplication restricted to the fixed algebra, taking values
in its tensor square over the fixed field. -/
noncomputable def fixedComul
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x)) :
    fixedSubalgebra ρ →ₗ[k] fixedSubalgebra ρ ⊗[k] fixedSubalgebra ρ :=
  LinearMap.codRestrictOfInjective
    ((comul (R := E) (A := D)).restrictScalars k ∘ₗ (fixedSubalgebra ρ).val.toLinearMap)
    (fixedTensorSquareInclusion ρ hsemi) (fixedTensorSquareInclusion_injective ρ hsemi)
    (fun x ↦ exists_fixedTensorSquare ρ hsemi (comul (x : D))
      (fun γ ↦ (hΔ γ x).trans (congrArg comul (x.property γ))))

@[simp]
theorem fixedTensorSquareInclusion_comul
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (x : fixedSubalgebra ρ) :
    fixedTensorSquareInclusion ρ hsemi (fixedComul ρ hsemi hΔ x) = comul (x : D) := by
  exact LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

/-- The counit restricted to the fixed algebra takes values in the fixed field. -/
noncomputable def fixedCounit
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x)) :
    fixedSubalgebra ρ →ₗ[k] k :=
  LinearMap.codRestrictOfInjective
    ((counit (R := E) (A := D)).restrictScalars k ∘ₗ (fixedSubalgebra ρ).val.toLinearMap)
    (Algebra.linearMap k E) (algebraMap k E).injective
    (fun x ↦ (IsGalois.mem_range_algebraMap_iff_fixed (counit (R := E) (x : D))).mpr
      (fun γ ↦ (hε γ x).symm.trans (congrArg (counit (R := E)) (x.property γ))))

@[simp]
theorem algebraMap_fixedCounit
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (x : fixedSubalgebra ρ) :
    algebraMap k E (fixedCounit ρ hε x) = counit (R := E) (x : D) := by
  change (Algebra.linearMap k E) (fixedCounit ρ hε x) = _
  exact LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

/-- The antipode restricts to the fixed algebra when it commutes with
the Galois action. -/
noncomputable def fixedAntipode
    (hS : ∀ γ x, ρ γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ γ x)) :
    fixedSubalgebra ρ →ₗ[k] fixedSubalgebra ρ :=
  ((HopfAlgebra.antipode E).restrictScalars k ∘ₗ (fixedSubalgebra ρ).val.toLinearMap)
    |>.codRestrict (fixedSubalgebra ρ).toSubmodule
      (fun x γ ↦ (hS γ x).trans (congrArg (HopfAlgebra.antipode E) (x.property γ)))

omit [FiniteDimensional k E] [IsGalois k E] in
@[simp]
theorem coe_fixedAntipode
    (hS : ∀ γ x, ρ γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ γ x))
    (x : fixedSubalgebra ρ) :
    (fixedAntipode ρ hS x : D) = HopfAlgebra.antipode E (x : D) := rfl

/-- The descended comultiplication preserves multiplication. -/
theorem fixedComul_mul
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (x y : fixedSubalgebra ρ) :
    fixedComul ρ hsemi hΔ (x * y) = fixedComul ρ hsemi hΔ x * fixedComul ρ hsemi hΔ y := by
  apply fixedTensorSquareInclusion_injective ρ hsemi
  simp only [fixedTensorSquareInclusion_mul, fixedTensorSquareInclusion_comul,
    Subalgebra.coe_mul, comul_mul]

/-- The descended counit preserves multiplication. -/
theorem fixedCounit_mul
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (x y : fixedSubalgebra ρ) :
    fixedCounit ρ hε (x * y) = fixedCounit ρ hε x * fixedCounit ρ hε y := by
  apply (algebraMap k E).injective
  simp only [map_mul, algebraMap_fixedCounit, Subalgebra.coe_mul, counit_mul]

/-- The left counit identity for the descended comultiplication, expressed
using multiplication by a scalar. -/
theorem fixedCounit_left
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (x : fixedSubalgebra ρ) :
    TensorProduct.lid k (fixedSubalgebra ρ)
      ((fixedCounit ρ hε).rTensor (fixedSubalgebra ρ) (fixedComul ρ hsemi hΔ x)) = x := by
  let A := fixedSubalgebra ρ
  let lₖ := (TensorProduct.lid k A).toLinearMap.comp ((fixedCounit ρ hε).rTensor A)
  let lₑ := (TensorProduct.lid E D).toLinearMap.comp ((counit (R := E) (A := D)).rTensor D)
  have h (w : A ⊗[k] A) :
      (lₖ w : D) = lₑ (fixedTensorSquareInclusion ρ hsemi w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Subalgebra.coe_add, hu, hv]
    | tmul a b =>
      rw [fixedTensorSquareInclusion_tmul]
      change fixedCounit ρ hε a • (b : D) = counit (R := E) (a : D) • (b : D)
      rw [← algebraMap_smul E, algebraMap_fixedCounit]
  apply Subtype.val_injective
  exact (h (fixedComul ρ hsemi hΔ x)).trans (by
    rw [fixedTensorSquareInclusion_comul]
    change TensorProduct.lid E D ((counit (R := E)).rTensor D (comul (x : D))) = _
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul])

/-- The right counit identity for the descended comultiplication, expressed
using multiplication by a scalar. -/
theorem fixedCounit_right
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (x : fixedSubalgebra ρ) :
    TensorProduct.rid k (fixedSubalgebra ρ)
      ((fixedCounit ρ hε).lTensor (fixedSubalgebra ρ) (fixedComul ρ hsemi hΔ x)) = x := by
  let A := fixedSubalgebra ρ
  let lₖ := (TensorProduct.rid k A).toLinearMap.comp ((fixedCounit ρ hε).lTensor A)
  let lₑ := (TensorProduct.rid E D).toLinearMap.comp ((counit (R := E) (A := D)).lTensor D)
  have h (w : A ⊗[k] A) :
      (lₖ w : D) = lₑ (fixedTensorSquareInclusion ρ hsemi w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Subalgebra.coe_add, hu, hv]
    | tmul a b =>
      rw [fixedTensorSquareInclusion_tmul]
      change fixedCounit ρ hε b • (a : D) = counit (R := E) (b : D) • (a : D)
      rw [← algebraMap_smul E, algebraMap_fixedCounit]
  apply Subtype.val_injective
  exact (h (fixedComul ρ hsemi hΔ x)).trans (by
    rw [fixedTensorSquareInclusion_comul]
    change TensorProduct.rid E D ((counit (R := E)).lTensor D (comul (x : D))) = _
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul])

/-- The left antipode identity on the fixed algebra. -/
theorem fixedAntipode_left
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (hS : ∀ γ x, ρ γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ γ x))
    (x : fixedSubalgebra ρ) :
    LinearMap.mul' k (fixedSubalgebra ρ)
      ((fixedAntipode ρ hS).rTensor (fixedSubalgebra ρ) (fixedComul ρ hsemi hΔ x)) =
      algebraMap k (fixedSubalgebra ρ) (fixedCounit ρ hε x) := by
  let A := fixedSubalgebra ρ
  let lₖ := (LinearMap.mul' k A).comp ((fixedAntipode ρ hS).rTensor A)
  let lₑ := (LinearMap.mul' E D).comp ((HopfAlgebra.antipode E (A := D)).rTensor D)
  have h (w : A ⊗[k] A) :
      (lₖ w : D) = lₑ (fixedTensorSquareInclusion ρ hsemi w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Subalgebra.coe_add, hu, hv]
    | tmul a b =>
      rw [fixedTensorSquareInclusion_tmul]
      rfl
  apply Subtype.val_injective
  exact (h (fixedComul ρ hsemi hΔ x)).trans (by
    rw [fixedTensorSquareInclusion_comul]
    change LinearMap.mul' E D ((HopfAlgebra.antipode E).rTensor D (comul (x : D))) =
      algebraMap k D (fixedCounit ρ hε x)
    rw [HopfAlgebra.mul_antipode_rTensor_comul_apply]
    rw [IsScalarTower.algebraMap_apply k E D, algebraMap_fixedCounit])

/-- The right antipode identity on the fixed algebra. -/
theorem fixedAntipode_right
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (hS : ∀ γ x, ρ γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ γ x))
    (x : fixedSubalgebra ρ) :
    LinearMap.mul' k (fixedSubalgebra ρ)
      ((fixedAntipode ρ hS).lTensor (fixedSubalgebra ρ) (fixedComul ρ hsemi hΔ x)) =
      algebraMap k (fixedSubalgebra ρ) (fixedCounit ρ hε x) := by
  let A := fixedSubalgebra ρ
  let lₖ := (LinearMap.mul' k A).comp ((fixedAntipode ρ hS).lTensor A)
  let lₑ := (LinearMap.mul' E D).comp ((HopfAlgebra.antipode E (A := D)).lTensor D)
  have h (w : A ⊗[k] A) :
      (lₖ w : D) = lₑ (fixedTensorSquareInclusion ρ hsemi w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Subalgebra.coe_add, hu, hv]
    | tmul a b =>
      rw [fixedTensorSquareInclusion_tmul]
      rfl
  apply Subtype.val_injective
  exact (h (fixedComul ρ hsemi hΔ x)).trans (by
    rw [fixedTensorSquareInclusion_comul]
    change LinearMap.mul' E D ((HopfAlgebra.antipode E).lTensor D (comul (x : D))) =
      algebraMap k D (fixedCounit ρ hε x)
    rw [HopfAlgebra.mul_antipode_lTensor_comul_apply]
    rw [IsScalarTower.algebraMap_apply k E D, algebraMap_fixedCounit])

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The descended comultiplication is coassociative. -/
theorem fixedComul_coassoc
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (x : fixedSubalgebra ρ) :
    TensorProduct.assoc k (fixedSubalgebra ρ) (fixedSubalgebra ρ) (fixedSubalgebra ρ)
      ((fixedComul ρ hsemi hΔ).rTensor (fixedSubalgebra ρ) (fixedComul ρ hsemi hΔ x)) =
      (fixedComul ρ hsemi hΔ).lTensor (fixedSubalgebra ρ) (fixedComul ρ hsemi hΔ x) := by
  let A := fixedSubalgebra ρ
  let e := (AlgEquiv.ofBijective (fixedSubalgebraBaseChange ρ)
    (fixedSubalgebraBaseChange_bijective ρ hsemi)).toLinearEquiv
  let e₂ := fixedTensorSquareEquiv ρ hsemi
  let e₃ : E ⊗[k] (A ⊗[k] (A ⊗[k] A)) ≃ₗ[E] D ⊗[E] (D ⊗[E] D) :=
    (TensorProduct.AlgebraTensorModule.congr (TensorProduct.lid E E).symm
        (LinearEquiv.refl k (A ⊗[k] (A ⊗[k] A)))).trans
      ((TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k E k E E E A (A ⊗[k] A)).trans
        (TensorProduct.congr e e₂))
  let j : A ⊗[k] (A ⊗[k] A) →ₗ[k] D ⊗[E] (D ⊗[E] D) :=
    (e₃.toLinearMap.restrictScalars k).comp (TensorProduct.mk k E _ 1)
  have hj : Function.Injective j := by
    let W := A ⊗[k] (A ⊗[k] A)
    obtain ⟨t, ht⟩ := Algebra.trace_surjective k E 1
    let f : E →ₗ[k] k := (Algebra.trace k E).comp (LinearMap.mulLeft k t)
    let p : E ⊗[k] W →ₗ[k] W :=
      (TensorProduct.lid k W).toLinearMap.comp (f.rTensor W)
    have hi (w : W) : p ((1 : E) ⊗ₜ[k] w) = w := by
      change Algebra.trace k E (t * 1) • w = w
      rw [mul_one, ht, one_smul]
    intro v w h
    exact (hi v).symm.trans ((congrArg p (e₃.injective h)).trans (hi w))
  have hj₁ (a : A) (w : A ⊗[k] A) :
      j (a ⊗ₜ[k] w) = (a : D) ⊗ₜ[E] fixedTensorSquareInclusion ρ hsemi w := by
    change e₃ ((1 : E) ⊗ₜ[k] (a ⊗ₜ[k] w)) = (a : D) ⊗ₜ[E] e₂ ((1 : E) ⊗ₜ[k] w)
    simp [e₃, e, TensorProduct.lid_symm_apply, fixedSubalgebraBaseChange]
    congr 1
    change (1 : E) • (a : D) = a
    exact one_smul E (a : D)
  have hj₂ (w : A ⊗[k] A) (a : A) :
      j (TensorProduct.assoc k A A A (w ⊗ₜ[k] a)) =
        TensorProduct.assoc E D D D (fixedTensorSquareInclusion ρ hsemi w ⊗ₜ[E] (a : D)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
    | tmul b c =>
      rw [TensorProduct.assoc_tmul, hj₁]
      simp only [show A = fixedSubalgebra ρ from rfl] at a b c
      rw [fixedTensorSquareInclusion_tmul, fixedTensorSquareInclusion_tmul,
        TensorProduct.assoc_tmul]
  let Δ := fixedComul ρ hsemi hΔ
  have hright (w : A ⊗[k] A) :
      j (Δ.lTensor A w) = (comul (R := E) (A := D)).lTensor D
        (fixedTensorSquareInclusion ρ hsemi w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, hj₁]
      change (a : D) ⊗ₜ[E] fixedTensorSquareInclusion ρ hsemi (Δ b) =
        (comul (R := E) (A := D)).lTensor D (fixedTensorSquareInclusion ρ hsemi (a ⊗ₜ[k] b))
      rw [fixedTensorSquareInclusion_tmul, LinearMap.lTensor_tmul,
        show fixedTensorSquareInclusion ρ hsemi (Δ b) = comul (R := E) (b : D)
          from fixedTensorSquareInclusion_comul ρ hsemi hΔ b]
  have hleft (w : A ⊗[k] A) :
      j (TensorProduct.assoc k A A A (Δ.rTensor A w)) = TensorProduct.assoc E D D D
        ((comul (R := E) (A := D)).rTensor D (fixedTensorSquareInclusion ρ hsemi w)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, hj₂]
      change TensorProduct.assoc E D D D
          (fixedTensorSquareInclusion ρ hsemi (Δ a) ⊗ₜ[E] (b : D)) = _
      rw [show fixedTensorSquareInclusion ρ hsemi (Δ a) = comul (R := E) (a : D)
          from fixedTensorSquareInclusion_comul ρ hsemi hΔ a]
      congr 1
      rw [fixedTensorSquareInclusion_tmul, LinearMap.rTensor_tmul]
  apply hj
  change j (TensorProduct.assoc k A A A (Δ.rTensor A (Δ x))) = j (Δ.lTensor A (Δ x))
  rw [hleft, hright, show fixedTensorSquareInclusion ρ hsemi (Δ x) = comul (x : D)
    from fixedTensorSquareInclusion_comul ρ hsemi hΔ x, Coalgebra.coassoc_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A compatible semilinear action on a commutative Hopf algebra gives
a Hopf algebra on its fixed subalgebra. -/
@[instance_reducible]
noncomputable def fixedHopfAlgebra
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (hS : ∀ γ x, ρ γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ γ x)) :
    HopfAlgebra k (fixedSubalgebra ρ) := by
  let A := fixedSubalgebra ρ
  let Δ := fixedComul ρ hsemi hΔ
  let ε := fixedCounit ρ hε
  letI : Coalgebra k A :=
    { comul := Δ
      counit := ε
      coassoc := LinearMap.ext (fixedComul_coassoc ρ hsemi hΔ)
      rTensor_counit_comp_comul := by
        apply LinearMap.ext
        intro x
        apply (TensorProduct.lid k A).injective
        change TensorProduct.lid k A (ε.rTensor A (Δ x)) = _
        simpa only [TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul] using
          fixedCounit_left ρ hsemi hΔ hε x
      lTensor_counit_comp_comul := by
        apply LinearMap.ext
        intro x
        apply (TensorProduct.rid k A).injective
        change TensorProduct.rid k A (ε.lTensor A (Δ x)) = _
        simpa only [LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.rid_tmul,
          one_smul] using fixedCounit_right ρ hsemi hΔ hε x }
  letI : Bialgebra k A := Bialgebra.mk' k A
    (by
      change ε 1 = 1
      apply (algebraMap k E).injective
      simp [ε])
    (fun {x y} ↦ fixedCounit_mul ρ hε x y)
    (by
      change Δ 1 = 1
      apply fixedTensorSquareInclusion_injective ρ hsemi
      simp [Δ, Algebra.TensorProduct.one_def])
    (fun {x y} ↦ fixedComul_mul ρ hsemi hΔ x y)
  exact
    { __ := (inferInstance : Bialgebra k A)
      antipode := fixedAntipode ρ hS
      mul_antipode_rTensor_comul := LinearMap.ext (fixedAntipode_left ρ hsemi hΔ hε hS)
      mul_antipode_lTensor_comul := LinearMap.ext (fixedAntipode_right ρ hsemi hΔ hε hS) }

set_option backward.isDefEq.respectTransparency false in
/-- The canonical extension of scalars identifies the descended Hopf algebra
with the original Hopf algebra. -/
noncomputable def fixedHopfAlgebraBaseChange
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (hS : ∀ γ x, ρ γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ γ x)) :
    letI := fixedHopfAlgebra ρ hsemi hΔ hε hS
    (E ⊗[k] fixedSubalgebra ρ) ≃ₐc[E] D := by
  letI := fixedHopfAlgebra ρ hsemi hΔ hε hS
  let A := fixedSubalgebra ρ
  let f := fixedSubalgebraBaseChange ρ
  have hf (c : E) (a : A) : f (c ⊗ₜ[k] a) = c • (a : D) := rfl
  have h₁ : (counitAlgHom E D).comp f = counitAlgHom E (E ⊗[k] A) := by
    apply Algebra.TensorProduct.ext'
    intro c a
    change counit (R := E) (f (c ⊗ₜ[k] a)) = counit (R := E) (c ⊗ₜ[k] a)
    rw [hf, map_smul, TensorProduct.counit_tmul]
    change c • counit (R := E) (a : D) = fixedCounit ρ hε a • c
    rw [smul_eq_mul, Algebra.smul_def, algebraMap_fixedCounit, mul_comm]
  have h₂ : (Algebra.TensorProduct.map f f).comp (comulAlgHom E (E ⊗[k] A)) =
      (comulAlgHom E D).comp f := by
    apply Algebra.TensorProduct.ext'
    intro c a
    let q := Algebra.TensorProduct.map f f
    have ht (z : E ⊗[k] (A ⊗[k] A)) :
        q ((sqBaseChange k E A).symm z) = fixedTensorSquareEquiv ρ hsemi z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul d w =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul x y =>
          simp [q, sqBaseChange, hf, TensorProduct.lid_symm_apply]
          rw [fixedTensorSquareEquiv_tmul, TensorProduct.smul_tmul']
    change q (comul (R := E) (c ⊗ₜ[k] a)) = comul (R := E) (f (c ⊗ₜ[k] a))
    rw [← (sqBaseChange k E A).symm_apply_apply (comul (R := E) (c ⊗ₜ[k] a)),
      ht, sqBaseChange_comul, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, hf]
    change fixedTensorSquareEquiv ρ hsemi (c ⊗ₜ[k] fixedComul ρ hsemi hΔ a) =
      comul (R := E) (c • (a : D))
    conv_lhs =>
      rw [show c = c • (1 : E) from (mul_one c).symm, ← TensorProduct.smul_tmul', map_smul]
    rw [map_smul]
    exact congrArg (fun z : D ⊗[E] D ↦ c • z)
      (fixedTensorSquareInclusion_comul ρ hsemi hΔ a)
  exact BialgEquiv.ofBijective (BialgHom.ofAlgHom f h₁ h₂)
    (fixedSubalgebraBaseChange_bijective ρ hsemi)

set_option backward.isDefEq.respectTransparency false in
/-- The descent isomorphism identifies the coefficient action on the scalar
extension with the given semilinear action on the Hopf algebra. -/
theorem fixedHopfAlgebraBaseChange_equivariant
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (hS : ∀ γ x, ρ γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ γ x))
    (γ : E ≃ₐ[k] E) (x : E ⊗[k] fixedSubalgebra ρ) :
    letI := fixedHopfAlgebra ρ hsemi hΔ hε hS
    fixedHopfAlgebraBaseChange ρ hsemi hΔ hε hS
      (galAlgAut k E (fixedSubalgebra ρ) γ x) =
      ρ γ (fixedHopfAlgebraBaseChange ρ hsemi hΔ hε hS x) := by
  letI := fixedHopfAlgebra ρ hsemi hΔ hε hS
  change fixedSubalgebraBaseChange ρ (galAlgAut k E (fixedSubalgebra ρ) γ x) =
    ρ γ (fixedSubalgebraBaseChange ρ x)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c a =>
    change γ c • (a : D) = ρ γ (c • (a : D))
    rw [hsemi, a.property γ]

end HopfOperations

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

private theorem includeRight_inj (V : Type u) [Ring V] [Algebra k V] :
    Function.Injective (Algebra.TensorProduct.includeRight : V →ₐ[k] E ⊗[k] V) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective

private theorem galAlgAut_eq_map (γ : E ≃ₐ[k] E) (x : E ⊗[k] B) :
    galAlgAut k E B γ x = TensorProduct.map γ.toLinearMap (LinearMap.id : B →ₗ[k] B) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
/-- An equivariant bialgebra homomorphism between scalar extensions descends
uniquely to a bialgebra homomorphism over the fixed field. -/
theorem existsUnique_bialgHom_baseChange [FiniteDimensional k E] [IsGalois k E]
    (F : E ⊗[k] A →ₐc[E] E ⊗[k] B)
    (hF : ∀ (γ : E ≃ₐ[k] E) x, F (galAlgAut k E A γ x) = galAlgAut k E B γ (F x)) :
    ∃! f : A →ₐc[k] B, Bialgebra.TensorProduct.map (BialgHom.id E E) f = F := by
  classical
  let j : B →ₐ[k] E ⊗[k] B := Algebra.TensorProduct.includeRight
  let i : A →ₐ[k] E ⊗[k] A := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := includeRight_inj B
  let e := AlgEquiv.ofInjective j hj
  have hmem (x : A) : F (i x) ∈ j.range := by
    change ∃ b : B, (1 : E) ⊗ₜ[k] b = F (i x)
    apply exists_one_tmul_eq_of_fixed
    intro γ
    rw [← galAlgAut_eq_map, ← hF]
    change F (galAlgAut k E A γ (1 ⊗ₜ[k] x)) = _
    rw [galAlgAut_tmul, map_one]
    rfl
  let f : A →ₐ[k] B :=
    e.symm.toAlgHom.comp (((F.toAlgHom.restrictScalars k).comp i).codRestrict j.range hmem)
  have hf (a : A) : (1 : E) ⊗ₜ[k] f a = F (1 ⊗ₜ[k] a) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨F (i a), hmem a⟩)
  have hscalar (x : E) (a : A) : x ⊗ₜ[k] f a = F (x ⊗ₜ[k] a) := by
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← map_smul] using
      congrArg (fun z : E ⊗[k] B ↦ x • z) (hf a)
  have hcounit : (counitAlgHom k B).comp f = counitAlgHom k A := by
    apply AlgHom.ext
    intro a
    apply (algebraMap k E).injective
    have h := CoalgHomClass.counit_comp_apply F ((1 : E) ⊗ₜ[k] a)
    rw [← hf] at h
    change algebraMap k E (counit (f a)) = algebraMap k E (counit a)
    simpa only [TensorProduct.counit_tmul, counit_one, Algebra.smul_def, mul_one] using h
  have hcomul : (Algebra.TensorProduct.map f f).comp (comulAlgHom k A) =
      (comulAlgHom k B).comp f := by
    apply AlgHom.ext
    intro a
    apply (includeRight_inj (k := k) (E := E) (B ⊗[k] B))
    have h := congrArg (sqBaseChange k E B)
      (CoalgHomClass.map_comp_comul_apply F ((1 : E) ⊗ₜ[k] a))
    rw [← hf, sqBaseChange_comul] at h
    have hmap (z : (E ⊗[k] A) ⊗[E] (E ⊗[k] A)) :
        sqBaseChange k E B
          (TensorProduct.map (F : E ⊗[k] A →ₗ[E] E ⊗[k] B) (F : E ⊗[k] A →ₗ[E] E ⊗[k] B) z) =
        TensorProduct.AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E)
          (TensorProduct.map f.toLinearMap f.toLinearMap) (sqBaseChange k E A z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul c a =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul d b =>
            simp only [TensorProduct.map_tmul, BialgHom.coe_toLinearMap, ← hscalar,
              sqBaseChange, LinearEquiv.trans_apply,
              TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_symm_tmul,
              TensorProduct.AlgebraTensorModule.congr_tmul, TensorProduct.lid_tmul,
              LinearEquiv.refl_apply, TensorProduct.AlgebraTensorModule.map_tmul,
              LinearMap.id_apply, AlgHom.toLinearMap_apply]
    rw [hmap, sqBaseChange_comul] at h
    change (1 : E) ⊗ₜ[k]
      TensorProduct.map f.toLinearMap f.toLinearMap (comul a) =
        (1 : E) ⊗ₜ[k] comul (f a)
    simpa only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply] using h
  let g := BialgHom.ofAlgHom f hcounit hcomul
  refine ⟨g, ?_, ?_⟩
  · apply BialgHom.coe_toAlgHom_injective
    apply Algebra.TensorProduct.ext'
    intro x a
    exact hscalar x a
  · intro g' hg'
    apply BialgHom.ext
    intro a
    apply hj
    exact (DFunLike.congr_fun hg' ((1 : E) ⊗ₜ[k] a)).trans (hf a).symm

section EquivariantMorphisms

variable [FiniteDimensional k E] [IsGalois k E]
variable {D D' : Type u} [CommRing D] [CommRing D']
  [HopfAlgebra E D] [HopfAlgebra E D'] [Algebra k D] [Algebra k D']
  [IsScalarTower k E D] [IsScalarTower k E D']
variable (ρ : (E ≃ₐ[k] E) →* (D ≃ₐ[k] D))
  (ρ' : (E ≃ₐ[k] E) →* (D' ≃ₐ[k] D'))

set_option backward.isDefEq.respectTransparency false in
/-- An equivariant morphism between two Hopf algebras with compatible
semilinear actions descends uniquely between their fixed Hopf algebras. -/
theorem existsUnique_fixedHopfAlgebraHom
    (hsemi : ∀ γ (c : E) x, ρ γ (c • x) = γ c • ρ γ x)
    (hΔ : ∀ γ x, semilinearTensorSquare ρ hsemi γ (comul x) = comul (ρ γ x))
    (hε : ∀ γ x, counit (R := E) (ρ γ x) = γ (counit (R := E) x))
    (hS : ∀ γ x, ρ γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ γ x))
    (hsemi' : ∀ γ (c : E) x, ρ' γ (c • x) = γ c • ρ' γ x)
    (hΔ' : ∀ γ x, semilinearTensorSquare ρ' hsemi' γ (comul x) = comul (ρ' γ x))
    (hε' : ∀ γ x, counit (R := E) (ρ' γ x) = γ (counit (R := E) x))
    (hS' : ∀ γ x, ρ' γ (HopfAlgebra.antipode E x) = HopfAlgebra.antipode E (ρ' γ x))
    (f : D →ₐc[E] D') (hf : ∀ γ x, f (ρ γ x) = ρ' γ (f x)) :
    letI := fixedHopfAlgebra ρ hsemi hΔ hε hS
    letI := fixedHopfAlgebra ρ' hsemi' hΔ' hε' hS'
    ∃! g : fixedSubalgebra ρ →ₐc[k] fixedSubalgebra ρ',
      ∀ x, (g x : D') = f (x : D) := by
  let C := fixedSubalgebra ρ
  let C' := fixedSubalgebra ρ'
  letI := fixedHopfAlgebra ρ hsemi hΔ hε hS
  letI := fixedHopfAlgebra ρ' hsemi' hΔ' hε' hS'
  let e := fixedHopfAlgebraBaseChange ρ hsemi hΔ hε hS
  let e' := fixedHopfAlgebraBaseChange ρ' hsemi' hΔ' hε' hS'
  let F : E ⊗[k] C →ₐc[E] E ⊗[k] C' :=
    (e'.symm : D' →ₐc[E] E ⊗[k] C').comp (f.comp (e : E ⊗[k] C →ₐc[E] D))
  have hF (γ : E ≃ₐ[k] E) (x : E ⊗[k] C) :
      F (galAlgAut k E C γ x) = galAlgAut k E C' γ (F x) := by
    apply e'.injective
    change e' (F (galAlgAut k E C γ x)) = e' (galAlgAut k E C' γ (F x))
    have he (y : E ⊗[k] C) : e' (F y) = f (e y) := e'.apply_symm_apply _
    have h₁ : e (galAlgAut k E C γ x) = ρ γ (e x) :=
      fixedHopfAlgebraBaseChange_equivariant ρ hsemi hΔ hε hS γ x
    have h₂ : e' (galAlgAut k E C' γ (F x)) = ρ' γ (e' (F x)) :=
      fixedHopfAlgebraBaseChange_equivariant ρ' hsemi' hΔ' hε' hS' γ (F x)
    rw [he, h₁, hf, h₂, he]
  obtain ⟨g, hg, _⟩ := existsUnique_bialgHom_baseChange F hF
  have hge (x : C) : (g x : D') = f (x : D) := by
    have h := congrArg e' (DFunLike.congr_fun hg ((1 : E) ⊗ₜ[k] x))
    change e' ((1 : E) ⊗ₜ[k] g x) = e' (F ((1 : E) ⊗ₜ[k] x)) at h
    rw [show e' (F ((1 : E) ⊗ₜ[k] x)) = f (e ((1 : E) ⊗ₜ[k] x)) from
      e'.apply_symm_apply _] at h
    change (1 : E) • (g x : D') = f ((1 : E) • (x : D)) at h
    simpa only [one_smul] using h
  refine ⟨g, hge, ?_⟩
  intro g' hg'
  exact BialgHom.ext fun x ↦ Subtype.ext ((hg' x).trans (hge x).symm)

end EquivariantMorphisms

end Langlands.Forms
