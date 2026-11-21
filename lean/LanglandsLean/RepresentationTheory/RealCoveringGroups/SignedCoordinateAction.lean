import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The real coordinate action of signed permutations

Home node: `unitary_shimura.classical_signed_weyl_groups`.

A signed permutation `(ε,p)` sends a coefficient function `x` to the
function with value `ε(i)x(p⁻¹i)` at the coordinate `i`. Equivalently,
the basis vector at `j` is sent to `ε(pj)` times the basis vector at
`pj`. The action is faithful.
-/

noncomputable section

open scoped Classical
open Function Module

namespace Langlands.RealCoveringGroups

variable {I : Type*}

/-- The real representation of signed permutations on coordinate functions.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
def signedCoordinateRepresentation : Representation ℝ (SignedPermutation I) (I → ℝ) where
  toFun g :=
    { toFun := fun x i ↦ ((g.left i : ℤ) : ℝ) * x (g.right.symm i)
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change (((1 : SignedPermutation I).left i : ℤ) : ℝ) *
      x ((1 : SignedPermutation I).right.symm i) = x i
    simp [show (1 : Equiv.Perm I) = Equiv.refl I from rfl]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext i
    change (((g.left i * h.left (g.right.symm i) : ℤˣ) : ℤ) : ℝ) *
      x (h.right.symm (g.right.symm i)) = _
    change _ = ((g.left i : ℤ) : ℝ) *
      (((h.left (g.right.symm i) : ℤ) : ℝ) * x (h.right.symm (g.right.symm i)))
    rw [Units.val_mul, Int.cast_mul, mul_assoc]

@[simp]
theorem signedCoordinateRepresentation_apply (g : SignedPermutation I)
    (x : I → ℝ) (i : I) :
    signedCoordinateRepresentation g x i = ((g.left i : ℤ) : ℝ) * x (g.right.symm i) :=
  rfl

/-- The coordinate action of the signed permutation group is faithful.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedCoordinateRepresentation_injective :
    Injective (signedCoordinateRepresentation (I := I)) := by
  intro g h he
  have hvals (i : I) :
      ((g.left i : ℤ) : ℝ) =
        ((h.left i : ℤ) : ℝ) *
          (Pi.single (g.right.symm i) (1 : ℝ) : I → ℝ) (h.right.symm i) := by
    have h' := congrArg
      (fun T : Module.End ℝ (I → ℝ) ↦ T (Pi.single (g.right.symm i) (1 : ℝ)) i) he
    simpa only [signedCoordinateRepresentation_apply, Pi.single_eq_same, mul_one] using h'
  have hperm (i : I) : h.right.symm i = g.right.symm i := by
    by_contra hne
    have h' := hvals i
    rw [Pi.single_eq_of_ne hne, mul_zero] at h'
    exact (Units.ne_zero (g.left i)) (Int.cast_eq_zero.mp h')
  apply SemidirectProduct.ext
  · funext i
    have h' := hvals i
    rw [hperm i, Pi.single_eq_same, mul_one] at h'
    exact Units.ext (Int.cast_injective h')
  · have he : g.right.symm = h.right.symm := Equiv.ext fun i ↦ (hperm i).symm
    exact congrArg Equiv.symm he

variable [Fintype I] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The signed permutation group acting by linear equivalences in the
given real basis.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
def signedBasisLinearEquiv (e : Basis I ℝ V) : SignedPermutation I →* (V ≃ₗ[ℝ] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ V).toMonoidHom.comp
    (((e.equivFun.symm.conjRingEquiv.toMonoidHom).comp
      signedCoordinateRepresentation).toHomUnits)

private theorem signedBasisLinearEquiv_apply (e : Basis I ℝ V)
    (g : SignedPermutation I) (x : V) :
    signedBasisLinearEquiv e g x = e.equivFun.symm (signedCoordinateRepresentation g (e.equivFun x)) :=
  rfl

/-- The signed action on the given real basis is faithful.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedBasisLinearEquiv_injective (e : Basis I ℝ V) :
    Injective (signedBasisLinearEquiv e) := by
  intro g h he
  apply signedCoordinateRepresentation_injective
  apply LinearMap.ext
  intro x
  apply e.equivFun.symm.injective
  have h' := DFunLike.congr_fun he (e.equivFun.symm x)
  simpa only [signedBasisLinearEquiv_apply, e.equivFun.apply_symm_apply] using h'

/-- The action sends a basis vector to the signed basis vector at its
permuted coordinate.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedBasisLinearEquiv_apply_basis (e : Basis I ℝ V)
    (g : SignedPermutation I) (i : I) :
    signedBasisLinearEquiv e g (e i) = ((g.left (g.right i) : ℤ) : ℝ) • e (g.right i) := by
  apply e.equivFun.injective
  rw [signedBasisLinearEquiv_apply, e.equivFun.apply_symm_apply, map_smul]
  funext j
  simp only [signedCoordinateRepresentation_apply, Basis.equivFun_apply, Basis.repr_self_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases h : g.right i = j
  · subst j
    simp
  · have h' : i ≠ g.right.symm j := fun he ↦ h ((g.right.apply_symm_apply j) ▸ congrArg g.right he)
    simp [h, h']

end Langlands.RealCoveringGroups
