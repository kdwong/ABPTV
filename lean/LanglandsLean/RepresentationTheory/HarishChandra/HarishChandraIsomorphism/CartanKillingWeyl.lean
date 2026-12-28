import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingProjection
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# Weyl equivariance of the Cartan Killing form

The Killing identification between the Cartan and its dual
intertwines the coweight and weight actions.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The Killing form intertwines the Weyl actions on the Cartan and its dual.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem cartanKilling_toDual_coweightEquiv_inv
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (w : (IsKilling.rootSystem h).weylGroup) (X : h) :
    let C := (killingForm ℂ g).restrict h.toSubmodule
    let C' := C.flip.toDual (killingForm_restrict_cartan_nondegenerate h).flip
    let P := IsKilling.rootSystem h
    C' (RootPairing.Equiv.coweightEquiv P P w.1⁻¹ X) = RootPairing.Equiv.weightHom P w.1 (C' X) := by
  intro C C' P
  let K (u : RootPairing.Aut P) := RootPairing.Equiv.coweightEquiv P P u⁻¹
  have hKm (u v : RootPairing.Aut P) : K (u * v) = K u * K v := by
    change MulOpposite.unop (RootPairing.Equiv.coweightHom P ((u * v)⁻¹)) =
      MulOpposite.unop (RootPairing.Equiv.coweightHom P u⁻¹) *
        MulOpposite.unop (RootPairing.Equiv.coweightHom P v⁻¹)
    rw [mul_inv_rev, map_mul, MulOpposite.unop_mul]
  have hs (i : h.root) (Y : h) :
      C' (K (RootPairing.Equiv.reflection P i) Y) =
        RootPairing.Equiv.weightHom P (RootPairing.Equiv.reflection P i) (C' Y) := by
    let α : Module.Dual ℂ h := i.1
    let H : h := IsKilling.coroot i.1
    let c : ℂ := 2 * (i.1 ((IsKilling.cartanEquivDual h).symm i.1))⁻¹
    have hC' (A B : h) : C' A B = traceForm ℂ h g B A := rfl
    have hline (Z : h) : traceForm ℂ h g H Z = c * α Z := by
      rw [IsKilling.traceForm_coroot]
      simp only [c, α, nsmul_eq_mul, smul_eq_mul, mul_assoc, Nat.cast_ofNat]
      rfl
    have hY : C' Y H = c * α Y := (hC' Y H).trans (hline Y)
    have hH : C' H = c • α := by
      ext Z
      rw [hC', traceForm_comm ℂ h g Z H, hline, LinearMap.smul_apply, smul_eq_mul]
      rfl
    change C' (RootPairing.Equiv.coweightEquiv P P (RootPairing.Equiv.reflection P i)⁻¹ Y) =
      (RootPairing.Equiv.reflection P i).weightEquiv P P (C' Y)
    rw [RootPairing.Equiv.reflection_inv, RootPairing.Equiv.reflection_coweightEquiv,
      RootPairing.Equiv.reflection_weightEquiv, P.coreflection_apply, P.reflection_apply]
    change C' (Y - α Y • H) = C' Y - C' Y H • α
    rw [map_sub, map_smul, hH, hY, smul_smul, mul_comm (α Y)]
  have hm : ∀ (u : RootPairing.Aut P), u ∈ P.weylGroup → ∀ Y : h,
      C' (K u Y) = RootPairing.Equiv.weightHom P u (C' Y) := by
    intro u hu
    refine RootPairing.weylGroup.induction P (pred := fun a _ ↦ ∀ Y : h,
      C' (K a Y) = RootPairing.Equiv.weightHom P a (C' Y)) hs ?_ ?_ hu
    · intro Y
      change C' (RootPairing.Equiv.coweightEquiv P P (1 : RootPairing.Aut P)⁻¹ Y) =
        RootPairing.Equiv.weightHom P 1 (C' Y)
      rw [inv_one]
      rfl
    · intro u v _ _ hu hv Y
      rw [hKm, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hu, hv]
  exact hm w.1 w.2 X

end Langlands.RealCoveringGroups
