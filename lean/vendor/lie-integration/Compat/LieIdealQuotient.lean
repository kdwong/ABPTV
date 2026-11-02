/-
Copyright (c) 2021 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash
-/
module

public import Mathlib.Algebra.Lie.Quotient

/-! The quotient Lie homomorphism and its elementary identities from Mathlib revision 2cabef97b63d3275776b8b060d802de6a6fa1055, on the unchanged quotient carrier. -/

@[expose] public section
open Function
namespace LieIdeal
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (I : LieIdeal R L)

/-- The map from a Lie algebra to its quotient by an ideal, as a morphism of Lie algebras. -/
def mkQ : L →ₗ⁅R⁆ L ⧸ I :=
  { __ := I.toSubmodule.mkQ
    map_lie' := by simp }

@[simp]
theorem mkQ_apply (x : L) : I.mkQ x = LieSubmodule.Quotient.mk x := rfl

@[simp]
theorem surjective_mkQ : Surjective I.mkQ := Quot.mk_surjective

@[simp]
theorem range_mkQ : I.mkQ.range = ⊤ := by simp [LieHom.range_eq_top]

theorem mkQ_eq_zero {x : L} : I.mkQ x = 0 ↔ x ∈ I := Submodule.Quotient.mk_eq_zero I.toSubmodule

@[simp]
theorem mkQ_ker : I.mkQ.ker = I := by ext; exact I.mkQ_eq_zero

end LieIdeal
