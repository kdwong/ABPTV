/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! The unit inverse lemma from Mathlib revision 2cabef97b63d3275776b8b060d802de6a6fa1055. Its older hom-class coercion spelling is used. -/

public section
open scoped Ring
variable {M₀ M₀' F : Type*} [MonoidWithZero M₀] [MonoidWithZero M₀'] [FunLike F M₀ M₀']

protected theorem IsUnit.map_ringInverse [MonoidHomClass F M₀ M₀'] (f : F) {a : M₀} (h : IsUnit a) :
    f a⁻¹ʳ = (f a)⁻¹ʳ := by
  obtain ⟨a, rfl⟩ := h
  simpa [Ring.inverse_unit] using (Ring.inverse_unit (Units.map ((f : M₀ →* M₀')) a)).symm


