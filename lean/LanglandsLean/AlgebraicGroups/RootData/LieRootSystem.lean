import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# Lie roots and Weyl evaluation

For a finite-dimensional Lie algebra with nondegenerate Killing form in
characteristic zero and a splitting Cartan subalgebra, this file compares
Mathlib's canonical Lie root system with the bracket eigenvalue equations
and the evaluation of linear functionals. It does not construct another
root system, Weyl group, or action.

The coweight map in Mathlib is contravariant. If `c_w` denotes
`RootPairing.Equiv.coweightEquiv _ _ w`, the evaluation formula is
`(w • φ) h = φ (c_w h)`. The conventional left action on the Cartan
subalgebra is `c_w⁻¹`, so this is the usual inverse-pullback formula.

The identification with algebraic characters of a group-scheme torus is
not asserted here.

## Knowledge base

The assertions correspond to `root_data.lie_root_system`.
-/

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.RootData

variable {K L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
variable (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The generalized root space of the Cartan action is the simultaneous
bracket eigenspace under the stated Killing-form and splitting hypotheses.

Blueprint: root_data.lie_root_system
-/
theorem mem_lieRootSpace_iff (χ : H → K) (x : L) :
    x ∈ rootSpace H χ ↔ ∀ h : H, ⁅(h : L), x⁆ = χ h • x := by
  constructor
  · intro hx h
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hx h
  · intro hx
    exact (weightSpace_le_genWeightSpace L χ) ((mem_weightSpace (M := L) χ x).mpr hx)

/-- The pairing of the canonical Lie root system is evaluation on the
actual Lie coroot.

Blueprint: root_data.lie_root_system
-/
theorem lieRoot_pairing (α β : H.root) :
    (IsKilling.rootSystem H).pairing β α = β.1 (IsKilling.coroot α.1) := rfl

/-- Evaluating a Lie root on a Lie coroot gives an integer in the ground field.

Blueprint: root_data.lie_root_system
-/
theorem lieRoot_pairing_isInteger (α β : H.root) :
    ∃ n : ℤ, β.1 (IsKilling.coroot α.1) = (n : K) := by
  obtain ⟨n, hn⟩ := (IsKilling.rootSystem H).exists_value (S := ℤ) β α
  exact ⟨n, hn.symm⟩

/-- A root reflection acts on every Cartan functional by the usual
root-coroot formula, evaluated at a Cartan element.

Blueprint: root_data.lie_root_system
-/
theorem lieRoot_reflection_apply (α : H.root) (φ : Dual K H) (h : H) :
    ((RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) • φ) h =
      φ h - φ (IsKilling.coroot α.1) * α.1 h := by
  simp [RootPairing.weylGroup.ofIdx_smul, RootPairing.reflection_apply]

/-- The canonical Weyl action on Cartan functionals is the transpose of
the existing contravariant coweight map. Its inverse is the conventional
left action on the Cartan subalgebra.

Blueprint: root_data.lie_root_system
-/
theorem lieRoot_weyl_evaluation (w : (IsKilling.rootSystem H).weylGroup)
    (φ : Dual K H) (h : H) :
    (w • φ) h = φ (RootPairing.Equiv.coweightEquiv
      (IsKilling.rootSystem H) (IsKilling.rootSystem H) w.1 h) := by
  have ht := RootPairing.Hom.weight_coweight_transpose_apply
    (IsKilling.rootSystem H) (IsKilling.rootSystem H) h w.1.toHom
  exact LinearMap.congr_fun ht φ

/-- The actual permuted Lie root is the original root composed with the
existing contravariant Cartan map of the Weyl element.

Blueprint: root_data.lie_root_system
-/
theorem lieRoot_weyl_root_evaluation (w : (IsKilling.rootSystem H).weylGroup)
    (α : H.root) (h : H) :
    ((IsKilling.rootSystem H).weylGroupToPerm w α).1 h =
      α.1 (RootPairing.Equiv.coweightEquiv
        (IsKilling.rootSystem H) (IsKilling.rootSystem H) w.1 h) := by
  have hw := congrArg (fun μ : Dual K H ↦ μ h)
    ((IsKilling.rootSystem H).weylGroup_apply_root w α)
  exact hw.symm.trans (lieRoot_weyl_evaluation H w (α.1 : Dual K H) h)

/-- The root space of a Weyl-transformed root is characterized using the
original root and the actual contravariant Cartan map.

Blueprint: root_data.lie_root_system
-/
theorem mem_lieRootSpace_weyl_iff (w : (IsKilling.rootSystem H).weylGroup)
    (α : H.root) (x : L) :
    x ∈ rootSpace H ((IsKilling.rootSystem H).weylGroupToPerm w α).1 ↔
      ∀ h : H, ⁅(h : L), x⁆ =
        α.1 (RootPairing.Equiv.coweightEquiv
          (IsKilling.rootSystem H) (IsKilling.rootSystem H) w.1 h) • x := by
  rw [mem_lieRootSpace_iff]
  simp only [lieRoot_weyl_root_evaluation]

end Langlands.RootData
