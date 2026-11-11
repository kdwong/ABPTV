import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommutatorPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LatticeRadical

/-!
# The center of a double cover with a lattice commutator

For a central double cover of `L / 2L`, whose commutator on lifts of `x,y` is
`z ^ B x y`, the image of the center is the radical of the reduced form, hence
`(L ∩ 2L*) / 2L`. The commutator formula is an explicit hypothesis.

## Knowledge base

The home node is `unitary_shimura.lattice_radical`, in the topic
`RepresentationTheory.RealCoveringGroups`.

## Conversions

`Multiplicative` writes the additive quotient `L / 2L` multiplicatively when it is
the base of `AlgebraicDoubleCover`. It changes neither the elements nor the group
law. `AddSubgroup.toSubgroup` makes the same conversion for the radical.
-/

namespace Langlands.RealCoveringGroups

open LinearMap (BilinForm)
open scoped Pointwise TensorProduct commutatorElement

variable {L E : Type*} [AddCommGroup L] [Group E]
variable (B : BilinForm ℤ L)
variable (C : RealCoveringGroup.AlgebraicDoubleCover
  (Multiplicative (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L))) E)

private theorem kernel_zpow_eq_one_iff (n : ℤ) : C.z ^ n = 1 ↔ (2 : ℤ) ∣ n := by
  have hz : orderOf C.z = 2 :=
    orderOf_eq_prime (by simpa only [pow_two] using C.z_mul_z) C.z_ne_one
  rw [← orderOf_dvd_iff_zpow_eq_one, hz]
  rfl

/-- If the commutator of lifts is `z ^ B(x,y)`, the center projects onto the radical
of the reduction of `B` modulo two.

Blueprint: unitary_shimura.lattice_radical
-/
theorem map_center_eq_modTwoBilinForm_ker
    (hcomm : ∀ (x y : L) (a b : E),
      C.proj a = Multiplicative.ofAdd (Submodule.Quotient.mk x) →
      C.proj b = Multiplicative.ofAdd (Submodule.Quotient.mk y) →
      ⁅a, b⁆ = C.z ^ B x y) :
    (Subgroup.center E).map C.proj = (modTwoBilinForm B).ker.toAddSubgroup.toSubgroup := by
  have hp (x y : L) :
      (commutatorPairing C (Multiplicative.ofAdd (Submodule.Quotient.mk x))
        (Multiplicative.ofAdd (Submodule.Quotient.mk y)) : E) = C.z ^ B x y := by
    obtain ⟨a, ha⟩ := C.surjective (Multiplicative.ofAdd (Submodule.Quotient.mk x))
    obtain ⟨b, hb⟩ := C.surjective (Multiplicative.ofAdd (Submodule.Quotient.mk y))
    rw [← ha, ← hb, commutatorPairing_apply_proj]
    exact hcomm x y a b ha hb
  rw [map_center_eq_commutatorRadical]
  apply Subgroup.ext
  intro q
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ q.toAdd
  have hq : q = Multiplicative.ofAdd (Submodule.Quotient.mk x) :=
    congrArg Multiplicative.ofAdd hx.symm
  subst q
  change (∀ r, commutatorPairing C (Multiplicative.ofAdd (Submodule.Quotient.mk x)) r = 1) ↔
    Submodule.Quotient.mk x ∈ (modTwoBilinForm B).ker
  rw [mk_mem_modTwoBilinForm_ker]
  constructor
  · intro h y
    have hy := congrArg (fun k : C.proj.ker ↦ (k : E))
      (h (Multiplicative.ofAdd (Submodule.Quotient.mk y)))
    exact (kernel_zpow_eq_one_iff C (B x y)).mp ((hp x y).symm.trans hy)
  · intro h r
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ r.toAdd
    have hr : r = Multiplicative.ofAdd (Submodule.Quotient.mk y) :=
      congrArg Multiplicative.ofAdd hy.symm
    subst r
    apply Subtype.ext
    exact (hp x y).trans ((kernel_zpow_eq_one_iff C (B x y)).mpr (h y))

/-- Under the prescribed commutator formula, the image of the center is
`(L ∩ 2L*) / 2L`, as a subgroup of the original quotient.

Blueprint: unitary_shimura.lattice_radical
-/
theorem map_center_eq_lattice_inter_dual
    (hcomm : ∀ (x y : L) (a b : E),
      C.proj a = Multiplicative.ofAdd (Submodule.Quotient.mk x) →
      C.proj b = Multiplicative.ofAdd (Submodule.Quotient.mk y) →
      ⁅a, b⁆ = C.z ^ B x y) :
    (Subgroup.center E).map C.proj =
      ((((TensorProduct.mk ℤ ℚ L 1).range ⊓
        (2 : ℤ) • (B.baseChange ℚ).dualSubmodule (TensorProduct.mk ℤ ℚ L 1).range).comap
        (TensorProduct.mk ℤ ℚ L 1)).map
          ((2 : ℤ) • (⊤ : Submodule ℤ L)).mkQ).toAddSubgroup.toSubgroup := by
  rw [map_center_eq_modTwoBilinForm_ker B C hcomm, ← modTwoBilinForm_ker_eq]
  rfl

end Langlands.RealCoveringGroups
