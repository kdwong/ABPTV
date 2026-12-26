import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.Flat.Basic

/-!
# The radical of an even lattice modulo two

For an integral bilinear form `B` on `L`, reduction of its values defines a bilinear form
on the original quotient `L / 2L`. Its kernel is its left radical. In the rational
extension of `L`, the dual lattice is Mathlib's `BilinForm.dualSubmodule`, defined by
integrality of the pairing. The radical is the image of `L ∩ 2L*` in `L / 2L`.

## Knowledge base

The home node is `unitary_shimura.lattice_radical`, in the topic
`RepresentationTheory.RealCoveringGroups`.

## Conversions

Restriction of scalars from `ZMod 2` to `ℤ` compares submodules of this same quotient.
The canonical map into the rational extension is `TensorProduct.mk ℤ ℚ L 1`.
The integer-module structure on an abelian group is the canonical one.
-/

namespace Langlands.RealCoveringGroups

open LinearMap (BilinForm)
open scoped TensorProduct Pointwise

variable {L : Type*} [AddCommGroup L]

/-- The quotient `L / 2L` is an `𝔽₂`-vector space, with scalar multiplication induced
by integer multiplication.

Blueprint: unitary_shimura.lattice_radical
-/
instance modTwoModule : Module (ZMod 2) (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) :=
  AddCommGroup.zmodModule <| by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      simpa only [two_nsmul, two_zsmul] using
        (Submodule.smul_mem_pointwise_smul x (2 : ℤ) (⊤ : Submodule ℤ L)
          (Submodule.mem_top))

/-- Reduction of the values of `B` before passing to the quotient.
This auxiliary definition is deliberately unmarked. -/
private def intBilinFormModTwo (B : BilinForm ℤ L) : L →ₗ[ℤ] L →ₗ[ℤ] ZMod 2 where
  toFun x :=
    { toFun := fun y ↦ (B x y : ZMod 2)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

private theorem two_smul_le_ker (B : BilinForm ℤ L) :
    (2 : ℤ) • (⊤ : Submodule ℤ L) ≤ (intBilinFormModTwo B).ker := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (2 : ℤ) ⊤).mp hx
  ext z
  simp [intBilinFormModTwo, show (2 : ZMod 2) = 0 from rfl]

private theorem two_smul_le_flip_ker (B : BilinForm ℤ L) :
    (2 : ℤ) • (⊤ : Submodule ℤ L) ≤ (intBilinFormModTwo B).flip.ker := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (2 : ℤ) ⊤).mp hx
  ext z
  simp [intBilinFormModTwo, show (2 : ZMod 2) = 0 from rfl]

/-- The integer-bilinear form on the quotient induced by reduction of the values of `B`.
This auxiliary definition is deliberately unmarked. -/
private def quotientBilinFormModTwo (B : BilinForm ℤ L) :
    (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) →ₗ[ℤ]
      (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) →ₗ[ℤ] ZMod 2 :=
  (intBilinFormModTwo B).liftQ₂ _ _ (two_smul_le_ker B) (two_smul_le_flip_ker B)

/-- Reduction modulo two is the form `B̄([x],[y]) = B(x,y) mod 2` on `L / 2L`.

Blueprint: unitary_shimura.lattice_radical
-/
def modTwoBilinForm (B : BilinForm ℤ L) :
    BilinForm (ZMod 2) (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) where
  toFun x := (quotientBilinFormModTwo B x).toAddMonoidHom.toZModLinearMap 2
  map_add' x y := LinearMap.ext fun z ↦
    LinearMap.congr_fun ((quotientBilinFormModTwo B).map_add x y) z
  map_smul' a x := LinearMap.ext fun y ↦
    ZMod.map_smul (n := 2) ((quotientBilinFormModTwo B).flip y).toAddMonoidHom a x

/-- Evaluation of the reduced form on classes of lattice elements.

Blueprint: unitary_shimura.lattice_radical
-/
@[simp] theorem modTwoBilinForm_mk (B : BilinForm ℤ L) (x y : L) :
    modTwoBilinForm B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      (B x y : ZMod 2) := rfl

/-- If `L` is finitely generated, `L / 2L` is finite-dimensional over `𝔽₂`.

Blueprint: unitary_shimura.lattice_radical
-/
instance modTwoModule_finite [Module.Finite ℤ L] :
    Module.Finite (ZMod 2) (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) :=
  Module.Finite.of_restrictScalars_finite ℤ (ZMod 2) _

/-- A class is in the radical precisely when all its integral pairings are even.

Blueprint: unitary_shimura.lattice_radical
-/
theorem mk_mem_modTwoBilinForm_ker (B : BilinForm ℤ L) (x : L) :
    Submodule.Quotient.mk x ∈ (modTwoBilinForm B).ker ↔ ∀ y, (2 : ℤ) ∣ B x y := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    Submodule.Quotient.forall, modTwoBilinForm_mk, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_ofNat]

end Langlands.RealCoveringGroups
