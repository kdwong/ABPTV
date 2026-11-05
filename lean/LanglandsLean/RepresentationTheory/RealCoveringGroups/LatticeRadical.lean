import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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

/-- The reduced form is uniquely determined by its values on representatives.

Blueprint: unitary_shimura.lattice_radical
-/
theorem modTwoBilinForm_unique (B : BilinForm ℤ L)
    (b : BilinForm (ZMod 2) (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)))
    (hb : ∀ x y, b (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      (B x y : ZMod 2)) : b = modTwoBilinForm B := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y => exact hb x y

/-- If `L` is finitely generated, `L / 2L` is finite-dimensional over `𝔽₂`.

Blueprint: unitary_shimura.lattice_radical
-/
instance modTwoModule_finite [Module.Finite ℤ L] :
    Module.Finite (ZMod 2) (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) :=
  Module.Finite.of_restrictScalars_finite ℤ (ZMod 2) _

/-- An integral form with even diagonal reduces to an alternating form.

Blueprint: unitary_shimura.lattice_radical
-/
theorem modTwoBilinForm_isAlt (B : BilinForm ℤ L) (hB : ∀ x, Even (B x x)) :
    (modTwoBilinForm B).IsAlt := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact (hB x).intCast_zmod_two

/-- A class is in the radical precisely when all its integral pairings are even.

Blueprint: unitary_shimura.lattice_radical
-/
theorem mk_mem_modTwoBilinForm_ker (B : BilinForm ℤ L) (x : L) :
    Submodule.Quotient.mk x ∈ (modTwoBilinForm B).ker ↔ ∀ y, (2 : ℤ) ∣ B x y := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    Submodule.Quotient.forall, modTwoBilinForm_mk, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_ofNat]

/-- For a free abelian group, the canonical map to its rational extension is injective.

Blueprint: unitary_shimura.lattice_radical
-/
theorem rationalization_injective [Module.Free ℤ L] :
    Function.Injective (TensorProduct.mk ℤ ℚ L 1) :=
  Module.Flat.tensorProduct_mk_injective ℤ L ℚ

/-- Half a lattice element belongs to the integral dual if and only if all its pairings
with lattice elements are even.

Blueprint: unitary_shimura.lattice_radical
-/
theorem half_tmul_mem_dualSubmodule_iff (B : BilinForm ℤ L) (x : L) :
    (2 : ℚ)⁻¹ • (1 ⊗ₜ[ℤ] x) ∈
        (B.baseChange ℚ).dualSubmodule (TensorProduct.mk ℤ ℚ L 1).range ↔
      ∀ y, (2 : ℤ) ∣ B x y := by
  constructor
  · intro hx y
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hx (1 ⊗ₜ[ℤ] y) ⟨y, rfl⟩)
    have hn' : (n : ℚ) = (2 : ℚ)⁻¹ * (B x y : ℚ) := by
      simpa using hn
    refine ⟨n, ?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith
  · intro hx v hv
    obtain ⟨y, rfl⟩ := hv
    obtain ⟨n, hn⟩ := hx y
    apply Submodule.mem_one.mpr
    refine ⟨n, ?_⟩
    simp [hn]

/-- A lattice element lies in twice the integral dual precisely when all its pairings
with lattice elements are even.

Blueprint: unitary_shimura.lattice_radical
-/
theorem tmul_mem_two_smul_dualSubmodule_iff (B : BilinForm ℤ L) (x : L) :
    (1 ⊗ₜ[ℤ] x) ∈
        (2 : ℤ) • (B.baseChange ℚ).dualSubmodule (TensorProduct.mk ℤ ℚ L 1).range ↔
      ∀ y, (2 : ℤ) ∣ B x y := by
  rw [← half_tmul_mem_dualSubmodule_iff B x,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [← h]
    simpa [← Int.cast_smul_eq_zsmul ℚ, smul_smul] using hv
  · intro hx
    refine ⟨(2 : ℚ)⁻¹ • (1 ⊗ₜ[ℤ] x), hx, ?_⟩
    simp [← Int.cast_smul_eq_zsmul ℚ, smul_smul]

/-- A class lies in the radical of the reduction if and only if its representative lies
in twice the integral dual in the rational extension.

Blueprint: unitary_shimura.lattice_radical
-/
theorem mk_mem_modTwoBilinForm_ker_iff_dual (B : BilinForm ℤ L) (x : L) :
    Submodule.Quotient.mk x ∈ (modTwoBilinForm B).ker ↔
      (1 ⊗ₜ[ℤ] x) ∈
        (2 : ℤ) • (B.baseChange ℚ).dualSubmodule (TensorProduct.mk ℤ ℚ L 1).range := by
  rw [mk_mem_modTwoBilinForm_ker, tmul_mem_two_smul_dualSubmodule_iff]

/-- Twice the lattice is contained in its intersection with twice the integral dual.

Blueprint: unitary_shimura.lattice_radical
-/
theorem two_smul_le_comap_inter_dualSubmodule (B : BilinForm ℤ L) :
    (2 : ℤ) • (⊤ : Submodule ℤ L) ≤
      ((TensorProduct.mk ℤ ℚ L 1).range ⊓
        (2 : ℤ) • (B.baseChange ℚ).dualSubmodule (TensorProduct.mk ℤ ℚ L 1).range).comap
        (TensorProduct.mk ℤ ℚ L 1) := by
  intro x hx
  refine ⟨⟨x, rfl⟩, (tmul_mem_two_smul_dualSubmodule_iff B x).mpr ?_⟩
  obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (2 : ℤ) ⊤).mp hx
  intro z
  exact ⟨B y z, by simp⟩

/-- The radical of the reduction is `(L ∩ 2L*) / 2L`, viewed as the image of the
intersection under the original quotient map. The radical is restricted to integer
scalars only to express both sides as submodules over the same ring.

Blueprint: unitary_shimura.lattice_radical
-/
theorem modTwoBilinForm_ker_eq (B : BilinForm ℤ L) :
    (modTwoBilinForm B).ker.restrictScalars ℤ =
      (((TensorProduct.mk ℤ ℚ L 1).range ⊓
        (2 : ℤ) • (B.baseChange ℚ).dualSubmodule (TensorProduct.mk ℤ ℚ L 1).range).comap
        (TensorProduct.mk ℤ ℚ L 1)).map ((2 : ℤ) • (⊤ : Submodule ℤ L)).mkQ := by
  ext q
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨x, ⟨⟨x, rfl⟩, (mk_mem_modTwoBilinForm_ker_iff_dual B x).mp hq⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mk_mem_modTwoBilinForm_ker_iff_dual B x).mpr hx.2

end Langlands.RealCoveringGroups
